#![forbid(unsafe_code)]

use axiom_runtime::ecs_streaming::{
    ChunkCoord, ChunkSlot, EcsStreamError, EntitySpawn, Frustum2D, StreamerConfig,
    WorldChunkStreamer,
};
use axiom_runtime::region::{OomError, StaleHandleError};

#[test]
fn test_chunk_coord_world_mapping_and_distances() {
    let cs = 1000.0_f32;

    assert_eq!(ChunkCoord::from_world_pos(0.0, 0.0, cs), ChunkCoord::new(0, 0));
    assert_eq!(
        ChunkCoord::from_world_pos(999.999, 999.999, cs),
        ChunkCoord::new(0, 0)
    );
    assert_eq!(
        ChunkCoord::from_world_pos(1000.0, 0.0, cs),
        ChunkCoord::new(1, 0)
    );
    assert_eq!(
        ChunkCoord::from_world_pos(-0.001, -0.001, cs),
        ChunkCoord::new(-1, -1)
    );
    assert_eq!(
        ChunkCoord::from_world_pos(-1000.0, -2500.0, cs),
        ChunkCoord::new(-1, -3)
    );

    assert!(matches!(
        ChunkCoord::try_from_world_pos(f32::NAN, 0.0, cs),
        Err(EcsStreamError::NonFiniteState(_))
    ));
    assert!(matches!(
        ChunkCoord::try_from_world_pos(0.0, 0.0, 0.0),
        Err(EcsStreamError::InvalidConfig(_))
    ));

    let a = ChunkCoord::new(-3, 4);
    let b = ChunkCoord::new(0, 0);
    assert_eq!(a.chebyshev_dist(b), 4);
    assert!((a.euclidean_dist_chunks(b) - 5.0).abs() < 1e-5);
    assert!((a.euclidean_dist_meters(b, cs) - 5000.0).abs() < 1e-2);

    // Extreme i32 bounds must never overflow Chebyshev calculation
    let extreme_lo = ChunkCoord::new(i32::MIN, 0);
    let extreme_hi = ChunkCoord::new(i32::MAX, 0);
    assert_eq!(extreme_lo.chebyshev_dist(extreme_hi), u32::MAX);

    assert_eq!(ChunkCoord::new(2, -1).world_min(cs), (2000.0, -1000.0));
    assert_eq!(ChunkCoord::new(2, -1).world_max(cs), (3000.0, 0.0));
    assert_eq!(ChunkCoord::new(2, -1).world_center(cs), (2500.0, -500.0));
}

#[test]
fn test_frustum_2d_visibility_culling() {
    let cs = 1000.0_f32;
    // Camera at center of (0, 0) looking +X with 90-degree full FOV (half-FOV = 45 deg, cos = 0.7071)
    let frustum = Frustum2D::new(
        500.0,
        500.0,
        1.0,
        0.0,
        std::f32::consts::FRAC_1_SQRT_2,
        3500.0,
    );

    // Camera's own sector is always visible
    assert!(frustum.is_chunk_visible(ChunkCoord::new(0, 0), cs));
    // Forward sectors within 3.5 km range are visible
    assert!(frustum.is_chunk_visible(ChunkCoord::new(1, 0), cs));
    assert!(frustum.is_chunk_visible(ChunkCoord::new(2, 0), cs));
    assert!(frustum.is_chunk_visible(ChunkCoord::new(3, 0), cs));
    assert!(frustum.is_chunk_visible(ChunkCoord::new(2, 1), cs));
    assert!(frustum.is_chunk_visible(ChunkCoord::new(2, -1), cs));

    // Sector strictly beyond max_dist (closest X edge is 5000m, dist = 4500m > 3500m) is culled
    assert!(!frustum.is_chunk_visible(ChunkCoord::new(5, 0), cs));
    // Sectors behind camera (-X) are culled
    assert!(!frustum.is_chunk_visible(ChunkCoord::new(-1, 0), cs));
    assert!(!frustum.is_chunk_visible(ChunkCoord::new(-2, 2), cs));
    // Steep lateral sectors outside 45-degree cone are culled
    assert!(!frustum.is_chunk_visible(ChunkCoord::new(0, 2), cs));
    assert!(!frustum.is_chunk_visible(ChunkCoord::new(0, -2), cs));

    // Narrow 2-degree laser cone still detects a large sector straddling the forward axis
    let narrow = Frustum2D::new(500.0, 500.0, 1.0, 0.0, 0.9998, 2500.0);
    assert!(narrow.is_chunk_visible(ChunkCoord::new(2, 0), cs));
    assert!(!narrow.is_chunk_visible(ChunkCoord::new(2, 1), cs));

    // Non-finite or zero-direction frustums safely cull closed
    let degenerate = Frustum2D::new(0.0, 0.0, 0.0, 0.0, 0.5, 1000.0);
    assert!(!degenerate.is_chunk_visible(ChunkCoord::new(0, 0), cs));
}

#[test]
fn test_streamer_config_validation_and_hysteresis_guard() {
    let bad_hysteresis = StreamerConfig {
        load_radius_chunks: 4,
        unload_radius_chunks: 3,
        ..StreamerConfig::default()
    };
    assert!(matches!(
        WorldChunkStreamer::new(bad_hysteresis),
        Err(EcsStreamError::InvalidConfig(_))
    ));

    let bad_size = StreamerConfig {
        chunk_size_meters: -100.0,
        ..StreamerConfig::default()
    };
    assert!(matches!(
        WorldChunkStreamer::new(bad_size),
        Err(EcsStreamError::InvalidConfig(_))
    ));

    let zero_pool = StreamerConfig {
        max_resident_chunks: 0,
        ..StreamerConfig::default()
    };
    assert!(matches!(
        WorldChunkStreamer::new(zero_pool),
        Err(EcsStreamError::InvalidConfig(_))
    ));
}

#[test]
fn test_chunk_slot_o1_bulk_reset_zero_reallocation() {
    let mut slot = ChunkSlot::new(0, 64, 8192);
    slot.reset_for_chunk(ChunkCoord::new(3, -2), 10);
    assert!(slot.is_resident());
    assert_eq!(slot.coord(), ChunkCoord::new(3, -2));
    assert_eq!(slot.chunk_epoch(), 10);

    let slice_a = slot.region_mut().alloc_bytes(&[0xAA; 512], 8).unwrap();
    assert_eq!(slot.region().used_bytes(), 512);

    // Recycle slot for a new chunk in O(1)
    slot.reset_for_chunk(ChunkCoord::new(4, 9), 11);
    assert_eq!(slot.coord(), ChunkCoord::new(4, 9));
    assert_eq!(slot.chunk_epoch(), 11);
    assert_eq!(slot.active_len(), 0);
    assert_eq!(slot.high_water(), 0);
    assert_eq!(slot.free_slot_count(), 0);
    assert_eq!(slot.region().used_bytes(), 0);
    assert!(slot.capacity_invariant_ok());

    // Old ArenaSlice deterministically fails with StaleGeneration
    assert!(matches!(
        slot.region().get(&slice_a),
        Err(StaleHandleError::StaleGeneration { .. })
    ));
}

#[test]
fn test_stale_handle_trap_chunk_unload_recycle_and_reentry() {
    // 3x3 window (load = 1, unload = 1) inside an exact 9-slot pool so unloading Chunk B
    // deterministically recycles its exact ChunkSlot for newly entered sectors!
    let config = StreamerConfig {
        chunk_size_meters: 1000.0,
        max_resident_chunks: 9,
        max_entities_per_chunk: 32,
        region_bytes_per_chunk: 16 * 1024,
        load_radius_chunks: 1,
        unload_radius_chunks: 1,
    };
    let mut streamer = WorldChunkStreamer::new(config).unwrap();

    // 1. Center at (500, 500) -> loads [-1..=1] x [-1..=1], including Chunk B = (1, 0)
    streamer.update_streaming_window(500.0, 500.0).unwrap();
    let chunk_b = ChunkCoord::new(1, 0);
    assert!(streamer.is_chunk_resident(chunk_b));
    let slot_b_pool_idx = streamer.chunk_slot(chunk_b).unwrap().pool_index();

    // Spawn entity in Chunk B with variable-size payload + allocate a chunk-level blob
    let handle_b = streamer
        .spawn_entity(
            EntitySpawn::new([1250.0, 10.0, 500.0], [0.0, 0.0, 0.0], 7)
                .with_payload(b"npc_dialog_tree_sector_b"),
        )
        .unwrap();
    assert_eq!(handle_b.chunk, chunk_b);
    let (epoch_b, raw_slice_b) = streamer
        .alloc_chunk_payload(chunk_b, &[0x42; 256], 16)
        .unwrap();
    assert_eq!(epoch_b, handle_b.chunk_epoch);
    assert_eq!(
        streamer.read_entity_payload(handle_b).unwrap(),
        b"npc_dialog_tree_sector_b"
    );

    // 2. Teleport camera to (10_500, 500) -> Chunk (10, 0): ALL 9 slots unload & recycle
    //    for [9..=11] x [-1..=1]! `slot_b_pool_idx` now hosts a new chunk C!
    let diff = streamer.update_streaming_window(10_500.0, 500.0).unwrap();
    assert_eq!(diff.unloaded.len(), 9);
    assert_eq!(diff.loaded.len(), 9);
    assert!(!streamer.is_chunk_resident(chunk_b));

    let recycled_slot = streamer.pool_slot(slot_b_pool_idx).unwrap();
    assert!(recycled_slot.is_resident());
    let chunk_c = recycled_slot.coord();
    assert_ne!(chunk_c, chunk_b);

    // Spawn an entity into Chunk C at row 0 so it occupies the EXACT SAME `pool_slot`!
    let (cx, cz) = chunk_c.world_center(1000.0);
    let handle_c = streamer
        .spawn_entity(
            EntitySpawn::new([cx, 5.0, cz], [1.0, 0.0, 0.0], 99)
                .with_payload(b"chunk_c_fresh_entity"),
        )
        .unwrap();
    assert_eq!(handle_c.pool_slot, handle_b.pool_slot);

    // Stale `handle_b` MUST trap with `StaleChunkEpoch` across every read/write/despawn API!
    assert!(matches!(
        streamer.get_entity_pose(handle_b),
        Err(EcsStreamError::StaleChunkEpoch {
            chunk,
            handle_epoch,
            current_epoch
        }) if chunk == chunk_b && handle_epoch == handle_b.chunk_epoch && current_epoch > handle_epoch
    ));
    assert!(matches!(
        streamer.read_entity_payload(handle_b),
        Err(EcsStreamError::StaleChunkEpoch { .. })
    ));
    assert!(matches!(
        streamer.despawn_entity(handle_b),
        Err(EcsStreamError::StaleChunkEpoch { .. })
    ));
    // Verify Chunk C's entity at the shared `pool_slot` was NOT touched!
    assert_eq!(
        streamer.read_entity_payload(handle_c).unwrap(),
        b"chunk_c_fresh_entity"
    );

    // Raw `ArenaSlice` on the recycled `ChunkSlot`'s `LinearRegion` ALSO traps with `StaleGeneration`!
    assert!(matches!(
        streamer
            .pool_slot(slot_b_pool_idx)
            .unwrap()
            .region()
            .get(&raw_slice_b),
        Err(StaleHandleError::StaleGeneration { .. })
    ));

    // 3. Re-enter Chunk B by moving camera back to (500, 500)!
    streamer.update_streaming_window(500.0, 500.0).unwrap();
    assert!(streamer.is_chunk_resident(chunk_b));
    let new_b_epoch = streamer.chunk_slot(chunk_b).unwrap().chunk_epoch();
    assert!(new_b_epoch > handle_b.chunk_epoch);

    // Even when Chunk B is resident again, old `handle_b` and `(epoch_b, raw_slice_b)` MUST trap!
    assert!(matches!(
        streamer.get_entity_pose(handle_b),
        Err(EcsStreamError::StaleChunkEpoch {
            chunk,
            handle_epoch,
            current_epoch
        }) if chunk == chunk_b && handle_epoch == handle_b.chunk_epoch && current_epoch == new_b_epoch
    ));
    assert!(matches!(
        streamer.read_chunk_payload(chunk_b, epoch_b, &raw_slice_b),
        Err(EcsStreamError::StaleChunkEpoch { .. })
    ));

    let tel = streamer.telemetry();
    assert!(tel.stale_handle_traps >= 5);
    assert!(tel.pool_capacity_invariant_ok);
}

#[test]
fn test_intra_chunk_entity_generation_and_free_slot_reuse() {
    let mut streamer = WorldChunkStreamer::new(StreamerConfig::default()).unwrap();
    streamer.update_streaming_window(500.0, 500.0).unwrap();

    let h1 = streamer
        .spawn_entity(
            EntitySpawn::new([250.0, 0.0, 250.0], [0.0, 0.0, 0.0], 1).with_payload(b"gen_one"),
        )
        .unwrap();
    assert_eq!(streamer.read_entity_payload(h1).unwrap(), b"gen_one");

    streamer.despawn_entity(h1).unwrap();
    assert!(matches!(
        streamer.get_entity_pose(h1),
        Err(EcsStreamError::StaleEntityGeneration {
            handle_generation: 1,
            current_generation: 2,
            ..
        })
    ));

    // Next spawn in the same chunk pops the recycled slot from the free-slot stack
    let h2 = streamer
        .spawn_entity(
            EntitySpawn::new([300.0, 0.0, 300.0], [0.0, 0.0, 0.0], 2).with_payload(b"gen_two"),
        )
        .unwrap();
    assert_eq!(h2.pool_slot, h1.pool_slot);
    assert_eq!(h2.entity_generation, h1.entity_generation + 1);
    assert_eq!(streamer.read_entity_payload(h2).unwrap(), b"gen_two");
    assert!(matches!(
        streamer.read_entity_payload(h1),
        Err(EcsStreamError::StaleEntityGeneration { .. })
    ));
    assert!(streamer.telemetry().pool_capacity_invariant_ok);
}

#[test]
fn test_hysteresis_anti_thrashing_across_chunk_border() {
    let config = StreamerConfig {
        chunk_size_meters: 1000.0,
        max_resident_chunks: 64,
        max_entities_per_chunk: 64,
        region_bytes_per_chunk: 16 * 1024,
        load_radius_chunks: 2,
        unload_radius_chunks: 3,
    };
    let mut streamer = WorldChunkStreamer::new(config).unwrap();

    // Initial load in chunk (0, 0): 5x5 = 25 chunks
    let d0 = streamer.update_streaming_window(995.0, 500.0).unwrap();
    assert_eq!(d0.loaded.len(), 25);
    assert_eq!(d0.unloaded.len(), 0);

    // Cross into chunk (1, 0): loads x=3 column (5 chunks), unloads 0 because x=-2 is at dist 3 <= 3
    let d1 = streamer.update_streaming_window(1005.0, 500.0).unwrap();
    assert_eq!(d1.loaded.len(), 5);
    assert_eq!(d1.unloaded.len(), 0);
    assert_eq!(d1.resident_count, 30);

    // Oscillate 200 times across the x = 1000.0 chunk border: ZERO loads and ZERO unloads!
    for step in 0..200 {
        let cam_x = if step % 2 == 0 { 995.0 } else { 1005.0 };
        let diff = streamer.update_streaming_window(cam_x, 500.0).unwrap();
        assert_eq!(diff.loaded.len(), 0);
        assert_eq!(diff.unloaded.len(), 0);
        assert_eq!(diff.resident_count, 30);
    }

    let tel = streamer.telemetry();
    assert_eq!(tel.chunks_loaded_total, 30);
    assert_eq!(tel.chunks_unloaded_total, 0);
    assert!(tel.pool_capacity_invariant_ok);
}

#[test]
fn test_deterministic_distance_sorted_chunk_binding_and_pool_exhaustion() {
    let config = StreamerConfig {
        chunk_size_meters: 1000.0,
        max_resident_chunks: 25,
        max_entities_per_chunk: 16,
        region_bytes_per_chunk: 4096,
        load_radius_chunks: 2,
        unload_radius_chunks: 2,
    };
    let mut streamer = WorldChunkStreamer::new(config).unwrap();
    let cam_x = 510.0_f32;
    let cam_z = 520.0_f32;
    let diff = streamer.update_streaming_window(cam_x, cam_z).unwrap();
    assert_eq!(diff.loaded.len(), 25);
    assert_eq!(diff.loaded[0], ChunkCoord::new(0, 0));

    // Verify monotonic non-decreasing distance from camera across all 25 bound chunks
    for pair in diff.loaded.windows(2) {
        let (ax, az) = pair[0].world_center(1000.0);
        let (bx, bz) = pair[1].world_center(1000.0);
        let da = (ax - cam_x).powi(2) + (az - cam_z).powi(2);
        let db = (bx - cam_x).powi(2) + (bz - cam_z).powi(2);
        assert!(da <= db + 1e-3, "Expected {da} <= {db}");
    }

    // Pool exhaustion fails closed cleanly when max_resident_chunks < load window
    let undersized = StreamerConfig {
        max_resident_chunks: 4,
        load_radius_chunks: 1,
        unload_radius_chunks: 1,
        ..config
    };
    let mut small_streamer = WorldChunkStreamer::new(undersized).unwrap();
    assert!(matches!(
        small_streamer.update_streaming_window(500.0, 500.0),
        Err(EcsStreamError::ChunkPoolExhausted {
            max_resident_chunks: 4,
            ..
        })
    ));
    assert!(small_streamer.telemetry().pool_capacity_invariant_ok);
}

#[test]
fn test_cross_chunk_kinematic_migration_and_payload_relocation() {
    let config = StreamerConfig {
        chunk_size_meters: 1000.0,
        max_resident_chunks: 25,
        max_entities_per_chunk: 64,
        region_bytes_per_chunk: 16 * 1024,
        load_radius_chunks: 1,
        unload_radius_chunks: 1,
    };
    let mut streamer = WorldChunkStreamer::new(config).unwrap();
    // Resident window: [-1..=1] x [-1..=1]
    streamer.update_streaming_window(500.0, 500.0).unwrap();

    // Entity 1 crosses +X from (0, 0) into resident (1, 0) carrying a LinearRegion payload
    let h_east = streamer
        .spawn_entity(
            EntitySpawn::new([990.0, 2.0, 500.0], [50.0, 0.0, 0.0], 10)
                .with_payload(b"convoy_ai_blackboard_v3"),
        )
        .unwrap();
    // Entity 2 crosses diagonal (-X, -Z) from (0, 0) into resident (-1, -1)
    let h_diag = streamer
        .spawn_entity(
            EntitySpawn::new([5.0, 0.0, 5.0], [-30.0, 0.0, -30.0], 11)
                .with_payload(b"scout_drone_nav_state"),
        )
        .unwrap();
    // Entity 3 rockets past (1, 0) straight into non-resident (2, 0) -> horizon despawn
    let h_horizon = streamer
        .spawn_entity(EntitySpawn::new([1990.0, 0.0, 500.0], [100.0, 0.0, 0.0], 12))
        .unwrap();

    let report = streamer.step_world_kinematics(0.5).unwrap();
    assert_eq!(report.entities_integrated, 3);
    assert_eq!(report.cross_chunk_migrations, 2);
    assert_eq!(report.horizon_despawns, 1);
    assert_eq!(report.despawned_handles, vec![h_horizon]);

    // Old handles must immediately fail closed
    assert!(streamer.get_entity_pose(h_east).is_err());
    assert!(streamer.get_entity_pose(h_diag).is_err());
    assert!(streamer.get_entity_pose(h_horizon).is_err());

    let mig_east = report
        .migrations
        .iter()
        .find(|m| m.old_handle == h_east)
        .unwrap();
    assert_eq!(mig_east.from_chunk, ChunkCoord::new(0, 0));
    assert_eq!(mig_east.to_chunk, ChunkCoord::new(1, 0));
    let pose_east = streamer.get_entity_pose(mig_east.new_handle).unwrap();
    assert!((pose_east.pos_x - 1015.0).abs() < 1e-4);
    assert_eq!(
        streamer.read_entity_payload(mig_east.new_handle).unwrap(),
        b"convoy_ai_blackboard_v3"
    );

    // Even after unloading origin chunk (0, 0) by shifting camera to (2500, 500),
    // the migrated entity in (1, 0) retains its relocated LinearRegion payload intact!
    streamer.update_streaming_window(2500.0, 500.0).unwrap();
    assert!(!streamer.is_chunk_resident(ChunkCoord::new(0, 0)));
    assert!(streamer.is_chunk_resident(ChunkCoord::new(1, 0)));
    assert_eq!(
        streamer.read_entity_payload(mig_east.new_handle).unwrap(),
        b"convoy_ai_blackboard_v3"
    );
    assert!(streamer.telemetry().pool_capacity_invariant_ok);
}

#[test]
fn test_non_finite_dt_and_nan_inf_velocity_rejection() {
    let mut streamer = WorldChunkStreamer::new(StreamerConfig::default()).unwrap();
    streamer.update_streaming_window(500.0, 500.0).unwrap();

    // Reject NaN/Inf at entity spawn
    assert!(matches!(
        streamer.spawn_entity(EntitySpawn::new([0.0, 0.0, 0.0], [f32::NAN, 0.0, 0.0], 1)),
        Err(EcsStreamError::NonFiniteState(_))
    ));
    assert!(matches!(
        streamer.spawn_entity(EntitySpawn::new(
            [0.0, 0.0, 0.0],
            [f32::INFINITY, 0.0, 0.0],
            1
        )),
        Err(EcsStreamError::NonFiniteState(_))
    ));
    assert!(matches!(
        streamer.spawn_entity(EntitySpawn::new(
            [f32::NEG_INFINITY, 0.0, 0.0],
            [0.0, 0.0, 0.0],
            1
        )),
        Err(EcsStreamError::NonFiniteState(_))
    ));

    let valid = streamer
        .spawn_entity(EntitySpawn::new([100.0, 0.0, 100.0], [10.0, 0.0, 5.0], 1))
        .unwrap();

    // Reject NaN/Inf velocity mutation
    assert!(matches!(
        streamer.set_entity_velocity(valid, 0.0, f32::NAN, 0.0),
        Err(EcsStreamError::NonFiniteState(_))
    ));

    // Reject NaN, Inf, and negative dt in step_world_kinematics
    assert!(matches!(
        streamer.step_world_kinematics(f32::NAN),
        Err(EcsStreamError::NonFiniteState(_))
    ));
    assert!(matches!(
        streamer.step_world_kinematics(f32::INFINITY),
        Err(EcsStreamError::NonFiniteState(_))
    ));
    assert!(matches!(
        streamer.step_world_kinematics(-0.016),
        Err(EcsStreamError::NonFiniteState(_))
    ));

    // Inject corrupted NaN directly into SoA column and verify atomic pre-step rejection
    let pool_idx = streamer
        .chunk_slot(ChunkCoord::new(0, 0))
        .unwrap()
        .pool_index();
    let second = streamer
        .spawn_entity(EntitySpawn::new([200.0, 0.0, 200.0], [1.0, 0.0, 1.0], 2))
        .unwrap();
    streamer.pool_slot_mut(pool_idx).unwrap().vel_z[1] = f32::NAN;

    assert!(matches!(
        streamer.step_world_kinematics(0.1),
        Err(EcsStreamError::NonFiniteState(_))
    ));
    // First entity's position MUST remain untouched (atomic Pass-1 validation)
    assert_eq!(streamer.get_entity_pose(valid).unwrap().pos_x, 100.0);
    let _ = second;
}

#[test]
fn test_region_oom_and_entity_capacity_bounds_fail_closed() {
    let config = StreamerConfig {
        chunk_size_meters: 1000.0,
        max_resident_chunks: 16,
        max_entities_per_chunk: 2,
        region_bytes_per_chunk: 128,
        load_radius_chunks: 1,
        unload_radius_chunks: 1,
    };
    let mut streamer = WorldChunkStreamer::new(config).unwrap();
    streamer.update_streaming_window(500.0, 500.0).unwrap();

    // Oversized payload fails closed with RegionOutOfMemory without consuming an entity row
    assert!(matches!(
        streamer.spawn_entity(
            EntitySpawn::new([100.0, 0.0, 100.0], [0.0, 0.0, 0.0], 1)
                .with_payload(&[0xFF; 256])
        ),
        Err(EcsStreamError::RegionOutOfMemory {
            source: OomError::OutOfMemory { .. },
            ..
        })
    ));

    let _e0 = streamer
        .spawn_entity(
            EntitySpawn::new([100.0, 0.0, 100.0], [0.0, 0.0, 0.0], 1)
                .with_payload(&[0x11; 32]),
        )
        .unwrap();
    let _e1 = streamer
        .spawn_entity(
            EntitySpawn::new([200.0, 0.0, 200.0], [0.0, 0.0, 0.0], 1)
                .with_payload(&[0x22; 32]),
        )
        .unwrap();

    // 3rd entity in the same chunk fails closed with ChunkEntityCapacityExceeded
    assert!(matches!(
        streamer.spawn_entity(EntitySpawn::new([300.0, 0.0, 300.0], [0.0, 0.0, 0.0], 1)),
        Err(EcsStreamError::ChunkEntityCapacityExceeded {
            max_entities_per_chunk: 2,
            ..
        })
    ));
    assert!(streamer.telemetry().pool_capacity_invariant_ok);
}

#[test]
fn test_1000_step_100km_open_world_traversal_zero_pool_reallocations() {
    // 100 km x 100 km open world (100 x 100 sectors of 1,000m x 1,000m).
    // Fixed 64-chunk pool * 64 KiB LinearRegion = 4 MiB static arena footprint.
    let config = StreamerConfig {
        chunk_size_meters: 1000.0,
        max_resident_chunks: 64,
        max_entities_per_chunk: 256,
        region_bytes_per_chunk: 64 * 1024,
        load_radius_chunks: 2,
        unload_radius_chunks: 3,
    };
    let mut streamer = WorldChunkStreamer::new(config).unwrap();

    let sector_heightmap_patch = [0x5A_u8; 4096]; // 4 KiB voxel/heightmap patch per loaded sector
    let entity_ai_blob = [0xC3_u8; 64]; // 64 B AI/dialog state per entity
    let mut sample_stale_handles = Vec::with_capacity(64);

    // 1,000-step high-speed traversal sweeping across the entire 100 km x 100 km world!
    for step in 0..1000_u32 {
        // Serpentine high-speed path covering [0 .. 99,500m] in X and [0 .. 99,500m] in Z
        // (~1,000m advance per step => continuous chunk loads & O(1) unloads every step!)
        let row_band = step / 100; // 0..10 bands across Z (0 km .. 99 km)
        let col_step = step % 100; // 0..100 km sweep across X
        let cam_x = if row_band % 2 == 0 {
            col_step as f32 * 1000.0 + 500.0
        } else {
            (99 - col_step) as f32 * 1000.0 + 500.0
        };
        let cam_z = (row_band as f32 * 10_000.0 + (col_step as f32) * 95.0).min(99_500.0);

        let diff = streamer.update_streaming_window(cam_x, cam_z).unwrap();

        // Populate every newly streamed sector with a 4 KiB heightmap blob in its LinearRegion
        for &chunk in &diff.loaded {
            let (ep, slice) = streamer
                .alloc_chunk_payload(chunk, &sector_heightmap_patch, 16)
                .unwrap();
            assert_eq!(streamer.read_chunk_payload(chunk, ep, &slice).unwrap().len(), 4096);
        }

        // Spawn 120 entities per step across newly loaded / camera chunks => 120,000 cumulative entities!
        let target_chunks: &[ChunkCoord] = if !diff.loaded.is_empty() {
            &diff.loaded
        } else {
            std::slice::from_ref(&diff.camera_chunk)
        };

        for i in 0..120_u32 {
            let chunk = target_chunks[(i as usize) % target_chunks.len()];
            let (min_x, min_z) = chunk.world_min(1000.0);
            let px = min_x + 50.0 + ((i * 37) % 900) as f32;
            let pz = min_z + 50.0 + ((i * 53) % 900) as f32;
            let vx = if i % 4 == 0 { 120.0 } else { -15.0 };
            let vz = if i % 3 == 0 { 80.0 } else { 10.0 };

            if let Ok(h) = streamer.spawn_entity(
                EntitySpawn::new([px, 12.0, pz], [vx, 0.0, vz], i % 16)
                    .with_payload(&entity_ai_blob),
            ) {
                if i == 0 && sample_stale_handles.len() < 64 && step < 800 {
                    sample_stale_handles.push(h);
                }
            }
        }

        // Integrate world kinematics & perform frustum culling on every step
        let _kin = streamer.step_world_kinematics(0.25).unwrap();
        let frustum = Frustum2D::new(cam_x, cam_z, 1.0, 0.2, 0.5, 3500.0);
        let vis = streamer.visible_resident_chunks(&frustum);
        assert!(vis.contains(&diff.camera_chunk));

        // Zero pooled Vec / LinearRegion heap reallocations invariant at every step!
        assert!(
            streamer.check_pool_capacity_invariant(),
            "Pool capacity invariant violated at step {step}"
        );
    }

    // All early handles from long-unloaded chunks far behind the camera must fail closed!
    let mut trapped = 0_usize;
    for old_h in sample_stale_handles {
        if !streamer.is_chunk_resident(old_h.chunk) {
            assert!(matches!(
                streamer.get_entity_pose(old_h),
                Err(EcsStreamError::StaleChunkEpoch { .. })
            ));
            trapped += 1;
        }
    }
    assert!(trapped > 0);

    let tel = streamer.telemetry();
    assert!(tel.pool_capacity_invariant_ok);
    assert!(
        tel.entities_spawned_total >= 100_000,
        "Expected >= 100,000 cumulative entities, got {}",
        tel.entities_spawned_total
    );
    assert!(
        tel.region_bytes_allocated_total >= 15 * 1024 * 1024,
        "Expected >= 15 MiB cumulative LinearRegion payload bytes, got {}",
        tel.region_bytes_allocated_total
    );
    assert!(
        tel.chunks_loaded_total > 4_000,
        "Expected > 4,000 streamed chunks across 100km traversal, got {}",
        tel.chunks_loaded_total
    );
    assert!(tel.chunks_unloaded_total > 4_000);
    assert_eq!(tel.region_o1_resets, tel.chunks_unloaded_total);
    assert!(tel.cross_chunk_migrations > 0);
}
