use axiom_codec::lexer::{tokenize, TokenKind};

#[test]
fn test_single_token_atomicity_normative_lexemes() {
    let keywords_src = "mod fn let mut type eff with pure req ens ret if then else match case loop end reg mutual";
    let tokens = tokenize(keywords_src).unwrap();

    let expected = vec![
        TokenKind::KwMod,
        TokenKind::KwFn,
        TokenKind::KwLet,
        TokenKind::KwMut,
        TokenKind::KwType,
        TokenKind::KwEff,
        TokenKind::KwWith,
        TokenKind::KwPure,
        TokenKind::KwReq,
        TokenKind::KwEns,
        TokenKind::KwRet,
        TokenKind::KwIf,
        TokenKind::KwThen,
        TokenKind::KwElse,
        TokenKind::KwMatch,
        TokenKind::KwCase,
        TokenKind::KwLoop,
        TokenKind::KwEnd,
        TokenKind::KwReg,
        TokenKind::KwMutual,
        TokenKind::Eof,
    ];

    let kinds: Vec<TokenKind> = tokens.into_iter().map(|t| t.kind).collect();
    assert_eq!(kinds, expected);

    let types_src = "u8 u16 u32 u64 i8 i16 i32 i64 f32 f64 bool unit";
    let type_tokens = tokenize(types_src).unwrap();
    let expected_types = vec![
        TokenKind::TyU8,
        TokenKind::TyU16,
        TokenKind::TyU32,
        TokenKind::TyU64,
        TokenKind::TyI8,
        TokenKind::TyI16,
        TokenKind::TyI32,
        TokenKind::TyI64,
        TokenKind::TyF32,
        TokenKind::TyF64,
        TokenKind::TyBool,
        TokenKind::TyUnit,
        TokenKind::Eof,
    ];
    let type_kinds: Vec<TokenKind> = type_tokens.into_iter().map(|t| t.kind).collect();
    assert_eq!(type_kinds, expected_types);
}
