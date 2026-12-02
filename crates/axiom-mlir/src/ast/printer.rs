#![forbid(unsafe_code)]

use super::block::MlirBlock;
use super::module::MlirModule;
use super::ops::{MlirAttr, MlirOp};
use super::types::MlirType;
use super::values::MlirValue;
use std::fmt::Write;

#[derive(Default)]
pub struct MlirPrinter {
    indent_level: usize,
}


impl MlirPrinter {
    pub fn print_module(module: &MlirModule) -> String {
        let mut printer = Self::default();
        let mut out = String::new();
        printer.emit_module(&mut out, module);
        out
    }

    fn emit_module(&mut self, out: &mut String, module: &MlirModule) {
        write!(out, "module @{}", module.name).unwrap();
        if !module.attributes.is_empty() {
            write!(out, " attributes {{ ").unwrap();
            for (i, (k, v)) in module.attributes.iter().enumerate() {
                if i > 0 {
                    write!(out, ", ").unwrap();
                }
                write!(out, "{k} = ").unwrap();
                self.emit_attr(out, v);
            }
            write!(out, " }}").unwrap();
        }
        writeln!(out, " {{").unwrap();
        self.indent_level += 1;

        for block in &module.body.blocks {
            self.emit_block(out, block);
        }

        self.indent_level -= 1;
        writeln!(out, "}}").unwrap();
    }

    pub fn emit_block(&mut self, out: &mut String, block: &MlirBlock) {
        if !block.label.is_empty() {
            self.write_indent(out);
            write!(out, "^{}:", block.label).unwrap();
            if !block.args.is_empty() {
                write!(out, "(").unwrap();
                for (i, (val, ty)) in block.args.iter().enumerate() {
                    if i > 0 {
                        write!(out, ", ").unwrap();
                    }
                    self.emit_value(out, val);
                    write!(out, ": ").unwrap();
                    self.emit_type(out, ty);
                }
                write!(out, ")").unwrap();
            }
            writeln!(out).unwrap();
        }

        for op in &block.ops {
            self.emit_op(out, op);
        }
    }

    pub fn emit_op(&mut self, out: &mut String, op: &MlirOp) {
        self.write_indent(out);

        // Results
        if !op.results.is_empty() {
            for (i, (val, _)) in op.results.iter().enumerate() {
                if i > 0 {
                    write!(out, ", ").unwrap();
                }
                self.emit_value(out, val);
            }
            write!(out, " = ").unwrap();
        }

        // Op Full Name
        write!(out, "{}.{}", op.dialect, op.op_name).unwrap();

        // Operands
        if !op.operands.is_empty() {
            write!(out, " ").unwrap();
            for (i, val) in op.operands.iter().enumerate() {
                if i > 0 {
                    write!(out, ", ").unwrap();
                }
                self.emit_value(out, val);
            }
        }

        // Attributes
        if !op.attributes.is_empty() {
            write!(out, " {{").unwrap();
            for (i, (k, v)) in op.attributes.iter().enumerate() {
                if i > 0 {
                    write!(out, ", ").unwrap();
                }
                write!(out, "{k} = ").unwrap();
                self.emit_attr(out, v);
            }
            write!(out, "}}").unwrap();
        }

        // Nested Regions
        if !op.regions.is_empty() {
            for region in &op.regions {
                writeln!(out, " ({{").unwrap();
                self.indent_level += 1;
                for block in &region.blocks {
                    self.emit_block(out, block);
                }
                self.indent_level -= 1;
                self.write_indent(out);
                write!(out, "}})").unwrap();
            }
        }

        // Type signature
        if !op.results.is_empty() {
            write!(out, " : ").unwrap();
            if op.results.len() == 1 {
                self.emit_type(out, &op.results[0].1);
            } else {
                write!(out, "(").unwrap();
                for (i, (_, ty)) in op.results.iter().enumerate() {
                    if i > 0 {
                        write!(out, ", ").unwrap();
                    }
                    self.emit_type(out, ty);
                }
                write!(out, ")").unwrap();
            }
        }

        writeln!(out).unwrap();
    }

    pub fn emit_value(&self, out: &mut String, val: &MlirValue) {
        write!(out, "{val}").unwrap();
    }

    pub fn emit_type(&self, out: &mut String, ty: &MlirType) {
        write!(out, "{ty}").unwrap();
    }

    pub fn emit_attr(&self, out: &mut String, attr: &MlirAttr) {
        match attr {
            MlirAttr::String(s) => write!(out, "\"{s}\"").unwrap(),
            MlirAttr::Int(v, _) => write!(out, "{v}").unwrap(),
            MlirAttr::Float(f) => write!(out, "{f}").unwrap(),
            MlirAttr::Bool(b) => write!(out, "{b}").unwrap(),
            MlirAttr::Type(t) => self.emit_type(out, t),
            MlirAttr::Symbol(s) => write!(out, "@{s}").unwrap(),
            MlirAttr::Array(arr) => {
                write!(out, "[").unwrap();
                for (i, item) in arr.iter().enumerate() {
                    if i > 0 {
                        write!(out, ", ").unwrap();
                    }
                    self.emit_attr(out, item);
                }
                write!(out, "]").unwrap();
            }
            MlirAttr::Dict(dict) => {
                write!(out, "{{").unwrap();
                for (i, (k, v)) in dict.iter().enumerate() {
                    if i > 0 {
                        write!(out, ", ").unwrap();
                    }
                    write!(out, "{k} = ").unwrap();
                    self.emit_attr(out, v);
                }
                write!(out, "}}").unwrap();
            }
        }
    }

    fn write_indent(&self, out: &mut String) {
        for _ in 0..self.indent_level {
            out.push_str("  ");
        }
    }
}
