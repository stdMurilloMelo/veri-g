/-!
# Syntax of G (phase 1: pure core)

Write a short design note here in your own words: values, booleans,
pure expressions, what is left out for later phases.
-/

namespace VeriG

abbrev Ident := String
abbrev Val := BitVec 32

/-! ## Operators -/

inductive UnOp where
  | neg   -- unary `-`
  | not   -- not `!`
  deriving Repr, DecidableEq

inductive BinOp where
  | add | sub | mul | div
  | eq  | neq | lt  | gt | le | ge
  | and | or
  deriving Repr, DecidableEq

/-! ## Expressions and statements -/

inductive Expr where
  | const (v : Val)
  | var (x : Ident)
  | unop (op : UnOp) (e : Expr) 
  | binop (op : BinOp) (e₁ e₂ : Expr)
  deriving Repr

inductive Stmt where
  | skip
  | assign (x : Ident) (e : Expr)
  | read (x : Ident)
  | write (x : Expr)
  | writeStr (str : String)
  | newline
  | seq (s₁ s₂ : Stmt)
  | ifstmt (c : Expr) (s₁ s₂ : Stmt)
  | while (c : Expr) (s : Stmt)
  deriving Repr

/-! ## Observable events -/

inductive Event where
  | readInt (v : Val)
  | writeInt (v : Val)
  | writeStr (str : String)
  | newline
  deriving Repr, DecidableEq

abbrev Trace := List Event

end VeriG
