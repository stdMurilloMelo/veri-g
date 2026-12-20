/-!
# Syntax of G (phase 1: pure core)

Abstract syntax for the phase 1 subset of G: integer expressions,
assignment, I/O, conditionals and loops. Every phase 1 program is a valid
G program.

Design notes:
* Values are `BitVec 32`. Comparisons and division are signed.
* `+`, `-` and unary `-` are undefined on signed overflow: the C compiler
  emits MIPS `add`/`sub`, which trap, and MARS stops the program. `*` wraps
  (MIPS `mul` never traps).
* Booleans are C-style: `0` is false, anything else is true, and comparisons
  return `1` or `0`. Conditions are compared against zero, like `beq $zero`
  in the generated MIPS.
* Expressions are pure: they read variables but change nothing. In full G,
  assignment is an expression (`y = (x = 5) + 1`), evaluated left to right,
  with function arguments evaluated right to left. That arrives in phase 3
  with functions and arrays. Here assignment is a statement.
* `&` and `|` evaluate both operands (no short-circuit), as in the C
  compiler.
* `/` by zero is undefined: MIPS leaves `lo` unchanged, so the result
  depends on state the source program can't see. `INT_MIN / -1` is defined
  and wraps to `INT_MIN`.
* Phase 1 has no types: `leia` always reads an int and `escreva e` always
  prints an int. `car`, declarations and typing come in phase 2.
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

/-! ## Operator semantics (shared by source and machine) -/

/-- C-style truth value: `true ↦ 1`, `false ↦ 0`. -/
def boolToVal (b : Bool) : Val :=
  b.toNat

def valToBool (v : Val) : Bool :=
  v != 0

def UnOp.eval : UnOp → Val → Option Val
  | .neg, v => if BitVec.negOverflow v then none else some (-v)
  | .not, v => some (boolToVal (v == 0))

/-- `none` on signed overflow of `add` or `sub`, and on division by zero. -/
def BinOp.eval : BinOp → Val → Val → Option Val
  | .add, a, b => if BitVec.saddOverflow a b then none else some (a.add b)
  | .sub, a, b => if BitVec.ssubOverflow a b then none else some (a.sub b)
  | .mul, a, b => some (a.mul b)
  | .div, a, b => if b = 0 then none else some (a.sdiv b)
  | .lt,  a, b => some (boolToVal (a.slt b))
  | .gt,  a, b => some (boolToVal (b.slt a))
  | .le,  a, b => some (boolToVal (a.sle b))
  | .ge,  a, b => some (boolToVal (b.sle a))
  | .eq,  a, b => some (boolToVal (a == b))
  | .neq, a, b => some (boolToVal (a != b))
  | .and, a, b => some (boolToVal (valToBool a && valToBool b))
  | .or,  a, b => some (boolToVal (valToBool a || valToBool b))

end VeriG
