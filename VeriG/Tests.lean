import VeriG.Syntax

/-!
# Regression tests

`#guard` checks run at build time: if any result changes, `lake build` fails.
-/

namespace VeriG.Tests

open VeriG

abbrev INT_MAX : Val := BitVec.intMax 32
abbrev INT_MIN : Val := BitVec.intMin 32

/-! ## Unary operators -/

#guard UnOp.eval .neg 5 == some (-5)
#guard UnOp.eval .neg (-5) == some 5
#guard UnOp.eval .neg 0 == some 0
#guard UnOp.eval .neg INT_MAX == some (INT_MIN + 1)
#guard UnOp.eval .neg INT_MIN == none          -- overflow: MIPS `sub` traps

#guard UnOp.eval .not 0 == some 1
#guard UnOp.eval .not 1 == some 0
#guard UnOp.eval .not 5 == some 0
#guard UnOp.eval .not (-1) == some 0

/-! ## Arithmetic -/

#guard BinOp.eval .add 2 3 == some 5
#guard BinOp.eval .add (-2) 3 == some 1
#guard BinOp.eval .add INT_MAX 1 == none       -- overflow: MIPS `add` traps
#guard BinOp.eval .add INT_MIN (-1) == none
#guard BinOp.eval .add INT_MAX INT_MIN == some (-1)

#guard BinOp.eval .sub 2 3 == some (-1)
#guard BinOp.eval .sub INT_MIN 1 == none       -- overflow: MIPS `sub` traps
#guard BinOp.eval .sub INT_MAX (-1) == none
#guard BinOp.eval .sub 0 INT_MAX == some (INT_MIN + 1)

#guard BinOp.eval .mul 6 7 == some 42
#guard BinOp.eval .mul (-6) 7 == some (-42)
#guard BinOp.eval .mul INT_MAX 2 == some (-2)  -- wraps: MIPS `mul` never traps

#guard BinOp.eval .div 7 2 == some 3
#guard BinOp.eval .div (-7) 2 == some (-3)     -- truncates toward zero
#guard BinOp.eval .div 7 (-2) == some (-3)
#guard BinOp.eval .div 7 0 == none             -- MIPS leaves `lo` unchanged
#guard BinOp.eval .div INT_MIN (-1) == some INT_MIN  -- wraps

/-! ## Comparisons (signed), each on less / equal / greater -/

#guard BinOp.eval .lt 2 3 == some 1
#guard BinOp.eval .lt 2 2 == some 0
#guard BinOp.eval .lt 3 2 == some 0
#guard BinOp.eval .lt (-1) 0 == some 1         -- signed, not unsigned

#guard BinOp.eval .le 2 3 == some 1
#guard BinOp.eval .le 2 2 == some 1
#guard BinOp.eval .le 3 2 == some 0
#guard BinOp.eval .le (-1) 0 == some 1

#guard BinOp.eval .gt 2 3 == some 0
#guard BinOp.eval .gt 2 2 == some 0
#guard BinOp.eval .gt 3 2 == some 1
#guard BinOp.eval .gt 0 (-1) == some 1

#guard BinOp.eval .ge 2 3 == some 0
#guard BinOp.eval .ge 2 2 == some 1
#guard BinOp.eval .ge 3 2 == some 1
#guard BinOp.eval .ge 0 (-1) == some 1

#guard BinOp.eval .eq 2 3 == some 0
#guard BinOp.eval .eq 2 2 == some 1
#guard BinOp.eval .eq (-1) (-1) == some 1

#guard BinOp.eval .neq 2 3 == some 1
#guard BinOp.eval .neq 2 2 == some 0

/-! ## Logical operators (C-style truth, not bitwise) -/

#guard BinOp.eval .and 2 4 == some 1           -- bitwise would give 0
#guard BinOp.eval .and 1 0 == some 0
#guard BinOp.eval .and 0 0 == some 0
#guard BinOp.eval .and (-1) 1 == some 1

#guard BinOp.eval .or 0 0 == some 0
#guard BinOp.eval .or 0 5 == some 1
#guard BinOp.eval .or 2 4 == some 1

end VeriG.Tests
