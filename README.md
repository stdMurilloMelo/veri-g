# VeriG: a verified compiler for G in Lean 4

Formal semantics and a verified compiler for G (Goianinha), the teaching
language of the UFG Compilers course. Companion to the unverified C
implementation, [g-compiler](https://github.com/stdMurilloMelo/g-compiler).

Lean `v4.37.0`, no dependencies. Build with `lake build`.

## Status

Phase 1 in progress.

| File | Content | Status |
|------|---------|--------|
| `VeriG/Syntax.lean` | AST, values, operators, I/O events | done |
| `VeriG/Source.lean` | expression evaluator, big-step semantics with traces | done |
| `VeriG/Tests.lean` | `#guard` tests, hand-built `Exec` derivations | done |
| `VeriG/Machine.lean` | stack machine, `Step` / `Steps` | in progress |
| `VeriG/Compiler.lean` | compiler from statements to stack code | todo |
| `VeriG/Correctness.lean` | compiler correctness theorem | todo |

## Roadmap

1. Core: pure expressions, assignment, I/O, `se` and `enquanto`, compiled
   to a stack machine. Correctness for programs that terminate.
2. Types: `int` and `car`, declarations, scoped blocks, and a type checker
   proved sound.
3. G-V2: functions, recursion, globals and arrays. Assignment and calls
   become expressions with effects. A small-step semantics covers programs
   that never terminate.
4. MIPS: a backend for a MIPS subset and a MIPS interpreter in Lean, tested
   against MARS on the same programs.
5. Optional: optimizations, a verified parser.

## Semantic decisions

Settled by checking the C compiler and MIPS behaviour:

- Values are 32-bit (`BitVec 32`). Comparisons and division are signed.
- `+`, `-` and unary `-` are undefined on signed overflow: the C compiler
  emits `add`/`sub`, which trap in MARS. `*` wraps.
- Booleans are C-style: `0` is false, anything else is true.
- `&` and `|` evaluate both operands (no short-circuit).
- Expressions are evaluated left to right. Function arguments are evaluated
  right to left: in `h(f(1), g(2))`, `g(2)` runs first.
- `/` by zero is undefined behaviour (MIPS leaves `lo` unchanged).
  `INT_MIN / -1` wraps to `INT_MIN`.
