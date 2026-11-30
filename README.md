# Kapra

Kapra is a dynamically typed, call-by-value research language with delimited
control operators, deep and shallow algebraic effect handlers, and
exceptions. Its syntax and fuel-bounded definitional interpreter are written
in Rocq, and programs are Rocq terms written with the notations in
`kapra/core/syntax_notation.v`.

The name is Capra, the goat genus, with a K for `kont`, the continuation type.

## Features

- Delimited control: `shift` and `reset`, `control` and `prompt`
- Effect handlers: `perform`, deep `handle` and `shallow handle`
- Exceptions: `raise` and `try`
- Pattern matching, tuples, records, variants, references, arrays, `while`
  and `for` loops, and mutually recursive functions

## Layout

| Directory | Contents |
|---|---|
| `kapra/lib/` | maps and functions on base types |
| `kapra/core/` | syntax, notations and values |
| `kapra/monad/` | monad library |
| `kapra/interpreter/` | definitional interpreter |
| `proofs/` | monad laws and interpreter lemmas |
| `examples/` | example programs |
| `examples/stdlib/` | library modules written in Kapra |

## Building

Requires Rocq 9.2.

```sh
make                 # build everything in _RocqProject
make check-examples  # check examples/*.v
```
