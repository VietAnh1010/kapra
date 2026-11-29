From Stdlib Require Import Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlChar ExtrOcamlNativeString.
(*From Stdlib Require Import ExtrOcamlNatInt ExtrOcamlZInt.
Print LoadPath.*)
From shift_reset.interpreter Require Import interpreter.

Extraction Language OCaml.
(*Extraction "interpreter.ml" run_comp.*)
Recursive Extraction run_comp.
