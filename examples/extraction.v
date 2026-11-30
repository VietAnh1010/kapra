From Stdlib Require Import Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlChar ExtrOcamlNativeString.
(*From Stdlib Require Import ExtrOcamlNatInt ExtrOcamlZInt.
Print LoadPath.*)
From kapra.interpreter Require Import interpreter.

Extraction Language OCaml.
(*Extraction "interpreter.ml" run_comp.*)
Recursive Extraction run_comp.
