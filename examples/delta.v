From Stdlib Require Import String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope term_scope.

Example nat_iterator :=
  <{ fun "n" =>
       let "seed" := ref "n" in
       fun () =>
         let "x" := !"seed" in
         "seed" <- "x" + 1;
         "x" }>.

Example map_iterator :=
  <{ fun ("f", "it") () => let "x" := "it" () in "f" "x" }>.

Example zip_with_iterator :=
  <{ fun `("f", "it1", "it2") () =>
       let "x" := "it1" () in
       let "y" := "it2" () in
       "f" ("x", "y") }>.

Example delta_iterator :=
  <{ fun ("p", "it") =>
       let "prev" := ref "p" in
       fun () =>
         let "x" := "it" () in
         let "y" := !"prev" in
         "prev" <- "x";
         "x" - "y" }>.

Example delta_n :=
  <{ fix "delta_n" ("it", "n") :=
       if "n" = 0 then "it"
       else
         let "it" := "delta_n" ("it", "n" - 1) in
         let "p" := "it" () in
         delta_iterator ("p", "it") }>.

Definition eval_delta_n (fuel : nat) (it : comp) (n k : Z) :=
  eval_comp fuel
  <{ let "it" := it in
     let "it" := delta_n ("it", n) in
     let "r" := ref [] in
     (for "i" from 0 upto k do
        let "v" := "it" () in
        "r" <- "v" :: !"r");
     !"r" }>.

Definition test_delta_n (fuel : nat) (it : comp) (n k : Z) (t : comp) :=
  eval_delta_n fuel it n k = eval_comp 1 t.

Compute (eq_refl : test_delta_n 10 <{ nat_iterator 0 }> 0 5 <{ [5; 4; 3; 2; 1; 0] }>).
Compute (eq_refl : test_delta_n 10 <{ nat_iterator 0 }> 1 5 <{ [1; 1; 1; 1; 1; 1] }>).
Compute (eq_refl : test_delta_n 10 <{ nat_iterator 0 }> 2 5 <{ [0; 0; 0; 0; 0; 0] }>).

Example square_iterator :=
  <{ fun "n" =>
       let "it" := nat_iterator "n" in
       let "f" "x" := "x" * "x" in
       map_iterator ("f", "it") }>.

Compute (eq_refl : test_delta_n 10 <{ square_iterator 0 }> 0 5 <{ [25; 16; 9; 4; 1; 0] }>).
Compute (eq_refl : test_delta_n 10 <{ square_iterator 0 }> 1 5 <{ [11; 9; 7; 5; 3; 1] }>).
Compute (eq_refl : test_delta_n 10 <{ square_iterator 0 }> 2 5 <{ [2; 2; 2; 2; 2; 2] }>).
Compute (eq_refl : test_delta_n 10 <{ square_iterator 0 }> 3 5 <{ [0; 0; 0; 0; 0; 0] }>).

Example cube_iterator :=
  <{ fun "n" =>
       let "it" := nat_iterator "n" in
       let "f" "x" := "x" * "x" * "x" in
       map_iterator ("f", "it") }>.

Compute (eq_refl : test_delta_n 10 <{ cube_iterator 0 }> 0 5 <{ [125; 64; 27; 8; 1; 0] }>).
Compute (eq_refl : test_delta_n 10 <{ cube_iterator 0 }> 1 5 <{ [91; 61; 37; 19; 7; 1] }>).
Compute (eq_refl : test_delta_n 10 <{ cube_iterator 0 }> 2 5 <{ [36; 30; 24; 18; 12; 6] }>).
Compute (eq_refl : test_delta_n 10 <{ cube_iterator 0 }> 3 5 <{ [6; 6; 6; 6; 6; 6] }>).
Compute (eq_refl : test_delta_n 15 <{ cube_iterator 0 }> 4 5 <{ [0; 0; 0; 0; 0; 0] }>).

Example x3_x2_iterator :=
  <{ fun "n" =>
       let "it1" := cube_iterator "n" in
       let "it2" := square_iterator "n" in
       let "f" ("x", "y") := "x" + "y" in
       zip_with_iterator `("f", "it1", "it2") }>.

Compute (eq_refl : test_delta_n 10 <{ x3_x2_iterator 0 }> 0 5 <{ [150; 80; 36; 12; 2; 0] }>).
Compute (eq_refl : test_delta_n 10 <{ x3_x2_iterator 0 }> 1 5 <{ [102; 70; 44; 24; 10; 2] }>).
Compute (eq_refl : test_delta_n 10 <{ x3_x2_iterator 0 }> 2 5 <{ [38; 32; 26; 20; 14; 8] }>).
Compute (eq_refl : test_delta_n 15 <{ x3_x2_iterator 0 }> 3 5 <{ [6; 6; 6; 6; 6; 6] }>).
Compute (eq_refl : test_delta_n 15 <{ x3_x2_iterator 0 }> 4 5 <{ [0; 0; 0; 0; 0; 0] }>).
