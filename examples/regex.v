From Stdlib Require Import List String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.
From examples Require Import common.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope term_scope.

Example fail :=
  <{ fun () => perform `"Fail" }>.

Example flip :=
  <{ fun () => perform `"Flip" }>.

Example ndfa :=
  <{ fix "go" ("r", "l") :=
       match "r" with
       | `"Char" "c" =>
           match "l" with
           | [] => fail ()
           | "h" :: "t" => if "h" = "c" then "t" else fail ()
           end
       | `"Concat" ("r1", "r2") =>
           let "l" := "go" ("r1", "l") in
           "go" ("r2", "l")
       | `"Union" ("r1", "r2") =>
           let "b" := flip () in
           if "b" then "go" ("r1", "l") else "go" ("r2", "l")
       | `"Star" "r'" =>
           let "b" := flip () in
           if "b" then "l"
           else
             let "l" := "go" ("r'", "l") in
             "go" ("r", "l")
       end }>.

Example accept :=
  <{ fun "args" =>
       let "counter" := ref 0 in
       let "answer" :=
         try
           (handle (ndfa "args") with
            | return "l" =>
                "counter" <- !"counter" + 1;
                match "l" with
                | [] => raise `"Accept"
                | _ :: _ => '"no"
                end
            | `"Fail", _ => '"no"
            | `"Flip", "k" => "k" true; "k" false
            end)
         with
         | `"Accept" => '"yes"
         end
       in
       "answer", !"counter" }>.

Inductive regex (A : Type) : Type :=
| Char : A -> regex A
| Concat : regex A -> regex A -> regex A
| Union : regex A -> regex A -> regex A
| Star : regex A -> regex A.

Arguments Char {A} _.
Arguments Concat {A} _ _.
Arguments Union {A} _ _.
Arguments Star {A} _.

Fixpoint regex_int_to_expr (r : regex Z) : expr :=
  match r with
  | Char c => <{ `"Char" c }>
  | Concat r1 r2 => <{ `"Concat" ({regex_int_to_expr r1}, {regex_int_to_expr r2}) }>
  | Union r1 r2 => <{ `"Union" ({regex_int_to_expr r1}, {regex_int_to_expr r2}) }>
  | Star r' => <{ `"Star" {regex_int_to_expr r'} }>
  end.

Definition eval_accept (fuel : nat) (r : regex Z) (l : list Z) :=
  eval_comp fuel <{ accept ({regex_int_to_expr r}, {list_int_to_expr l}) }>.

Definition test_accept (fuel : nat) (r : regex Z) (l : list Z) (t : comp) :=
  eval_accept fuel r l = eval_comp 1 t.

Compute (eq_refl : test_accept 1000 (Concat (Char 67) (Char 69)) [0] <{ '"no", 0 }>).
Compute (eq_refl : test_accept 1000 (Concat (Char 67) (Char 69)) [67; 69] <{ '"yes", 1 }>).

Compute (eq_refl : test_accept 1000 (Star (Concat (Char 7) (Char 12))) [] <{ '"yes", 1 }>).
Compute (eq_refl : test_accept 1000 (Star (Concat (Char 7) (Char 12))) [7] <{ '"no", 1 }>).
Compute (eq_refl : test_accept 1000 (Star (Concat (Char 7) (Char 12))) [7; 12] <{ '"yes", 2 }>).
Compute (eq_refl : test_accept 1000 (Star (Concat (Char 7) (Char 12))) [7; 12; 7] <{ '"no", 2 }>).
Compute (eq_refl : test_accept 1000 (Star (Concat (Char 7) (Char 12))) [7; 12; 7; 12] <{ '"yes", 3 }>).
