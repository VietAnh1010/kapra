From Stdlib Require Import String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.
From examples.stdlib Require Import list queue.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope term_scope.

Example fork :=
  <{ fun "f" => perform (`"Fork" "f") }>.

Example yield :=
  <{ fun () => perform `"Yield" }>.

Example run :=
  <{ fun "f" =>
       let "Queue" := Queue in
       let "q" := "Queue".`"create" () in
       let "enq" "k" := "Queue".`"push" ("k", "q") in
       let "deq" () :=
         if by ("Queue".`"is_empty" "q") then ()
         else by ("Queue".`"pop" "q") ()
       in
       let fix "go" "f" :=
         handle
           (try ("f" ()) with
            | _ => ()
            end)
         with
         | return () => "deq" ()
         | `"Yield", "k" => "enq" "k"; "deq" ()
         | `"Fork" "f", "k" => "enq" "k"; "go" "f"
         end
       in
       "go" "f" }>.

Example print :=
  <{ fun "x" => perform (`"Print" "x") }>.

Definition eval_run (fuel : nat) (main : expr) :=
  eval_comp fuel
  <{ let "List" := List in
     let "log" := ref [] in
     handle (run main) with
     | return () => "List".`"reverse" !"log"
     | `"Print" "x", "k" => "log" <- "x" :: !"log"; "k" ()
     end }>.

Definition test_run (fuel : nat) (main : expr) (t : comp) :=
  eval_run fuel main = eval_comp 1 t.

Example main1 :=
  <{ fun () => print 1; yield (); print 2 }>.

Compute (eq_refl : test_run 100 main1 <{ [1; 2] }>).

Example main2 :=
  <{ fun () =>
       fork (fun () => print 1; yield (); print 3);
       print 2; yield (); print 4 }>.

Compute (eq_refl : test_run 100 main2 <{ [1; 2; 3; 4] }>).

Example main3 :=
  <{ fun () =>
       fork (fun () => print 1; yield (); print 2);
       fork (fun () => print 3; yield (); print 4);
       print 0 }>.

Compute (eq_refl : test_run 100 main3 <{ [1; 3; 2; 0; 4] }>).

Example main4 :=
  <{ fun () =>
       fork (fun () => print 1; raise (); print 2);
       print 3 }>.

Compute (eq_refl : test_run 100 main4 <{ [1; 3] }>).
