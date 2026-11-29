From Stdlib Require Import String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.
From examples.stdlib Require Import list.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope term_scope.

Example send_recv_protocol :=
  <{ fun "k" =>
       let fix "send" ("k", "v") :=
         shallow handle ("k" "v") with
         | `"Send" "n", "k" => "recv" `("n", "k", ())
         | `"Recv", _ => raise `"Protocol_violation"
         end
       with "recv" `("n", "k", "v") :=
         shallow handle ("k" "v") with
         | `"Recv", "k" => "send" ("k", "n")
         | `"Send" _, _ => raise `"Protocol_violation"
         end
       in
       "send" ("k", ()) }>.

Example print :=
  <{ fun "x" => perform (`"Print" "x") }>.

Example run_ex :=
  <{ fun "f" =>
       let "List" := List in
       let "log" := ref [] in
       handle ("f" ()) with
       | return () => "List".`"reverse" !"log"
       | `"Print" "x", "k" => "log" <- "x" :: !"log"; "k" ()
       end }>.

Example ex1 :=
  <{ fun () =>
       send_recv_protocol
         (fun () =>
            let "eff" := `"Send" 42 in
            print "eff";
            perform "eff";
            let "eff" := `"Recv" in
            print "eff";
            let "n" := perform "eff" in
            print "n";
            let "eff" := `"Send" 43 in
            print "eff";
            perform "eff";
            let "eff" := `"Recv" in
            print "eff";
            let "n" := perform "eff" in
            print "n") }>.

Compute (eq_refl : eval_comp 100 <{ run_ex ex1 }> = eval_comp 1 <{ [`"Send" 42; `"Recv"; 42; `"Send" 43; `"Recv"; 43] }>).

Example ex2 :=
  <{ fun () =>
       send_recv_protocol
         (fun () =>
            let "eff" := `"Send" 0 in
            print "eff";
            perform "eff";
            let "eff" := `"Send" 1 in
            print "eff";
            perform "eff") }>.

Compute (eq_refl : eval_comp 100 <{ run_ex ex2 }> = eval_comp 1 <{ raise `"Protocol_violation" }>).
