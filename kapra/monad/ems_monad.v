From kapra.monad Require Import datatypes.

Record ems_monad (E S A : Type) : Type := EMSMonad { run_ems_monad : S -> emp_result E S A }.
Definition t : Type -> Type -> Type -> Type := ems_monad.

Arguments EMSMonad {E S A} _.
Arguments run_ems_monad {E S A} _ _.

Definition pure {E S A} (x : A) : ems_monad E S A :=
  EMSMonad (EMPPure x).

Definition map {E S A B} (f : A -> B) (m : ems_monad E S A) : ems_monad E S B :=
  EMSMonad
    (fun s =>
       match run_ems_monad m s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPThrow e s
       | EMPPure x s => EMPPure (f x) s
       end).

Definition map_const {E S A B} (x : B) (m : ems_monad E S A) : ems_monad E S B :=
  EMSMonad
    (fun s =>
       match run_ems_monad m s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPThrow e s
       | EMPPure _ s => EMPPure x s
       end).

Definition apply {E S A B} (m1 : ems_monad E S (A -> B)) (m2 : ems_monad E S A) : ems_monad E S B :=
  EMSMonad
    (fun s =>
       match run_ems_monad m1 s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPThrow e s
       | EMPPure f s =>
           match run_ems_monad m2 s with
           | EMPEmpty s => EMPEmpty s
           | EMPThrow e s => EMPThrow e s
           | EMPPure x s => EMPPure (f x) s
           end
       end).

Definition seq_left {E S A B} (m1 : ems_monad E S A) (m2 : ems_monad E S B) : ems_monad E S A :=
  EMSMonad
    (fun s =>
       match run_ems_monad m1 s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPThrow e s
       | EMPPure x s =>
           match run_ems_monad m2 s with
           | EMPEmpty s => EMPEmpty s
           | EMPThrow e s => EMPThrow e s
           | EMPPure _ s => EMPPure x s
           end
       end).

Definition seq_right {E S A B} (m1 : ems_monad E S A) (m2 : ems_monad E S B) : ems_monad E S B :=
  EMSMonad
    (fun s =>
       match run_ems_monad m1 s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPThrow e s
       | EMPPure _ s => run_ems_monad m2 s
       end).

Definition bind {E S A B} (m : ems_monad E S A) (f : A -> ems_monad E S B) : ems_monad E S B :=
  EMSMonad
    (fun s =>
       match run_ems_monad m s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPThrow e s
       | EMPPure x s => run_ems_monad (f x) s
       end).

Definition join {E S A} (m : ems_monad E S (ems_monad E S A)) : ems_monad E S A :=
  EMSMonad
    (fun s =>
       match run_ems_monad m s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPThrow e s
       | EMPPure m s => run_ems_monad m s
       end).

Definition empty {E S A} : ems_monad E S A :=
  EMSMonad EMPEmpty.

Definition throw {E S A} (e : E) : ems_monad E S A :=
  EMSMonad (EMPThrow e).

Definition except {E S A} (m : E + A) : ems_monad E S A :=
  EMSMonad
    (fun s =>
       match m with
       | inl e => EMPThrow e s
       | inr x => EMPPure x s
       end).

Definition catch {E S A} (m : ems_monad E S A) (f : E -> ems_monad E S A) : ems_monad E S A :=
  EMSMonad
    (fun s =>
       match run_ems_monad m s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => run_ems_monad (f e) s
       | EMPPure x s => EMPPure x s
       end).

Definition try {E S A} (m : ems_monad E S A) : ems_monad E S (E + A) :=
  EMSMonad
    (fun s =>
       match run_ems_monad m s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPPure (inl e) s
       | EMPPure x s => EMPPure (inr x) s
       end).

Definition get {E S} : ems_monad E S S :=
  EMSMonad (fun s => EMPPure s s).

Definition put {E S} (s : S) : ems_monad E S unit :=
  EMSMonad (fun _ => EMPPure tt s).

Definition state {E S A} (f : S -> A * S) : ems_monad E S A :=
  EMSMonad (fun s => let (x, s) := f s in EMPPure x s).

Definition gets {E S A} (f : S -> A) : ems_monad E S A :=
  EMSMonad (fun s => EMPPure (f s) s).

Definition modify {E S} (f : S -> S) : ems_monad E S unit :=
  EMSMonad (fun s => EMPPure tt (f s)).

Definition map_state {E S A B} (f : A * S -> B * S) (m : ems_monad E S A) : ems_monad E S B :=
  EMSMonad
    (fun s =>
       match run_ems_monad m s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPThrow e s
       | EMPPure x s => let (y, s) := f (x, s) in EMPPure y s
       end).

Definition with_state {E S A} (f : S -> S) (m : ems_monad E S A) : ems_monad E S A :=
  EMSMonad (fun s => run_ems_monad m (f s)).

Definition map_except {E E' S A B} (f : E + A -> E' + B) (m : ems_monad E S A) : ems_monad E' S B :=
  EMSMonad
    (fun s =>
       match run_ems_monad m s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s =>
           match f (inl e) with
           | inl e => EMPThrow e s
           | inr x => EMPPure x s
           end
       | EMPPure x s =>
           match f (inr x) with
           | inl e => EMPThrow e s
           | inr y => EMPPure y s
           end
       end).

Definition with_except {E E' S A} (f : E -> E') (m : ems_monad E S A) : ems_monad E' S A :=
  EMSMonad
    (fun s =>
       match run_ems_monad m s with
       | EMPEmpty s => EMPEmpty s
       | EMPThrow e s => EMPThrow (f e) s
       | EMPPure x s => EMPPure x s
       end).

Module EMSMonadNotations.
  Declare Scope ems_monad_scope.
  Delimit Scope ems_monad_scope with ems_monad.
  Bind Scope ems_monad_scope with ems_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : ems_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : ems_monad_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : ems_monad_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : ems_monad_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : ems_monad_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : ems_monad_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : ems_monad_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : ems_monad_scope.
End EMSMonadNotations.
