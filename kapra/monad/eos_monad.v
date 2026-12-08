From kapra.monad Require Import datatypes.

Record eos_monad (E S A : Type) : Type := EOSMonad { run_eos_monad : S -> eop_result E S A }.
Definition t : Type -> Type -> Type -> Type := eos_monad.

Arguments EOSMonad {E S A} _.
Arguments run_eos_monad {E S A} _ _.

Definition pure {E S A} (x : A) : eos_monad E S A :=
  EOSMonad (EOPPure x).

Definition map {E S A B} (f : A -> B) (m : eos_monad E S A) : eos_monad E S B :=
  EOSMonad
    (fun s =>
       match run_eos_monad m s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPThrow e s
       | EOPPure x s => EOPPure (f x) s
       end).

Definition map_const {E S A B} (x : B) (m : eos_monad E S A) : eos_monad E S B :=
  EOSMonad
    (fun s =>
       match run_eos_monad m s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPThrow e s
       | EOPPure _ s => EOPPure x s
       end).

Definition apply {E S A B} (m1 : eos_monad E S (A -> B)) (m2 : eos_monad E S A) : eos_monad E S B :=
  EOSMonad
    (fun s =>
       match run_eos_monad m1 s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPThrow e s
       | EOPPure f s =>
           match run_eos_monad m2 s with
           | EOPEmpty s => EOPEmpty s
           | EOPThrow e s => EOPThrow e s
           | EOPPure x s => EOPPure (f x) s
           end
       end).

Definition seq_left {E S A B} (m1 : eos_monad E S A) (m2 : eos_monad E S B) : eos_monad E S A :=
  EOSMonad
    (fun s =>
       match run_eos_monad m1 s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPThrow e s
       | EOPPure x s =>
           match run_eos_monad m2 s with
           | EOPEmpty s => EOPEmpty s
           | EOPThrow e s => EOPThrow e s
           | EOPPure _ s => EOPPure x s
           end
       end).

Definition seq_right {E S A B} (m1 : eos_monad E S A) (m2 : eos_monad E S B) : eos_monad E S B :=
  EOSMonad
    (fun s =>
       match run_eos_monad m1 s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPThrow e s
       | EOPPure _ s => run_eos_monad m2 s
       end).

Definition bind {E S A B} (m : eos_monad E S A) (f : A -> eos_monad E S B) : eos_monad E S B :=
  EOSMonad
    (fun s =>
       match run_eos_monad m s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPThrow e s
       | EOPPure x s => run_eos_monad (f x) s
       end).

Definition join {E S A} (m : eos_monad E S (eos_monad E S A)) : eos_monad E S A :=
  EOSMonad
    (fun s =>
       match run_eos_monad m s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPThrow e s
       | EOPPure m s => run_eos_monad m s
       end).

Definition empty {E S A} : eos_monad E S A :=
  EOSMonad EOPEmpty.

Definition throw {E S A} (e : E) : eos_monad E S A :=
  EOSMonad (EOPThrow e).

Definition except {E S A} (m : E + A) : eos_monad E S A :=
  EOSMonad
    (fun s =>
       match m with
       | inl e => EOPThrow e s
       | inr x => EOPPure x s
       end).

Definition catch {E S A} (m : eos_monad E S A) (f : E -> eos_monad E S A) : eos_monad E S A :=
  EOSMonad
    (fun s =>
       match run_eos_monad m s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => run_eos_monad (f e) s
       | EOPPure x s => EOPPure x s
       end).

Definition try {E S A} (m : eos_monad E S A) : eos_monad E S (E + A) :=
  EOSMonad
    (fun s =>
       match run_eos_monad m s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPPure (inl e) s
       | EOPPure x s => EOPPure (inr x) s
       end).

Definition get {E S} : eos_monad E S S :=
  EOSMonad (fun s => EOPPure s s).

Definition put {E S} (s : S) : eos_monad E S unit :=
  EOSMonad (fun _ => EOPPure tt s).

Definition state {E S A} (f : S -> A * S) : eos_monad E S A :=
  EOSMonad (fun s => let (x, s) := f s in EOPPure x s).

Definition gets {E S A} (f : S -> A) : eos_monad E S A :=
  EOSMonad (fun s => EOPPure (f s) s).

Definition modify {E S} (f : S -> S) : eos_monad E S unit :=
  EOSMonad (fun s => EOPPure tt (f s)).

Definition map_state {E S A B} (f : A * S -> B * S) (m : eos_monad E S A) : eos_monad E S B :=
  EOSMonad
    (fun s =>
       match run_eos_monad m s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPThrow e s
       | EOPPure x s => let (y, s) := f (x, s) in EOPPure y s
       end).

Definition with_state {E S A} (f : S -> S) (m : eos_monad E S A) : eos_monad E S A :=
  EOSMonad (fun s => run_eos_monad m (f s)).

Definition map_except {E E' S A B} (f : E + A -> E' + B) (m : eos_monad E S A) : eos_monad E' S B :=
  EOSMonad
    (fun s =>
       match run_eos_monad m s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s =>
           match f (inl e) with
           | inl e => EOPThrow e s
           | inr x => EOPPure x s
           end
       | EOPPure x s =>
           match f (inr x) with
           | inl e => EOPThrow e s
           | inr y => EOPPure y s
           end
       end).

Definition with_except {E E' S A} (f : E -> E') (m : eos_monad E S A) : eos_monad E' S A :=
  EOSMonad
    (fun s =>
       match run_eos_monad m s with
       | EOPEmpty s => EOPEmpty s
       | EOPThrow e s => EOPThrow (f e) s
       | EOPPure x s => EOPPure x s
       end).

Module EOSMonadNotations.
  Declare Scope eos_monad_scope.
  Delimit Scope eos_monad_scope with eos_monad.
  Bind Scope eos_monad_scope with eos_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : eos_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : eos_monad_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : eos_monad_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : eos_monad_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : eos_monad_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : eos_monad_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : eos_monad_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : eos_monad_scope.
End EOSMonadNotations.
