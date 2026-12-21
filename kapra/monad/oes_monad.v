From kapra.monad Require Import datatypes.

Record oes_monad (E S A : Type) : Type := OESMonad { run_oes_monad : S -> oep_result E S A }.
Definition t : Type -> Type -> Type -> Type := oes_monad.

Arguments OESMonad {E S A} _.
Arguments run_oes_monad {E S A} _ _.

Definition pure {E S A} (x : A) : oes_monad E S A :=
  OESMonad (OEPPure x).

Definition map {E S A B} (f : A -> B) (m : oes_monad E S A) : oes_monad E S B :=
  OESMonad
    (fun s =>
       match run_oes_monad m s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPThrow e s
       | OEPPure x s => OEPPure (f x) s
       end).

Definition map_const {E S A B} (x : B) (m : oes_monad E S A) : oes_monad E S B :=
  OESMonad
    (fun s =>
       match run_oes_monad m s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPThrow e s
       | OEPPure _ s => OEPPure x s
       end).

Definition apply {E S A B} (m1 : oes_monad E S (A -> B)) (m2 : oes_monad E S A) : oes_monad E S B :=
  OESMonad
    (fun s =>
       match run_oes_monad m1 s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPThrow e s
       | OEPPure f s =>
           match run_oes_monad m2 s with
           | OEPEmpty s => OEPEmpty s
           | OEPThrow e s => OEPThrow e s
           | OEPPure x s => OEPPure (f x) s
           end
       end).

Definition seq_left {E S A B} (m1 : oes_monad E S A) (m2 : oes_monad E S B) : oes_monad E S A :=
  OESMonad
    (fun s =>
       match run_oes_monad m1 s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPThrow e s
       | OEPPure x s =>
           match run_oes_monad m2 s with
           | OEPEmpty s => OEPEmpty s
           | OEPThrow e s => OEPThrow e s
           | OEPPure _ s => OEPPure x s
           end
       end).

Definition seq_right {E S A B} (m1 : oes_monad E S A) (m2 : oes_monad E S B) : oes_monad E S B :=
  OESMonad
    (fun s =>
       match run_oes_monad m1 s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPThrow e s
       | OEPPure _ s => run_oes_monad m2 s
       end).

Definition bind {E S A B} (m : oes_monad E S A) (f : A -> oes_monad E S B) : oes_monad E S B :=
  OESMonad
    (fun s =>
       match run_oes_monad m s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPThrow e s
       | OEPPure x s => run_oes_monad (f x) s
       end).

Definition join {E S A} (m : oes_monad E S (oes_monad E S A)) : oes_monad E S A :=
  OESMonad
    (fun s =>
       match run_oes_monad m s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPThrow e s
       | OEPPure m s => run_oes_monad m s
       end).

Definition empty {E S A} : oes_monad E S A :=
  OESMonad OEPEmpty.

Definition throw {E S A} (e : E) : oes_monad E S A :=
  OESMonad (OEPThrow e).

Definition except {E S A} (m : E + A) : oes_monad E S A :=
  OESMonad
    (fun s =>
       match m with
       | inl e => OEPThrow e s
       | inr x => OEPPure x s
       end).

Definition catch {E E' S A} (m : oes_monad E S A) (f : E -> oes_monad E' S A) : oes_monad E' S A :=
  OESMonad
    (fun s =>
       match run_oes_monad m s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => run_oes_monad (f e) s
       | OEPPure x s => OEPPure x s
       end).

Definition try {E E' S A} (m : oes_monad E S A) : oes_monad E' S (E + A) :=
  OESMonad
    (fun s =>
       match run_oes_monad m s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPPure (inl e) s
       | OEPPure x s => OEPPure (inr x) s
       end).

Definition map_error {E E' S A} (f : E -> E') (m : oes_monad E S A) : oes_monad E' S A :=
  OESMonad
    (fun s =>
       match run_oes_monad m s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPThrow (f e) s
       | OEPPure x s => OEPPure x s
       end).

Definition finally {E S A B} (m1 : oes_monad E S A) (m2 : oes_monad E S B) : oes_monad E S A :=
  OESMonad
    (fun s =>
       match run_oes_monad m1 s with
       | OEPEmpty s =>
           match run_oes_monad m2 s with
           | OEPEmpty s => OEPEmpty s
           | OEPThrow e s => OEPThrow e s
           | OEPPure _ s => OEPEmpty s
           end
       | OEPThrow e1 s =>
           match run_oes_monad m2 s with
           | OEPEmpty s => OEPEmpty s
           | OEPThrow e2 s => OEPThrow e2 s
           | OEPPure _ s => OEPThrow e1 s
           end
       | OEPPure x s =>
           match run_oes_monad m2 s with
           | OEPEmpty s => OEPEmpty s
           | OEPThrow e s => OEPThrow e s
           | OEPPure _ s => OEPPure x s
           end
       end).

Definition get {E S} : oes_monad E S S :=
  OESMonad (fun s => OEPPure s s).

Definition put {E S} (s : S) : oes_monad E S unit :=
  OESMonad (fun _ => OEPPure tt s).

Definition state {E S A} (f : S -> A * S) : oes_monad E S A :=
  OESMonad (fun s => let (x, s) := f s in OEPPure x s).

Definition gets {E S A} (f : S -> A) : oes_monad E S A :=
  OESMonad (fun s => OEPPure (f s) s).

Definition modify {E S} (f : S -> S) : oes_monad E S unit :=
  OESMonad (fun s => OEPPure tt (f s)).

Definition map_state {E S A B} (f : A * S -> B * S) (m : oes_monad E S A) : oes_monad E S B :=
  OESMonad
    (fun s =>
       match run_oes_monad m s with
       | OEPEmpty s => OEPEmpty s
       | OEPThrow e s => OEPThrow e s
       | OEPPure x s => let (y, s) := f (x, s) in OEPPure y s
       end).

Definition with_state {E S A} (f : S -> S) (m : oes_monad E S A) : oes_monad E S A :=
  OESMonad (fun s => run_oes_monad m (f s)).

Module OESMonadNotations.
  Declare Scope oes_monad_scope.
  Delimit Scope oes_monad_scope with oes_monad.
  Bind Scope oes_monad_scope with oes_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : oes_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : oes_monad_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : oes_monad_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : oes_monad_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : oes_monad_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : oes_monad_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : oes_monad_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : oes_monad_scope.
End OESMonadNotations.
