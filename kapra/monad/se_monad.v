From kapra.monad Require Import datatypes.

Record se_monad (S E A : Type) : Type := SEMonad { run_se_monad : S -> pe_result S E A }.
Definition t : Type -> Type -> Type -> Type := se_monad.

Arguments SEMonad {S E A} _.
Arguments run_se_monad {S E A} _ _.

Definition pure {S E A} (x : A) : se_monad S E A :=
  SEMonad (PEPure x).

Definition map {S E A B} (f : A -> B) (m : se_monad S E A) : se_monad S E B :=
  SEMonad
    (fun s =>
       match run_se_monad m s with
       | PEThrow e => PEThrow e
       | PEPure x s => PEPure (f x) s
       end).

Definition map_const {S E A B} (x : B) (m : se_monad S E A) : se_monad S E B :=
  SEMonad
    (fun s =>
       match run_se_monad m s with
       | PEThrow e => PEThrow e
       | PEPure _ s => PEPure x s
       end).

Definition apply {S E A B} (m1 : se_monad S E (A -> B)) (m2 : se_monad S E A) : se_monad S E B :=
  SEMonad
    (fun s =>
       match run_se_monad m1 s with
       | PEThrow e => PEThrow e
       | PEPure f s =>
           match run_se_monad m2 s with
           | PEThrow e => PEThrow e
           | PEPure x s => PEPure (f x) s
           end
       end).

Definition seq_left {S E A B} (m1 : se_monad S E A) (m2 : se_monad S E B) : se_monad S E A :=
  SEMonad
    (fun s =>
       match run_se_monad m1 s with
       | PEThrow e => PEThrow e
       | PEPure x s =>
           match run_se_monad m2 s with
           | PEThrow e => PEThrow e
           | PEPure _ s => PEPure x s
           end
       end).

Definition seq_right {S E A B} (m1 : se_monad S E A) (m2 : se_monad S E B) : se_monad S E B :=
  SEMonad
    (fun s =>
       match run_se_monad m1 s with
       | PEThrow e => PEThrow e
       | PEPure _ s => run_se_monad m2 s
       end).

Definition bind {S E A B} (m : se_monad S E A) (f : A -> se_monad S E B) : se_monad S E B :=
  SEMonad
    (fun s =>
       match run_se_monad m s with
       | PEThrow e => PEThrow e
       | PEPure x s => run_se_monad (f x) s
       end).

Definition join {S E A} (m : se_monad S E (se_monad S E A)) : se_monad S E A :=
  SEMonad
    (fun s =>
       match run_se_monad m s with
       | PEThrow e => PEThrow e
       | PEPure m s => run_se_monad m s
       end).

Definition get {S E} : se_monad S E S :=
  SEMonad (fun s => PEPure s s).

Definition put {S E} (s : S) : se_monad S E unit :=
  SEMonad (fun _ => PEPure tt s).

Definition state {S E A} (f : S -> A * S) : se_monad S E A :=
  SEMonad (fun s => let (x, s) := f s in PEPure x s).

Definition gets {S E A} (f : S -> A) : se_monad S E A :=
  SEMonad (fun s => PEPure (f s) s).

Definition modify {S E} (f : S -> S) : se_monad S E unit :=
  SEMonad (fun s => PEPure tt (f s)).

Definition throw {S E A} (e : E) : se_monad S E A :=
  SEMonad (fun _ => PEThrow e).

Definition except {S E A} (m : E + A) : se_monad S E A :=
  SEMonad
    (fun s =>
       match m with
       | inl e => PEThrow e
       | inr x => PEPure x s
       end).

Definition catch {S E A} (m : se_monad S E A) (f : E -> se_monad S E A) : se_monad S E A :=
  SEMonad
    (fun s =>
       match run_se_monad m s with
       | PEThrow e => run_se_monad (f e) s
       | PEPure x s => PEPure x s
       end).

Definition try {S E A} (m : se_monad S E A) : se_monad S E (E + A) :=
  SEMonad
    (fun s =>
       match run_se_monad m s with
       | PEThrow e => PEPure (inl e) s
       | PEPure x s => PEPure (inr x) s
       end).

Definition finally {S E A B} (m1 : se_monad S E A) (m2 : se_monad S E B) : se_monad S E A :=
  SEMonad
    (fun s =>
       match run_se_monad m1 s with
       | PEThrow e1 =>
           match run_se_monad m2 s with
           | PEThrow e2 => PEThrow e2
           | PEPure _ _ => PEThrow e1
           end
       | PEPure x s =>
           match run_se_monad m2 s with
           | PEThrow e => PEThrow e
           | PEPure _ s => PEPure x s
           end
       end).

Definition combine {S E A} (m1 m2 : se_monad S E A) : se_monad S E A :=
  SEMonad
    (fun s =>
       match run_se_monad m1 s with
       | PEThrow _ => run_se_monad m2 s
       | PEPure x s => PEPure x s
       end).

Definition map_except {S E E' A B} (f : E + A -> E' + B) (m : se_monad S E A) : se_monad S E' B :=
  SEMonad
    (fun s =>
       match run_se_monad m s with
       | PEThrow e =>
           match f (inl e) with
           | inl e => PEThrow e
           | inr x => PEPure x s
           end
       | PEPure x s =>
           match f (inr x) with
           | inl e => PEThrow e
           | inr y => PEPure y s
           end
       end).

Definition with_except {S E E' A} (f : E -> E') (m : se_monad S E A) : se_monad S E' A :=
  SEMonad
    (fun s =>
       match run_se_monad m s with
       | PEThrow e => PEThrow (f e)
       | PEPure x s => PEPure x s
       end).

Definition map_state {S E A B} (f : A * S -> B * S) (m : se_monad S E A) : se_monad S E B :=
  SEMonad
    (fun s =>
       match run_se_monad m s with
       | PEThrow e => PEThrow e
       | PEPure x s => let (y, s) := f (x, s) in PEPure y s
       end).

Definition with_state {S E A} (f : S -> S) (m : se_monad S E A) : se_monad S E A :=
  SEMonad (fun s => run_se_monad m (f s)).

Module SEMonadNotations.
  Declare Scope se_monad_scope.
  Delimit Scope se_monad_scope with se_monad.
  Bind Scope se_monad_scope with se_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : se_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : se_monad_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : se_monad_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : se_monad_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : se_monad_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : se_monad_scope.
  Notation "m1 <|> m2" := (combine m1 m2) (at level 55, left associativity) : se_monad_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : se_monad_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : se_monad_scope.
End SEMonadNotations.
