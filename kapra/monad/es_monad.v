From kapra.monad Require Import datatypes.

Record es_monad (E S A : Type) : Type := ESMonad { run_es_monad : S -> ep_result E S A }.
Definition t : Type -> Type -> Type -> Type := es_monad.

Arguments ESMonad {E S A} _.
Arguments run_es_monad {E S A} _ _.

Definition pure {E S A} (x : A) : es_monad E S A :=
  ESMonad (EPPure x).

Definition map {E S A B} (f : A -> B) (m : es_monad E S A) : es_monad E S B :=
  ESMonad
    (fun s =>
       match run_es_monad m s with
       | EPThrow e s => EPThrow e s
       | EPPure x s => EPPure (f x) s
       end).

Definition map_const {E S A B} (x : B) (m : es_monad E S A) : es_monad E S B :=
  ESMonad
    (fun s =>
       match run_es_monad m s with
       | EPThrow e s => EPThrow e s
       | EPPure _ s => EPPure x s
       end).

Definition apply {E S A B} (m1 : es_monad E S (A -> B)) (m2 : es_monad E S A) : es_monad E S B :=
  ESMonad
    (fun s =>
       match run_es_monad m1 s with
       | EPThrow e s => EPThrow e s
       | EPPure f s =>
           match run_es_monad m2 s with
           | EPThrow e s => EPThrow e s
           | EPPure x s => EPPure (f x) s
           end
       end).

Definition seq_left {E S A B} (m1 : es_monad E S A) (m2 : es_monad E S B) : es_monad E S A :=
  ESMonad
    (fun s =>
       match run_es_monad m1 s with
       | EPThrow e s => EPThrow e s
       | EPPure x s =>
           match run_es_monad m2 s with
           | EPThrow e s => EPThrow e s
           | EPPure _ s => EPPure x s
           end
       end).

Definition seq_right {E S A B} (m1 : es_monad E S A) (m2 : es_monad E S B) : es_monad E S B :=
  ESMonad
    (fun s =>
       match run_es_monad m1 s with
       | EPThrow e s => EPThrow e s
       | EPPure _ s => run_es_monad m2 s
       end).

Definition bind {E S A B} (m : es_monad E S A) (f : A -> es_monad E S B) : es_monad E S B :=
  ESMonad
    (fun s =>
       match run_es_monad m s with
       | EPThrow e s => EPThrow e s
       | EPPure x s => run_es_monad (f x) s
       end).

Definition join {E S A} (m : es_monad E S (es_monad E S A)) : es_monad E S A :=
  ESMonad
    (fun s =>
       match run_es_monad m s with
       | EPThrow e s => EPThrow e s
       | EPPure m s => run_es_monad m s
       end).

Definition throw {E S A} (e : E) : es_monad E S A :=
  ESMonad (EPThrow e).

Definition except {E S A} (m : E + A) : es_monad E S A :=
  ESMonad
    (fun s =>
       match m with
       | inl e => EPThrow e s
       | inr x => EPPure x s
       end).

Definition catch {E S A} (m : es_monad E S A) (f : E -> es_monad E S A) : es_monad E S A :=
  ESMonad
    (fun s =>
       match run_es_monad m s with
       | EPThrow e s => run_es_monad (f e) s
       | EPPure x s => EPPure x s
       end).

Definition try {E S A} (m : es_monad E S A) : es_monad E S (E + A) :=
  ESMonad
    (fun s =>
       match run_es_monad m s with
       | EPThrow e s => EPPure (inl e) s
       | EPPure x s => EPPure (inr x) s
       end).

Definition finally {E S A B} (m1 : es_monad E S A) (m2 : es_monad E S B) : es_monad E S A :=
  ESMonad
    (fun s =>
       match run_es_monad m1 s with
       | EPThrow e1 s =>
           match run_es_monad m2 s with
           | EPThrow e2 s => EPThrow e2 s
           | EPPure _ s => EPThrow e1 s
           end
       | EPPure x s =>
           match run_es_monad m2 s with
           | EPThrow e s => EPThrow e s
           | EPPure _ s => EPPure x s
           end
       end).

Definition combine {E S A} (m1 m2 : es_monad E S A) : es_monad E S A :=
  ESMonad
    (fun s =>
       match run_es_monad m1 s with
       | EPThrow _ s => run_es_monad m2 s
       | EPPure x s => EPPure x s
       end).

Definition get {E S} : es_monad E S S :=
  ESMonad (fun s => EPPure s s).

Definition put {E S} (s : S) : es_monad E S unit :=
  ESMonad (fun _ => EPPure tt s).

Definition state {E S A} (f : S -> A * S) : es_monad E S A :=
  ESMonad (fun s => let (x, s) := f s in EPPure x s).

Definition gets {E S A} (f : S -> A) : es_monad E S A :=
  ESMonad (fun s => EPPure (f s) s).

Definition modify {E S} (f : S -> S) : es_monad E S unit :=
  ESMonad (fun s => EPPure tt (f s)).

Definition map_state {E S A B} (f : A * S -> B * S) (m : es_monad E S A) : es_monad E S B :=
  ESMonad
    (fun s =>
       match run_es_monad m s with
       | EPThrow e s => EPThrow e s
       | EPPure x s => let (y, s) := f (x, s) in EPPure y s
       end).

Definition with_state {E S A} (f : S -> S) (m : es_monad E S A) : es_monad E S A :=
  ESMonad (fun s => run_es_monad m (f s)).

Definition map_except {E E' S A B} (f : E + A -> E' + B) (m : es_monad E S A) : es_monad E' S B :=
  ESMonad
    (fun s =>
       match run_es_monad m s with
       | EPThrow e s =>
           match f (inl e) with
           | inl e => EPThrow e s
           | inr x => EPPure x s
           end
       | EPPure x s =>
           match f (inr x) with
           | inl e => EPThrow e s
           | inr y => EPPure y s
           end
       end).

Definition with_except {E E' S A} (f : E -> E') (m : es_monad E S A) : es_monad E' S A :=
  ESMonad
    (fun s =>
       match run_es_monad m s with
       | EPThrow e s => EPThrow (f e) s
       | EPPure x s => EPPure x s
       end).

Module ESMonadNotations.
  Declare Scope es_monad_scope.
  Delimit Scope es_monad_scope with es_monad.
  Bind Scope es_monad_scope with es_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : es_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : es_monad_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : es_monad_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : es_monad_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : es_monad_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : es_monad_scope.
  Notation "m1 <|> m2" := (combine m1 m2) (at level 55, left associativity) : es_monad_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : es_monad_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : es_monad_scope.
End ESMonadNotations.
