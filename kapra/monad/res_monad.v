From kapra.monad Require Import datatypes.

Record res_monad (R E S A : Type) : Type := RESMonad { run_res_monad : R -> S -> ep_result E S A }.
Definition t : Type -> Type -> Type -> Type -> Type := res_monad.

Arguments RESMonad {R E S A} _.
Arguments run_res_monad {R E S A} _ _ _.

Definition pure {R E S A} (x : A) : res_monad R E S A :=
  RESMonad (fun _ => EPPure x).

Definition map {R E S A B} (f : A -> B) (m : res_monad R E S A) : res_monad R E S B :=
  RESMonad
    (fun r s =>
       match run_res_monad m r s with
       | EPThrow e s => EPThrow e s
       | EPPure x s => EPPure (f x) s
       end).

Definition map_const {R E S A B} (x : B) (m : res_monad R E S A) : res_monad R E S B :=
  RESMonad
    (fun r s =>
       match run_res_monad m r s with
       | EPThrow e s => EPThrow e s
       | EPPure _ s => EPPure x s
       end).

Definition apply {R E S A B} (m1 : res_monad R E S (A -> B)) (m2 : res_monad R E S A) : res_monad R E S B :=
  RESMonad
    (fun r s =>
       match run_res_monad m1 r s with
       | EPThrow e s => EPThrow e s
       | EPPure f s =>
           match run_res_monad m2 r s with
           | EPThrow e s => EPThrow e s
           | EPPure x s => EPPure (f x) s
           end
       end).

Definition seq_left {R E S A B} (m1 : res_monad R E S A) (m2 : res_monad R E S B) : res_monad R E S A :=
  RESMonad
    (fun r s =>
       match run_res_monad m1 r s with
       | EPThrow e s => EPThrow e s
       | EPPure x s =>
           match run_res_monad m2 r s with
           | EPThrow e s => EPThrow e s
           | EPPure _ s => EPPure x s
           end
       end).

Definition seq_right {R E S A B} (m1 : res_monad R E S A) (m2 : res_monad R E S B) : res_monad R E S B :=
  RESMonad
    (fun r s =>
       match run_res_monad m1 r s with
       | EPThrow e s => EPThrow e s
       | EPPure _ s => run_res_monad m2 r s
       end).

Definition bind {R E S A B} (m : res_monad R E S A) (f : A -> res_monad R E S B) : res_monad R E S B :=
  RESMonad
    (fun r s =>
       match run_res_monad m r s with
       | EPThrow e s => EPThrow e s
       | EPPure x s => run_res_monad (f x) r s
       end).

Definition join {R E S A} (m : res_monad R E S (res_monad R E S A)) : res_monad R E S A :=
  RESMonad
    (fun r s =>
       match run_res_monad m r s with
       | EPThrow e s => EPThrow e s
       | EPPure m s => run_res_monad m r s
       end).

Definition ask {R E S} : res_monad R E S R :=
  RESMonad EPPure.

Definition reader {R E S A} (f : R -> A) : res_monad R E S A :=
  RESMonad (fun r => EPPure (f r)).

Definition local {R E S A} (f : R -> R) (m : res_monad R E S A) : res_monad R E S A :=
  RESMonad (fun r => run_res_monad m (f r)).

Definition get {R E S} : res_monad R E S S :=
  RESMonad (fun _ s => EPPure s s).

Definition put {R E S} (s : S) : res_monad R E S unit :=
  RESMonad (fun _ _ => EPPure tt s).

Definition state {R E S A} (f : S -> A * S) : res_monad R E S A :=
  RESMonad (fun _ s => let (x, s) := f s in EPPure x s).

Definition gets {R E S A} (f : S -> A) : res_monad R E S A :=
  RESMonad (fun _ s => EPPure (f s) s).

Definition modify {R E S} (f : S -> S) : res_monad R E S unit :=
  RESMonad (fun _ s => EPPure tt (f s)).

Definition throw {R E S A} (e : E) : res_monad R E S A :=
  RESMonad (fun _ => EPThrow e).

Definition except {R E S A} (m : E + A) : res_monad R E S A :=
  RESMonad
    (fun _ s =>
       match m with
       | inl e => EPThrow e s
       | inr x => EPPure x s
       end).

Definition catch {R E S A} (m : res_monad R E S A) (f : E -> res_monad R E S A) : res_monad R E S A :=
  RESMonad
    (fun r s =>
       match run_res_monad m r s with
       | EPThrow e s => run_res_monad (f e) r s
       | EPPure x s => EPPure x s
       end).

Definition try {R E S A} (m : res_monad R E S A) : res_monad R E S (E + A) :=
  RESMonad
    (fun r s =>
       match run_res_monad m r s with
       | EPThrow e s => EPPure (inl e) s
       | EPPure x s => EPPure (inr x) s
       end).

Definition finally {R E S A B} (m1 : res_monad R E S A) (m2 : res_monad R E S B) : res_monad R E S A :=
  RESMonad
    (fun r s =>
       match run_res_monad m1 r s with
       | EPThrow e1 s =>
           match run_res_monad m2 r s with
           | EPThrow e2 s => EPThrow e2 s
           | EPPure _ s => EPThrow e1 s
           end
       | EPPure x s =>
           match run_res_monad m2 r s with
           | EPThrow e s => EPThrow e s
           | EPPure _ s => EPPure x s
           end
       end).

Definition combine {R E S A} (m1 m2 : res_monad R E S A) : res_monad R E S A :=
  RESMonad
    (fun r s =>
       match run_res_monad m1 r s with
       | EPThrow _ s => run_res_monad m2 r s
       | EPPure x s => EPPure x s
       end).

Definition with_reader {R' R E S A} (f : R' -> R) (m : res_monad R E S A) : res_monad R' E S A :=
  RESMonad (fun r => run_res_monad m (f r)).

Definition map_state {R E S A B} (f : A * S -> B * S) (m : res_monad R E S A) : res_monad R E S B :=
  RESMonad
    (fun r s =>
       match run_res_monad m r s with
       | EPThrow e s => EPThrow e s
       | EPPure x s => let (y, s) := f (x, s) in EPPure y s
       end).

Definition with_state {R E S A} (f : S -> S) (m : res_monad R E S A) : res_monad R E S A :=
  RESMonad (fun r s => run_res_monad m r (f s)).

Definition map_except {R E E' S A B} (f : E + A -> E' + B) (m : res_monad R E S A) : res_monad R E' S B :=
  RESMonad
    (fun r s =>
       match run_res_monad m r s with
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

Definition with_except {R E E' S A} (f : E -> E') (m : res_monad R E S A) : res_monad R E' S A :=
  RESMonad
    (fun r s =>
       match run_res_monad m r s with
       | EPThrow e s => EPThrow (f e) s
       | EPPure x s => EPPure x s
       end).

Definition map_res_monad {R E E' S A B} (f : ep_result E S A -> ep_result E' S B) (m : res_monad R E S A) : res_monad R E' S B :=
  RESMonad (fun r s => f (run_res_monad m r s)).

Definition with_res_monad {R' R E S A} (f : R' -> S -> R * S) (m : res_monad R E S A) : res_monad R' E S A :=
  RESMonad (fun r s => let (r, s) := f r s in run_res_monad m r s).

Module RESMonadNotations.
  Declare Scope res_monad_scope.
  Delimit Scope res_monad_scope with res_monad.
  Bind Scope res_monad_scope with res_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : res_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : res_monad_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : res_monad_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : res_monad_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : res_monad_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : res_monad_scope.
  Notation "m1 <|> m2" := (combine m1 m2) (at level 55, left associativity) : res_monad_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : res_monad_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : res_monad_scope.
End RESMonadNotations.
