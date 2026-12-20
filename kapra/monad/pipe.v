Inductive pipe (I O A : Type) : Type :=
| PipePure : A -> pipe I O A
| PipeAwait : (I -> pipe I O A) -> pipe I O A
| PipeYield : O -> pipe I O A -> pipe I O A.

Definition t : Type -> Type -> Type -> Type := pipe.

Arguments PipePure {I O A} _.
Arguments PipeAwait {I O A} _.
Arguments PipeYield {I O A} _ _.

Definition pure {I O A} : A -> pipe I O A := PipePure.

Definition await {I O} : pipe I O I :=
  PipeAwait PipePure.

Definition yield {I O} (o : O) : pipe I O unit :=
  PipeYield o (PipePure tt).

Fixpoint map {I O A B} (f : A -> B) (m : pipe I O A) : pipe I O B :=
  match m with
  | PipePure x => PipePure (f x)
  | PipeAwait k => PipeAwait (fun i => map f (k i))
  | PipeYield o m' => PipeYield o (map f m')
  end.

Fixpoint map_const {I O A B} (x : B) (m : pipe I O A) : pipe I O B :=
  match m with
  | PipePure _ => PipePure x
  | PipeAwait k => PipeAwait (fun i => map_const x (k i))
  | PipeYield o m' => PipeYield o (map_const x m')
  end.

Fixpoint apply {I O A B} (m1 : pipe I O (A -> B)) (m2 : pipe I O A) : pipe I O B :=
  match m1 with
  | PipePure f => map f m2
  | PipeAwait k => PipeAwait (fun i => apply (k i) m2)
  | PipeYield o m1' => PipeYield o (apply m1' m2)
  end.

Fixpoint seq_left {I O A B} (m1 : pipe I O A) (m2 : pipe I O B) : pipe I O A :=
  match m1 with
  | PipePure x => map_const x m2
  | PipeAwait k => PipeAwait (fun i => seq_left (k i) m2)
  | PipeYield o m1' => PipeYield o (seq_left m1' m2)
  end.

Fixpoint seq_right {I O A B} (m1 : pipe I O A) (m2 : pipe I O B) : pipe I O B :=
  match m1 with
  | PipePure _ => m2
  | PipeAwait k => PipeAwait (fun i => seq_right (k i) m2)
  | PipeYield o m1' => PipeYield o (seq_right m1' m2)
  end.

Fixpoint bind {I O A B} (m : pipe I O A) (f : A -> pipe I O B) : pipe I O B :=
  match m with
  | PipePure x => f x
  | PipeAwait k => PipeAwait (fun i => bind (k i) f)
  | PipeYield o m' => PipeYield o (bind m' f)
  end.

Fixpoint join {I O A} (m : pipe I O (pipe I O A)) : pipe I O A :=
  match m with
  | PipePure m => m
  | PipeAwait k => PipeAwait (fun i => join (k i))
  | PipeYield o m' => PipeYield o (join m')
  end.

Fixpoint replace_await {I' I O A} (m1 : pipe I' O I) (m2 : pipe I O A) : pipe I' O A :=
  match m2 with
  | PipePure x => PipePure x
  | PipeAwait k =>
      let fix go n :=
        match n with
        | PipePure i => replace_await m1 (k i)
        | PipeAwait k' => PipeAwait (fun i' => go (k' i'))
        | PipeYield o n' => PipeYield o (go n')
        end
      in go m1
  | PipeYield o m2' => PipeYield o (replace_await m1 m2')
  end.

Fixpoint replace_yield {I O O' A B} (m : pipe I O A) (f : O -> pipe I O' B) : pipe I O' A :=
  match m with
  | PipePure x => PipePure x
  | PipeAwait k => PipeAwait (fun i => replace_yield (k i) f)
  | PipeYield o m' =>
      let fix go n :=
        match n with
        | PipePure _ => replace_yield m' f
        | PipeAwait k => PipeAwait (fun i => go (k i))
        | PipeYield o' n' => PipeYield o' (go n')
        end
      in go (f o)
  end.

Fixpoint map_input {I' I O A} (f : I' -> I) (m : pipe I O A) : pipe I' O A :=
  match m with
  | PipePure x => PipePure x
  | PipeAwait k => PipeAwait (fun i => map_input f (k (f i)))
  | PipeYield o m' => PipeYield o (map_input f m')
  end.

Fixpoint map_output {I O O' A} (f : O -> O') (m : pipe I O A) : pipe I O' A :=
  match m with
  | PipePure x => PipePure x
  | PipeAwait k => PipeAwait (fun i => map_output f (k i))
  | PipeYield o m' => PipeYield (f o) (map_output f m')
  end.

Fixpoint connect {I' I O A} (m1 : pipe I' I A) (m2 : pipe I O A) : pipe I' O A :=
  match m2 with
  | PipePure x => PipePure x
  | PipeAwait k =>
      let fix go n :=
        match n with
        | PipePure x => PipePure x
        | PipeAwait k' => PipeAwait (fun i' => go (k' i'))
        | PipeYield i n' => connect n' (k i)
        end
      in go m1
  | PipeYield o m2' => PipeYield o (connect m1 m2')
  end.

Module PipeNotations.
  Declare Scope pipe_scope.
  Delimit Scope pipe_scope with pipe.
  Bind Scope pipe_scope with pipe.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : pipe_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : pipe_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : pipe_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : pipe_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : pipe_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : pipe_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : pipe_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : pipe_scope.
End PipeNotations.
