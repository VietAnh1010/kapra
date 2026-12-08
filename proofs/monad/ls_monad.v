From Stdlib Require Import FunctionalExtensionality.
From kapra.monad Require Import ls_monad.

Lemma fold_unfold_ls_step_combine_LSCons {S A} (x : A) (m1' : S -> ls_step S A) (s : S) (m2 : S -> ls_step S A) :
  ls_step_combine (LSCons x m1' s) m2 =
  LSCons x (fun s => ls_step_combine (m1' s) m2) s.
Proof. reflexivity. Qed.

Lemma fold_unfold_ls_step_map_LSCons {S A B} (f : A -> B) (x : A) (m' : S -> ls_step S A) (s : S) :
  ls_step_map f (LSCons x m' s) =
  LSCons (f x) (fun s => ls_step_map f (m' s)) s.
Proof. reflexivity. Qed.

Lemma fold_unfold_ls_step_apply_LSEmpty {S A B} (s : S) (m2 : S -> ls_step S A) :
  ls_step_apply (@LSEmpty S (A -> B) s) m2 = LSEmpty s.
Proof. reflexivity. Qed.

Lemma fold_unfold_ls_step_bind_LSEmpty {S A B} (s : S) (f : A -> S -> ls_step S B) :
  ls_step_bind (LSEmpty s) f = LSEmpty s.
Proof. reflexivity. Qed.

Lemma ls_step_apply_LSCons {S A B} (f : A -> B) (m1' : S -> ls_step S (A -> B)) (s : S) (m2 : S -> ls_step S A) :
  ls_step_apply (LSCons f m1' s) m2 =
  ls_step_combine (ls_step_map f (m2 s)) (fun s => ls_step_apply (m1' s) m2).
Proof.
  revert s. cbn. assert
    (lemma : forall n : ls_step S A,
        (fix go n :=
           match n with
           | LSEmpty s => ls_step_apply (m1' s) m2
           | LSCons x n' s => LSCons (f x) (fun s => go (n' s)) s
           end) n =
        ls_step_combine (ls_step_map f n) (fun s => ls_step_apply (m1' s) m2)).
  { intros n.
    induction n as [s | x n' IHn' s].
    - cbn. reflexivity.
    - cbn. f_equal.
      apply functional_extensionality. intros s'.
      rewrite -> IHn'. reflexivity. }
  intros s. exact (lemma (m2 s)).
Qed.

Lemma ls_step_seq_left_LSCons {S A B} (x : A) (m1' : S -> ls_step S A) (s : S) (m2 : S -> ls_step S B) :
  ls_step_seq_left (LSCons x m1' s) m2 =
  ls_step_combine (ls_step_map_const x (m2 s)) (fun s => ls_step_seq_left (m1' s) m2).
Proof.
  revert s. cbn. assert
    (lemma : forall n : ls_step S B,
        (fix go n :=
           match n with
           | LSEmpty s => ls_step_seq_left (m1' s) m2
           | LSCons _ n' s => LSCons x (fun s => go (n' s)) s
           end) n =
        ls_step_combine (ls_step_map_const x n) (fun s => ls_step_seq_left (m1' s) m2)).
  { intros n.
    induction n as [s | y n' IHn' s].
    - cbn. reflexivity.
    - cbn. f_equal.
      apply functional_extensionality. intros s'.
      rewrite -> IHn'. reflexivity. }
  intros s. exact (lemma (m2 s)).
Qed.

Lemma ls_step_seq_right_LSCons {S A B} (x : A) (m1' : S -> ls_step S A) (s : S) (m2 : S -> ls_step S B) :
  ls_step_seq_right (LSCons x m1' s) m2 =
  ls_step_combine (m2 s) (fun s => ls_step_seq_right (m1' s) m2).
Proof.
  revert s. cbn. assert
    (lemma : forall n : ls_step S B,
        (fix go n :=
           match n with
           | LSEmpty s => ls_step_seq_right (m1' s) m2
           | LSCons y n' s => LSCons y (fun s => go (n' s)) s
           end) n =
        ls_step_combine n (fun s => ls_step_seq_right (m1' s) m2)).
  { intros n.
    induction n as [s | y n' IHn' s].
    - cbn. reflexivity.
    - cbn. f_equal.
      apply functional_extensionality. intros s'.
      rewrite -> IHn'. reflexivity. }
  intros s. exact (lemma (m2 s)).
Qed.

Lemma ls_step_bind_LSCons {S A B} (x : A) (m' : S -> ls_step S A) (s : S) (f : A -> S -> ls_step S B) :
  ls_step_bind (LSCons x m' s) f =
  ls_step_combine (f x s) (fun s => ls_step_bind (m' s) f).
Proof.
  revert s. cbn. assert
    (lemma : forall n : ls_step S B,
        (fix go n :=
           match n with
           | LSEmpty s => ls_step_bind (m' s) f
           | LSCons y n' s => LSCons y (fun s => go (n' s)) s
           end) n =
        ls_step_combine n (fun s => ls_step_bind (m' s) f)).
  { intros n.
    induction n as [s | y n' IHn' s].
    - cbn. reflexivity.
    - cbn. f_equal.
      apply functional_extensionality. intros s'.
      rewrite -> IHn'. reflexivity. }
  intros s. exact (lemma (f x s)).
Qed.

Lemma split_empty {S A} :
  split (@empty S A) = pure None.
Proof. cbv. reflexivity. Qed.

Lemma split_cons {S A} (x : A) (m : ls_monad S A) :
  split (cons x m) = pure (Some (x, m)).
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma ls_step_map_id {S A} (m : ls_step S A) :
  ls_step_map (fun x => x) m = m.
Proof.
  induction m as [s | x m' IHm' s].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros s'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma map_id {S A} (m : ls_monad S A) :
  map (fun x => x) m = m.
Proof.
  unfold map. destruct m as [m]. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_map_id (m s)).
Qed.

Lemma ls_step_map_comp {S A B C} (f : B -> C) (g : A -> B) (m : ls_step S A) :
  ls_step_map (fun x => f (g x)) m =
  ls_step_map f (ls_step_map g m).
Proof.
  induction m as [s | x m' IHm' s].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros s'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma map_comp {S A B C} (f : B -> C) (g : A -> B) (m : ls_monad S A) :
  map (fun x => f (g x)) m = map f (map g m).
Proof.
  unfold map. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_map_comp f g (run_ls_monad m s)).
Qed.

Lemma combine_empty_l {S A} (m : ls_monad S A) :
  combine empty m = m.
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma ls_step_combine_empty_r {S A} (m : ls_step S A) :
  ls_step_combine m LSEmpty = m.
Proof.
  induction m as [s | x m' IHm' s].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros s'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma combine_empty_r {S A} (m : ls_monad S A) :
  combine m empty = m.
Proof.
  unfold combine. destruct m as [m]. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_combine_empty_r (m s)).
Qed.

Lemma ls_step_combine_assoc {S A} (m1 : ls_step S A) (m2 m3 : S -> ls_step S A) :
  ls_step_combine (ls_step_combine m1 m2) m3 =
  ls_step_combine m1 (fun s => ls_step_combine (m2 s) m3).
Proof.
  induction m1 as [s | x m1' IHm1' s].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros s'.
    rewrite -> IHm1'. reflexivity.
Qed.

Lemma combine_assoc {S A} (m1 m2 m3 : ls_monad S A) :
  combine (combine m1 m2) m3 = combine m1 (combine m2 m3).
Proof.
  unfold combine. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_combine_assoc (run_ls_monad m1 s) (run_ls_monad m2) (run_ls_monad m3)).
Qed.

Lemma ls_step_map_combine_distr {S A B} (f : A -> B) (m1 : ls_step S A) (m2 : S -> ls_step S A) :
  ls_step_map f (ls_step_combine m1 m2) =
  ls_step_combine (ls_step_map f m1) (fun s => ls_step_map f (m2 s)).
Proof.
  induction m1 as [s | x m1' IHm1' s].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros s'.
    rewrite -> IHm1'. reflexivity.
Qed.

Lemma map_combine_distr {S A B} (f : A -> B) (m1 m2 : ls_monad S A) :
  map f (combine m1 m2) = combine (map f m1) (map f m2).
Proof.
  unfold map, combine. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_map_combine_distr f (run_ls_monad m1 s) (run_ls_monad m2)).
Qed.

Lemma ls_step_apply_combine_distr {S A B} (m1 : ls_step S (A -> B)) (m2 : S -> ls_step S (A -> B)) (m3 : S -> ls_step S A) :
  ls_step_apply (ls_step_combine m1 m2) m3 =
  ls_step_combine (ls_step_apply m1 m3) (fun s => ls_step_apply (m2 s) m3).
Proof.
  induction m1 as [s | f m1' IHm1' s].
  - cbn. reflexivity.
  - rewrite -> fold_unfold_ls_step_combine_LSCons.
    rewrite -> ls_step_apply_LSCons.
    rewrite -> ls_step_apply_LSCons.
    rewrite -> ls_step_combine_assoc.
    f_equal. apply functional_extensionality. intros s'.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma apply_combine_distr {S A B} (m1 m2 : ls_monad S (A -> B)) (m3 : ls_monad S A) :
  apply (combine m1 m2) m3 = combine (apply m1 m3) (apply m2 m3).
Proof.
  unfold apply, combine. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_apply_combine_distr (run_ls_monad m1 s) (run_ls_monad m2) (run_ls_monad m3)).
Qed.

Lemma ls_step_bind_combine_distr {S A B} (m1 : ls_step S A) (m2 : S -> ls_step S A) (f : A -> S -> ls_step S B) :
  ls_step_bind (ls_step_combine m1 m2) f =
  ls_step_combine (ls_step_bind m1 f) (fun s => ls_step_bind (m2 s) f).
Proof.
  induction m1 as [s | x m1' IHm1' s].
  - cbn. reflexivity.
  - rewrite -> fold_unfold_ls_step_combine_LSCons.
    rewrite -> ls_step_bind_LSCons.
    rewrite -> ls_step_bind_LSCons.
    rewrite -> ls_step_combine_assoc.
    f_equal. apply functional_extensionality. intros s'.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma bind_combine_distr {S A B} (m1 m2 : ls_monad S A) (f : A -> ls_monad S B) :
  bind (combine m1 m2) f = combine (bind m1 f) (bind m2 f).
Proof.
  unfold bind, combine. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_bind_combine_distr (run_ls_monad m1 s) (run_ls_monad m2) (fun x => run_ls_monad (f x))).
Qed.

Lemma map_empty {S A B} (f : A -> B) :
  map f (@empty S A) = empty.
Proof. cbv. reflexivity. Qed.

Lemma apply_empty {S A B} (m : ls_monad S A) :
  apply (@empty S (A -> B)) m = empty.
Proof. cbv. reflexivity. Qed.

Lemma bind_empty {S A B} (f : A -> ls_monad S B) :
  bind empty f = empty.
Proof. cbv. reflexivity. Qed.

Lemma map_pure {S A B} (f : A -> B) (x : A) :
  map f (@pure S A x) = pure (f x).
Proof. cbv. reflexivity. Qed.

Lemma apply_pure_l {S A B} (f : A -> B) (m : ls_monad S A) :
  apply (pure f) m = map f m.
Proof.
  unfold apply, pure, map. cbn [run_ls_monad]. f_equal.
  apply functional_extensionality. intros s.
  rewrite -> ls_step_apply_LSCons.
  rewrite -> (functional_extensionality _ _ (fun s => fold_unfold_ls_step_apply_LSEmpty s _)).
  rewrite -> ls_step_combine_empty_r.
  reflexivity.
Qed.

Lemma ls_step_apply_pure_r {S A B} (m : ls_step S (A -> B)) (x : A) :
  ls_step_apply m (LSCons x LSEmpty) =
  ls_step_map (fun f => f x) m.
Proof.
  induction m as [s | f m' IHm' s].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros s'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma apply_pure_r {S A B} (m : ls_monad S (A -> B)) (x : A) :
  apply m (pure x) = map (fun f => f x) m.
Proof.
  unfold apply, map. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_apply_pure_r (run_ls_monad m s) x).
Qed.

Lemma ls_step_map_apply {S A B C} (f : B -> C) (m1 : ls_step S (A -> B)) (m2 : S -> ls_step S A) :
  ls_step_map f (ls_step_apply m1 m2) =
  ls_step_apply (ls_step_map (fun g x => f (g x)) m1) m2.
Proof.
  induction m1 as [s | g m1' IHm1' s].
  - cbn. reflexivity.
  - rewrite -> ls_step_apply_LSCons.
    rewrite -> fold_unfold_ls_step_map_LSCons.
    rewrite -> ls_step_apply_LSCons.
    rewrite -> ls_step_map_combine_distr.
    rewrite <- ls_step_map_comp.
    f_equal. apply functional_extensionality. intros s'.
    rewrite <- IHm1'.
    reflexivity.
Qed.

Lemma map_apply {S A B C} (f : B -> C) (m1 : ls_monad S (A -> B)) (m2 : ls_monad S A) :
  map f (apply m1 m2) = apply (map (fun g x => f (g x)) m1) m2.
Proof.
  unfold map, apply. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_map_apply f (run_ls_monad m1 s) (run_ls_monad m2)).
Qed.

Lemma ls_step_apply_assoc {S A B C} (m1 : ls_step S (B -> C)) (m2 : S -> ls_step S (A -> B)) (m3 : S -> ls_step S A) :
  ls_step_apply m1 (fun s => ls_step_apply (m2 s) m3) =
  ls_step_apply (ls_step_apply (ls_step_map (fun f g x => f (g x)) m1) m2) m3.
Proof.
  induction m1 as [s | f m1' IHm1' s].
  - cbn. reflexivity.
  - rewrite -> ls_step_apply_LSCons.
    rewrite -> fold_unfold_ls_step_map_LSCons.
    rewrite -> ls_step_apply_LSCons.
    rewrite -> ls_step_apply_combine_distr.
    rewrite <- ls_step_map_apply.
    f_equal. apply functional_extensionality. intros s'.
    rewrite <- IHm1'.
    reflexivity.
Qed.

Lemma apply_assoc {S A B C} (m1 : ls_monad S (B -> C)) (m2 : ls_monad S (A -> B)) (m3 : ls_monad S A) :
  apply m1 (apply m2 m3) = apply (apply (map (fun f g x => f (g x)) m1) m2) m3.
Proof.
  unfold apply, map. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_apply_assoc (run_ls_monad m1 s) (run_ls_monad m2) (run_ls_monad m3)).
Qed.

Lemma bind_pure_l {S A B} (x : A) (f : A -> ls_monad S B) :
  bind (pure x) f = f x.
Proof.
  unfold bind, pure. cbn [run_ls_monad].
  rewrite -> (functional_extensionality _ _ (fun s => ls_step_bind_LSCons _ _ s _)).
  rewrite -> (functional_extensionality _ _ (fun s => fold_unfold_ls_step_bind_LSEmpty s _)).
  rewrite -> (functional_extensionality _ _ (fun s => ls_step_combine_empty_r (run_ls_monad (f x) s))).
  destruct (f x) as [m]. cbn. reflexivity.
Qed.

Lemma ls_step_bind_pure_r {S A} (m : ls_step S A) :
  ls_step_bind m (fun x => LSCons x LSEmpty) = m.
Proof.
  induction m as [s | x m' IHm' s].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros s'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma bind_pure_r {S A} (m : ls_monad S A) :
  bind m pure = m.
Proof.
  unfold bind. destruct m as [m]. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_bind_pure_r (m s)).
Qed.

Lemma ls_step_bind_map {S A B} (m1 : ls_step S (A -> B)) (m2 : S -> ls_step S A) :
  ls_step_bind m1 (fun f s => ls_step_map f (m2 s)) =
  ls_step_apply m1 m2.
Proof.
  induction m1 as [s | f m1' IHm1' s].
  - cbn. reflexivity.
  - rewrite -> ls_step_bind_LSCons.
    rewrite -> ls_step_apply_LSCons.
    f_equal. apply functional_extensionality. intros s'.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma bind_map {S A B} (m1 : ls_monad S (A -> B)) (m2 : ls_monad S A) :
  bind m1 (fun f => map f m2) = apply m1 m2.
Proof.
  unfold bind, map, apply. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_bind_map (run_ls_monad m1 s) (run_ls_monad m2)).
Qed.

Lemma ls_step_bind_assoc {S A B C} (m : ls_step S A) (f : A -> S -> ls_step S B) (g : B -> S -> ls_step S C) :
  ls_step_bind (ls_step_bind m f) g =
  ls_step_bind m (fun x s => ls_step_bind (f x s) g).
Proof.
  induction m as [s | x m' IHm' s].
  - cbn. reflexivity.
  - rewrite -> ls_step_bind_LSCons.
    rewrite -> ls_step_bind_LSCons.
    rewrite -> ls_step_bind_combine_distr.
    f_equal. apply functional_extensionality. intros s'.
    rewrite -> IHm'.
    reflexivity.
Qed.

Lemma bind_assoc {S A B C} (m : ls_monad S A) (f : A -> ls_monad S B) (g : B -> ls_monad S C) :
  bind (bind m f) g = bind m (fun x => bind (f x) g).
Proof.
  unfold bind. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_bind_assoc (run_ls_monad m s) (fun x => run_ls_monad (f x)) (fun x => run_ls_monad (g x))).
Qed.

Lemma get_put {S} :
  bind (@get S) put = pure tt.
Proof. cbv. reflexivity. Qed.

Lemma put_get {S} (s : S) :
  seq_right (put s) get = seq_right (put s) (pure s).
Proof. cbv. reflexivity. Qed.

Lemma put_put {S} (s1 s2 : S) :
  seq_right (put s1) (put s2) = put s2.
Proof. cbv. reflexivity. Qed.

Lemma ls_step_with_state_id {S A} (m : ls_step S A) :
  ls_step_with_state (fun s => s) m = m.
Proof.
  induction m as [s | x m' IHm' s].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros s'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma with_state_id {S A} (m : ls_monad S A) :
  with_state (fun s => s) m = m.
Proof.
  unfold with_state. destruct m as [m]. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_with_state_id (m s)).
Qed.

Lemma ls_step_with_state_comp {S A} (f g : S -> S) (m : ls_step S A) :
  ls_step_with_state (fun s => f (g s)) m =
  ls_step_with_state g (ls_step_with_state f m).
Proof.
  induction m as [s | x m' IHm' s].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros s'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma with_state_comp {S A} (f g : S -> S) (m : ls_monad S A) :
  with_state (fun s => f (g s)) m = with_state g (with_state f m).
Proof.
  unfold with_state. cbn. f_equal.
  apply functional_extensionality. intros s.
  exact (ls_step_with_state_comp f g (run_ls_monad m (f (g s)))).
Qed.

Lemma with_state'_id {S A} (m : ls_monad S A) :
  with_state' (fun s => s) m = m.
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma with_state'_comp {S A} (f g : S -> S) (m : ls_monad S A) :
  with_state' (fun s => f (g s)) m = with_state' g (with_state' f m).
Proof. cbv. reflexivity. Qed.
