From Stdlib Require Import FunctionalExtensionality.
From kapra.monad Require Import lr_monad.

Lemma fold_unfold_lr_step_combine_LRCons {R A} (x : A) (m1' m2 : R -> lr_step R A) (r : R) :
  lr_step_combine (LRCons x m1') m2 r =
  LRCons x (fun r => lr_step_combine (m1' r) m2 r).
Proof. reflexivity. Qed.

Lemma fold_unfold_lr_step_map_LRCons {R A B} (f : A -> B) (x : A) (m' : R -> lr_step R A) :
  lr_step_map f (LRCons x m') =
  LRCons (f x) (fun r => lr_step_map f (m' r)).
Proof. reflexivity. Qed.

Lemma fold_unfold_lr_step_apply_LREmpty {R A B} (m2 : R -> lr_step R A) (r : R) :
  lr_step_apply (@LREmpty R (A -> B)) m2 r = LREmpty.
Proof. reflexivity. Qed.

Lemma fold_unfold_lr_step_bind_LREmpty {R A B} (f : A -> R -> lr_step R B) (r : R) :
  lr_step_bind LREmpty f r = LREmpty.
Proof. reflexivity. Qed.

Lemma lr_step_apply_LRCons {R A B} (f : A -> B) (m1' : R -> lr_step R (A -> B)) (m2 : R -> lr_step R A) (r : R) :
  lr_step_apply (LRCons f m1') m2 r =
  lr_step_combine (lr_step_map f (m2 r)) (fun r => lr_step_apply (m1' r) m2 r) r.
Proof.
  revert r. cbn. assert
    (lemma : forall (n : lr_step R A) (r : R),
        (fix go n r :=
           match n with
           | LREmpty => lr_step_apply (m1' r) m2 r
           | LRCons x n' => LRCons (f x) (fun r => go (n' r) r)
           end) n r =
        lr_step_combine (lr_step_map f n) (fun r => lr_step_apply (m1' r) m2 r) r).
  { intros n.
    induction n as [| x n' IHn'].
    - intros r. cbn. reflexivity.
    - intros r. cbn. f_equal.
      apply functional_extensionality. intros r'.
      rewrite -> IHn'. reflexivity. }
  intros r. exact (lemma (m2 r) r).
Qed.

Lemma lr_step_seq_left_LRCons {R A B} (x : A) (m1' : R -> lr_step R A) (m2 : R -> lr_step R B) (r : R) :
  lr_step_seq_left (LRCons x m1') m2 r =
  lr_step_combine (lr_step_map_const x (m2 r)) (fun r => lr_step_seq_left (m1' r) m2 r) r.
Proof.
  revert r. cbn. assert
    (lemma : forall (n : lr_step R B) (r : R),
        (fix go n r :=
           match n with
           | LREmpty => lr_step_seq_left (m1' r) m2 r
           | LRCons _ n' => LRCons x (fun r => go (n' r) r)
           end) n r =
        lr_step_combine (lr_step_map_const x n) (fun r => lr_step_seq_left (m1' r) m2 r) r).
  { intros n.
    induction n as [| y n' IHn'].
    - intros r. cbn. reflexivity.
    - intros r. cbn. f_equal.
      apply functional_extensionality. intros r'.
      rewrite -> IHn'. reflexivity. }
  intros r. exact (lemma (m2 r) r).
Qed.

Lemma lr_step_seq_right_LRCons {R A B} (x : A) (m1' : R -> lr_step R A) (m2 : R -> lr_step R B) (r : R) :
  lr_step_seq_right (LRCons x m1') m2 r =
  lr_step_combine (m2 r) (fun r => lr_step_seq_right (m1' r) m2 r) r.
Proof.
  revert r. cbn. assert
    (lemma : forall (n : lr_step R B) (r : R),
        (fix go n r :=
           match n with
           | LREmpty => lr_step_seq_right (m1' r) m2 r
           | LRCons y n' => LRCons y (fun r => go (n' r) r)
           end) n r =
        lr_step_combine n (fun r => lr_step_seq_right (m1' r) m2 r) r).
  { intros n.
    induction n as [| y n' IHn'].
    - intros r. cbn. reflexivity.
    - intros r. cbn. f_equal.
      apply functional_extensionality. intros r'.
      rewrite -> IHn'. reflexivity. }
  intros r. exact (lemma (m2 r) r).
Qed.

Lemma lr_step_bind_LRCons {R A B} (x : A) (m' : R -> lr_step R A) (f : A -> R -> lr_step R B) (r : R) :
  lr_step_bind (LRCons x m') f r =
  lr_step_combine (f x r) (fun r => lr_step_bind (m' r) f r) r.
Proof.
  revert r. cbn. assert
    (lemma : forall (n : lr_step R B) (r : R),
        (fix go n r :=
           match n with
           | LREmpty => lr_step_bind (m' r) f r
           | LRCons y n' => LRCons y (fun r => go (n' r) r)
           end) n r =
        lr_step_combine n (fun r => lr_step_bind (m' r) f r) r).
  { intros n.
    induction n as [| y n' IHn'].
    - intros r. cbn. reflexivity.
    - intros r. cbn. f_equal.
      apply functional_extensionality. intros r'.
      rewrite -> IHn'. reflexivity. }
  intros r. exact (lemma (f x r) r).
Qed.

Lemma split_empty {R A} :
  split (@empty R A) = pure None.
Proof. cbv. reflexivity. Qed.

Lemma split_cons {R A} (x : A) (m : lr_monad R A) :
  split (cons x m) = pure (Some (x, m)).
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma lr_step_map_id {R A} (m : lr_step R A) :
  lr_step_map (fun x => x) m = m.
Proof.
  induction m as [| x m' IHm'].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros r.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma map_id {R A} (m : lr_monad R A) :
  map (fun x => x) m = m.
Proof.
  unfold map. destruct m as [m]. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_map_id (m r)).
Qed.

Lemma lr_step_map_comp {R A B C} (f : B -> C) (g : A -> B) (m : lr_step R A) :
  lr_step_map (fun x => f (g x)) m =
  lr_step_map f (lr_step_map g m).
Proof.
  induction m as [| x m' IHm'].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros r.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma map_comp {R A B C} (f : B -> C) (g : A -> B) (m : lr_monad R A) :
  map (fun x => f (g x)) m = map f (map g m).
Proof.
  unfold map. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_map_comp f g (run_lr_monad m r)).
Qed.

Lemma combine_empty_l {R A} (m : lr_monad R A) :
  combine empty m = m.
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma lr_step_combine_empty_r {R A} (m : lr_step R A) (r : R) :
  lr_step_combine m (fun _ => LREmpty) r = m.
Proof.
  revert r.
  induction m as [| x m' IHm'].
  - intros r. cbn. reflexivity.
  - intros r. cbn. f_equal.
    apply functional_extensionality. intros r'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma combine_empty_r {R A} (m : lr_monad R A) :
  combine m empty = m.
Proof.
  unfold combine. destruct m as [m]. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_combine_empty_r (m r) r).
Qed.

Lemma lr_step_combine_assoc {R A} (m1 : lr_step R A) (m2 m3 : R -> lr_step R A) (r : R) :
  lr_step_combine (lr_step_combine m1 m2 r) m3 r =
  lr_step_combine m1 (fun r => lr_step_combine (m2 r) m3 r) r.
Proof.
  revert r.
  induction m1 as [| x m1' IHm1'].
  - intros r. cbn. reflexivity.
  - intros r. cbn. f_equal.
    apply functional_extensionality. intros r'.
    rewrite -> IHm1'. reflexivity.
Qed.

Lemma combine_assoc {R A} (m1 m2 m3 : lr_monad R A) :
  combine (combine m1 m2) m3 = combine m1 (combine m2 m3).
Proof.
  unfold combine. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_combine_assoc (run_lr_monad m1 r) (run_lr_monad m2) (run_lr_monad m3) r).
Qed.

Lemma lr_step_map_combine_distr {R A B} (f : A -> B) (m1 : lr_step R A) (m2 : R -> lr_step R A) (r : R) :
  lr_step_map f (lr_step_combine m1 m2 r) =
  lr_step_combine (lr_step_map f m1) (fun r => lr_step_map f (m2 r)) r.
Proof.
  revert r.
  induction m1 as [| x m1' IHm1'].
  - intros r. cbn. reflexivity.
  - intros r. cbn. f_equal.
    apply functional_extensionality. intros r'.
    rewrite -> IHm1'. reflexivity.
Qed.

Lemma map_combine_distr {R A B} (f : A -> B) (m1 m2 : lr_monad R A) :
  map f (combine m1 m2) = combine (map f m1) (map f m2).
Proof.
  unfold map, combine. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_map_combine_distr f (run_lr_monad m1 r) (run_lr_monad m2) r).
Qed.

Lemma lr_step_apply_combine_distr {R A B} (m1 : lr_step R (A -> B)) (m2 : R -> lr_step R (A -> B)) (m3 : R -> lr_step R A) (r : R) :
  lr_step_apply (lr_step_combine m1 m2 r) m3 r =
  lr_step_combine (lr_step_apply m1 m3 r) (fun r => lr_step_apply (m2 r) m3 r) r.
Proof.
  revert r.
  induction m1 as [| f m1' IHm1'].
  - intros r. cbn. reflexivity.
  - intros r.
    rewrite -> fold_unfold_lr_step_combine_LRCons.
    rewrite -> lr_step_apply_LRCons.
    rewrite -> lr_step_apply_LRCons.
    rewrite -> lr_step_combine_assoc.
    f_equal. apply functional_extensionality. intros r'.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma apply_combine_distr {R A B} (m1 m2 : lr_monad R (A -> B)) (m3 : lr_monad R A) :
  apply (combine m1 m2) m3 = combine (apply m1 m3) (apply m2 m3).
Proof.
  unfold apply, combine. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_apply_combine_distr (run_lr_monad m1 r) (run_lr_monad m2) (run_lr_monad m3) r).
Qed.

Lemma lr_step_bind_combine_distr {R A B} (m1 : lr_step R A) (m2 : R -> lr_step R A) (f : A -> R -> lr_step R B) (r : R) :
  lr_step_bind (lr_step_combine m1 m2 r) f r =
  lr_step_combine (lr_step_bind m1 f r) (fun r => lr_step_bind (m2 r) f r) r.
Proof.
  revert r.
  induction m1 as [| x m1' IHm1'].
  - intros r. cbn. reflexivity.
  - intros r.
    rewrite -> fold_unfold_lr_step_combine_LRCons.
    rewrite -> lr_step_bind_LRCons.
    rewrite -> lr_step_bind_LRCons.
    rewrite -> lr_step_combine_assoc.
    f_equal. apply functional_extensionality. intros r'.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma bind_combine_distr {R A B} (m1 m2 : lr_monad R A) (f : A -> lr_monad R B) :
  bind (combine m1 m2) f = combine (bind m1 f) (bind m2 f).
Proof.
  unfold bind, combine. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_bind_combine_distr (run_lr_monad m1 r) (run_lr_monad m2) (fun x => run_lr_monad (f x)) r).
Qed.

Lemma map_empty {R A B} (f : A -> B) :
  map f (@empty R A) = empty.
Proof. cbv. reflexivity. Qed.

Lemma apply_empty {R A B} (m : lr_monad R A) :
  apply (@empty R (A -> B)) m = empty.
Proof. cbv. reflexivity. Qed.

Lemma bind_empty {R A B} (f : A -> lr_monad R B) :
  bind empty f = empty.
Proof. cbv. reflexivity. Qed.

Lemma map_pure {R A B} (f : A -> B) (x : A) :
  map f (@pure R A x) = pure (f x).
Proof. cbv. reflexivity. Qed.

Lemma apply_pure_l {R A B} (f : A -> B) (m : lr_monad R A) :
  apply (pure f) m = map f m.
Proof.
  unfold apply, pure, map. cbn [run_lr_monad]. f_equal.
  apply functional_extensionality. intros r.
  rewrite -> lr_step_apply_LRCons.
  rewrite -> (functional_extensionality _ _ (fold_unfold_lr_step_apply_LREmpty _)).
  rewrite -> lr_step_combine_empty_r.
  reflexivity.
Qed.

Lemma lr_step_apply_pure_r {R A B} (m : lr_step R (A -> B)) (x : A) (r : R) :
  lr_step_apply m (fun _ => LRCons x (fun _ => LREmpty)) r =
  lr_step_map (fun f => f x) m.
Proof.
  revert r.
  induction m as [| f m' IHm'].
  - intros r. cbn. reflexivity.
  - intros r. cbn. f_equal.
    apply functional_extensionality. intros r'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma apply_pure_r {R A B} (m : lr_monad R (A -> B)) (x : A) :
  apply m (pure x) = map (fun f => f x) m.
Proof.
  unfold apply, map. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_apply_pure_r (run_lr_monad m r) x r).
Qed.

Lemma lr_step_map_apply {R A B C} (f : B -> C) (m1 : lr_step R (A -> B)) (m2 : R -> lr_step R A) (r : R) :
  lr_step_map f (lr_step_apply m1 m2 r) =
  lr_step_apply (lr_step_map (fun g x => f (g x)) m1) m2 r.
Proof.
  revert r.
  induction m1 as [| g m1' IHm1'].
  - intros r. cbn. reflexivity.
  - intros r.
    rewrite -> lr_step_apply_LRCons.
    rewrite -> fold_unfold_lr_step_map_LRCons.
    rewrite -> lr_step_apply_LRCons.
    rewrite -> lr_step_map_combine_distr.
    rewrite <- lr_step_map_comp.
    f_equal. apply functional_extensionality. intros r'.
    rewrite <- IHm1'.
    reflexivity.
Qed.

Lemma map_apply {R A B C} (f : B -> C) (m1 : lr_monad R (A -> B)) (m2 : lr_monad R A) :
  map f (apply m1 m2) = apply (map (fun g x => f (g x)) m1) m2.
Proof.
  unfold map, apply. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_map_apply f (run_lr_monad m1 r) (run_lr_monad m2) r).
Qed.

Lemma lr_step_apply_assoc {R A B C} (m1 : lr_step R (B -> C)) (m2 : R -> lr_step R (A -> B)) (m3 : R -> lr_step R A) (r : R) :
  lr_step_apply m1 (fun r => lr_step_apply (m2 r) m3 r) r =
  lr_step_apply (lr_step_apply (lr_step_map (fun f g x => f (g x)) m1) m2 r) m3 r.
Proof.
  revert r.
  induction m1 as [| f m1' IHm1'].
  - intros r. cbn. reflexivity.
  - intros r.
    rewrite -> lr_step_apply_LRCons.
    rewrite -> fold_unfold_lr_step_map_LRCons.
    rewrite -> lr_step_apply_LRCons.
    rewrite -> lr_step_apply_combine_distr.
    rewrite <- lr_step_map_apply.
    f_equal. apply functional_extensionality. intros r'.
    rewrite <- IHm1'.
    reflexivity.
Qed.

Lemma apply_assoc {R A B C} (m1 : lr_monad R (B -> C)) (m2 : lr_monad R (A -> B)) (m3 : lr_monad R A) :
  apply m1 (apply m2 m3) = apply (apply (map (fun f g x => f (g x)) m1) m2) m3.
Proof.
  unfold apply, map. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_apply_assoc (run_lr_monad m1 r) (run_lr_monad m2) (run_lr_monad m3) r).
Qed.

Lemma bind_pure_l {R A B} (x : A) (f : A -> lr_monad R B) :
  bind (pure x) f = f x.
Proof.
  unfold bind, pure. cbn [run_lr_monad].
  rewrite -> (functional_extensionality _ _ (lr_step_bind_LRCons _ _ _)).
  rewrite -> (functional_extensionality _ _ (fold_unfold_lr_step_bind_LREmpty _)).
  rewrite -> (functional_extensionality _ _ (fun r => lr_step_combine_empty_r (run_lr_monad (f x) r) r)).
  destruct (f x) as [m]. cbn. reflexivity.
Qed.

Lemma lr_step_bind_pure_r {R A} (m : lr_step R A) (r : R) :
  lr_step_bind m (fun x _ => LRCons x (fun _ => LREmpty)) r = m.
Proof.
  revert r.
  induction m as [| x m' IHm'].
  - intros r. cbn. reflexivity.
  - intros r. cbn. f_equal.
    apply functional_extensionality. intros r'.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma bind_pure_r {R A} (m : lr_monad R A) :
  bind m pure = m.
Proof.
  unfold bind. destruct m as [m]. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_bind_pure_r (m r) r).
Qed.

Lemma lr_step_bind_map {R A B} (m1 : lr_step R (A -> B)) (m2 : R -> lr_step R A) (r : R) :
  lr_step_bind m1 (fun f r => lr_step_map f (m2 r)) r =
  lr_step_apply m1 m2 r.
Proof.
  revert r.
  induction m1 as [| f m1' IHm1'].
  - intros r. cbn. reflexivity.
  - intros r.
    rewrite -> lr_step_bind_LRCons.
    rewrite -> lr_step_apply_LRCons.
    f_equal. apply functional_extensionality. intros r'.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma bind_map {R A B} (m1 : lr_monad R (A -> B)) (m2 : lr_monad R A) :
  bind m1 (fun f => map f m2) = apply m1 m2.
Proof.
  unfold bind, map, apply. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_bind_map (run_lr_monad m1 r) (run_lr_monad m2) r).
Qed.

Lemma lr_step_bind_assoc {R A B C} (m : lr_step R A) (f : A -> R -> lr_step R B) (g : B -> R -> lr_step R C) (r : R) :
  lr_step_bind (lr_step_bind m f r) g r =
  lr_step_bind m (fun x r => lr_step_bind (f x r) g r) r.
Proof.
  revert r.
  induction m as [| x m' IHm'].
  - intros r. cbn. reflexivity.
  - intros r.
    rewrite -> lr_step_bind_LRCons.
    rewrite -> lr_step_bind_LRCons.
    rewrite -> lr_step_bind_combine_distr.
    f_equal. apply functional_extensionality. intros r'.
    rewrite -> IHm'.
    reflexivity.
Qed.

Lemma bind_assoc {R A B C} (m : lr_monad R A) (f : A -> lr_monad R B) (g : B -> lr_monad R C) :
  bind (bind m f) g = bind m (fun x => bind (f x) g).
Proof.
  unfold bind. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_bind_assoc (run_lr_monad m r) (fun x => run_lr_monad (f x)) (fun x => run_lr_monad (g x)) r).
Qed.

Lemma ask_ask {R} :
  apply (map pair (@ask R)) ask = map (fun r => (r, r)) ask.
Proof. cbv. reflexivity. Qed.

Lemma lr_step_local_id {R A} (m : lr_step R A) :
  lr_step_local (fun r => r) m = m.
Proof.
  induction m as [| x m' IHm'].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros r.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma local_id {R A} (m : lr_monad R A) :
  local (fun r => r) m = m.
Proof.
  unfold local. destruct m as [m]. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_local_id (m r)).
Qed.

Lemma lr_step_local_comp {R A} (f g : R -> R) (m : lr_step R A) :
  lr_step_local (fun r => f (g r)) m =
  lr_step_local g (lr_step_local f m).
Proof.
  induction m as [| x m' IHm'].
  - cbn. reflexivity.
  - cbn. f_equal.
    apply functional_extensionality. intros r.
    rewrite -> IHm'. reflexivity.
Qed.

Lemma local_comp {R A} (f g : R -> R) (m : lr_monad R A) :
  local (fun r => f (g r)) m = local g (local f m).
Proof.
  unfold local. cbn. f_equal.
  apply functional_extensionality. intros r.
  exact (lr_step_local_comp f g (run_lr_monad m (f (g r)))).
Qed.

Lemma local'_id {R A} (m : lr_monad R A) :
  local' (fun r => r) m = m.
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma local'_comp {R A} (f g : R -> R) (m : lr_monad R A) :
  local' (fun r => f (g r)) m = local' g (local' f m).
Proof. cbv. reflexivity. Qed.
