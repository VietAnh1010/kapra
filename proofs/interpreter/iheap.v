From shift_reset.core Require Import syntax loc.
From shift_reset.interpreter Require Import iheap.

Lemma fold_unfold_iheap_dealloc_n_O :
  forall (l : loc) (h : iheap), iheap_dealloc_n O l h = Some h.
Proof. reflexivity. Qed.

Lemma fold_unfold_iheap_dealloc_n_S :
  forall (n' : nat)
         (l : loc)
         (h : iheap),
    iheap_dealloc_n (S n') l h =
    match iheap_dealloc l h with
    | None => None
    | Some h => iheap_dealloc_n n' (loc_succ l) h
    end.
Proof. reflexivity. Qed.
