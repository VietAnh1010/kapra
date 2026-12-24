From kapra.core Require Import syntax.
From kapra.monad Require except.
From kapra.monad Require Import datatypes es_monad.
From kapra.interpreter Require Import error iheap.

Local Unset Elimination Schemes.
Local Unset Case Analysis Schemes.

Inductive irequest : Type :=
| IRShift : metakont -> (val -> es_monad irequest iheap val) -> irequest
| IRControl : metakont -> (val -> es_monad irequest iheap val) -> irequest
| IRRaise : val -> irequest
| IRPerform : metakont -> val -> irequest.

Definition irequest_to_val (r : irequest) : val :=
  match r with
  | IRShift _ _ => Undelimited_shift
  | IRControl _ _ => Undelimited_control
  | IRRaise v => v
  | IRPerform _ v => Unhandled_effect v
  end.

Definition iv_monad : Type -> Type := except.t val.
Definition ivh_monad : Type -> Type := es_monad val iheap.
Definition irh_monad : Type -> Type := es_monad irequest iheap.

Definition ivh_monad_to_irh_monad {A} : ivh_monad A -> irh_monad A :=
  map_error IRRaise.

Definition irh_monad_to_ivh_monad {A} : irh_monad A -> ivh_monad A :=
  map_error irequest_to_val.

Definition iv_monad_to_ivh_monad {A} (m : iv_monad A) : ivh_monad A :=
  ESMonad
    (fun h =>
       match except.run_except m with
       | inl v => EPThrow v h
       | inr x => EPPure x h
       end).

Definition iv_monad_to_irh_monad {A} (m : iv_monad A) : irh_monad A :=
  ESMonad
    (fun h =>
       match except.run_except m with
       | inl v => EPThrow (IRRaise v) h
       | inr x => EPPure x h
       end).
