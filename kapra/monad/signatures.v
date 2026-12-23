Module Type Typ.
  Parameter t : Type.
End Typ.

Module Type Typ1.
  Parameter t : Type -> Type.
End Typ1.

(** class Semigroup a where *)

Module Type Semigroup.
  Include Typ.
  Parameter combine : t -> t -> t.
End Semigroup.

(** class Semigroup a => Monoid a where *)

Module Type Monoid.
  Include Semigroup.
  Parameter empty : t.
End Monoid.

(** class Functor f where *)

Module Type Map (F : Typ1).
  Parameter map : forall {A B}, (A -> B) -> F.t A -> F.t B.
End Map.

Module Type MapConst (F : Typ1).
  Parameter map_const : forall {A B}, B -> F.t A -> F.t B.
End MapConst.

Module Type Functor.
  Include Typ1.
  Include Map.
  Include MapConst.
End Functor.

(** class Functor f => Applicative f where *)

Module Type Pure (F : Typ1).
  Parameter pure : forall {A}, A -> F.t A.
End Pure.

Module Type Apply (F : Typ1).
  Parameter apply : forall {A B}, F.t (A -> B) -> F.t A -> F.t B.
End Apply.

Module Type SeqLeft (F : Typ1).
  Parameter seq_left : forall {A B}, F.t A -> F.t B -> F.t A.
End SeqLeft.

Module Type SeqRight (F : Typ1).
  Parameter seq_right : forall {A B}, F.t A -> F.t B -> F.t B.
End SeqRight.

Module Type Applicative.
  Include Functor.
  Include Pure.
  Include Apply.
  Include SeqLeft.
  Include SeqRight.
End Applicative.

(** class Applicative f => Alternative f where *)

Module Type Empty (F : Typ1).
  Parameter empty : forall {A}, F.t A.
End Empty.

Module Type Combine (F : Typ1).
  Parameter combine : forall {A}, F.t A -> F.t A -> F.t A.
End Combine.

Module Type Alternative.
  Include Applicative.
  Include Empty.
  Include Combine.
End Alternative.

(** class Applicative m => Monad m where *)

Module Type Bind (M : Typ1).
  Parameter bind : forall {A B}, M.t A -> (A -> M.t B) -> M.t B.
End Bind.

Module Type Join (M : Typ1).
  Parameter join : forall {A}, M.t (M.t A) -> M.t A.
End Join.

Module Type Monad.
  Include Applicative.
  Include Bind.
  Include Join.
End Monad.

(** MonadReader *)

Module Type Ask (R : Typ) (M : Typ1).
  Parameter ask : M.t R.t.
End Ask.

Module Type Local (R' R : Typ) (M N : Typ1).
  Parameter local : forall {A}, (R'.t -> R.t) -> M.t A -> N.t A.
End Local.

Module Type Reader (R : Typ) (M : Typ1).
  Parameter reader : forall {A}, (R.t -> A) -> M.t A.
End Reader.

(** MonadExcept *)

Module Type Throw (E : Typ) (M : Typ1).
  Parameter throw : forall {A}, E.t -> M.t A.
End Throw.

Module Type Catch (E : Typ) (M N : Typ1).
  Parameter catch : forall {A}, M.t A -> (E.t -> N.t A) -> N.t A.
End Catch.

Module Type Try (E : Typ) (M N : Typ1).
  Parameter try : forall {A}, M.t A -> N.t (E.t + A).
End Try.

Module Type MapError (E E' : Typ) (M N : Typ1).
  Parameter map_error : forall {A}, (E.t -> E'.t) -> M.t A -> N.t A.
End MapError.

Module Type Except (E : Typ) (M : Typ1).
  Parameter except : forall {A}, E.t + A -> M.t A.
End Except.

(** MonadState *)

Module Type Get (S : Typ) (M : Typ1).
  Parameter get : M.t S.t.
End Get.

Module Type Put (S : Typ) (M : Typ1).
  Parameter put : S.t -> M.t unit.
End Put.

Module Type Gets (S : Typ) (M : Typ1).
  Parameter gets : forall {A}, (S.t -> A) -> M.t A.
End Gets.

Module Type Modify (S : Typ) (M : Typ1).
  Parameter modify : (S.t -> S.t) -> M.t unit.
End Modify.

Module Type State (S : Typ) (M : Typ1).
  Parameter state : forall {A}, (S.t -> A * S.t) -> M.t A.
End State.

(** MonadWriter *)

Module Type Tell (W : Typ) (M : Typ1).
  Parameter tell : W.t -> M.t unit.
End Tell.

Module Type Listen (W : Typ) (M : Typ1).
  Parameter listen : forall {A}, M.t A -> M.t (A * W.t).
End Listen.

Module Type Censor (W W' : Typ) (M N : Typ1).
  Parameter censor : forall {A}, (W.t -> W'.t) -> M.t A -> N.t A.
End Censor.

Module Type Listens (W : Typ) (M : Typ1).
  Parameter listens : forall {A B}, (W.t -> B) -> M.t A -> M.t (A * B).
End Listens.

Module Type Writer (W : Typ) (M : Typ1).
  Parameter writer : forall {A}, A * W.t -> M.t A.
End Writer.

(** MonadCont *)

Module Type CallCC (M : Typ1).
  Parameter callcc : forall {A B}, ((A -> M.t B) -> M.t A) -> M.t A.
End CallCC.

Module Type Reset (R : Typ) (M N : Typ1).
  Parameter reset : M.t R.t -> N.t R.t.
End Reset.

Module Type Shift (R : Typ) (M N : Typ1).
  Parameter shift : forall {A}, ((A -> N.t R.t) -> M.t R.t) -> M.t A.
End Shift.

Module Type Cont (R : Typ) (M : Typ1).
  Parameter cont : forall {A}, ((A -> R.t) -> R.t) -> M.t A.
End Cont.

(** MonadSelect *)

Module Type Select (R : Typ) (M : Typ1).
  Parameter select : forall {A}, ((A -> R.t) -> A) -> M.t A.
End Select.

(** MonadAccum *)

Module Type Look (W : Typ) (M : Typ1).
  Parameter look : M.t W.t.
End Look.

Module Type Add (W : Typ) (M : Typ1).
  Parameter add : W.t -> M.t unit.
End Add.

Module Type Looks (W : Typ) (M : Typ1).
  Parameter looks : forall {A}, (W.t -> A) -> M.t A.
End Looks.

Module Type Accum (W : Typ) (M : Typ1).
  Parameter accum : forall {A}, (W.t -> A * W.t) -> M.t A.
End Accum.

(** MonadList *)

Module Type Cons (M : Typ1).
  Parameter cons : forall {A}, A -> M.t A -> M.t A.
End Cons.

Module Type Split (M : Typ1).
  Parameter split : forall {A}, M.t A -> M.t (option (A * M.t A)).
End Split.

(** MonadPipe *)

Module Type Await (I : Typ) (M : Typ1).
  Parameter await : M.t I.t.
End Await.

Module Type Yield (O : Typ) (M : Typ1).
  Parameter yield : O.t -> M.t unit.
End Yield.

Module Type ReplaceAwait (I : Typ) (M N : Typ1).
  Parameter replace_await : forall {A}, N.t I.t -> M.t A -> N.t A.
End ReplaceAwait.

Module Type ReplaceYield (O : Typ) (M N : Typ1).
  Parameter replace_yield : forall {A B}, M.t A -> (O.t -> N.t B) -> N.t A.
End ReplaceYield.

Module Type MapInput (I' I : Typ) (M N : Typ1).
  Parameter map_input : forall {A}, (I'.t -> I.t) -> M.t A -> N.t A.
End MapInput.

Module Type MapOutput (O O' : Typ) (M N : Typ1).
  Parameter map_output : forall {A}, (O.t -> O'.t) -> M.t A -> N.t A.
End MapOutput.

(** MonadFinally *)

Module Type Finally (M : Typ1).
  Parameter finally : forall {A B}, M.t A -> M.t B -> M.t A.
End Finally.
