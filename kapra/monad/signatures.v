Module Type Typ.
  Parameter t : Type.
End Typ.

Module Type SemigroupMixin (Import T : Typ).
  Parameter combine : t -> t -> t.
End SemigroupMixin.

Module Type Semigroup.
  Include Typ.
  Include SemigroupMixin.
End Semigroup.

Module Type MonoidMixin (Import T : Typ).
  Parameter empty : t.
End MonoidMixin.

Module Type Monoid.
  Include Semigroup.
  Include MonoidMixin.
End Monoid.

Module Type Typ1.
  Parameter t : Type -> Type.
End Typ1.

Module Type FunctorMixin (Import F : Typ1).
  Parameter map : forall {A B}, (A -> B) -> t A -> t B.
End FunctorMixin.

Module Type Functor.
  Include Typ1.
  Include FunctorMixin.
End Functor.

Module Type ApplicativeMixin (Import F : Typ1).
  Parameter pure : forall {A}, A -> t A.
  Parameter apply : forall {A B}, t (A -> B) -> t A -> t B.
End ApplicativeMixin.

Module Type Applicative.
  Include Functor.
  Include ApplicativeMixin.
End Applicative.

Module Type AlternativeMixin (Import F : Typ1).
  Parameter empty : forall {A}, t A.
  Parameter combine : forall {A}, t A -> t A -> t A.
End AlternativeMixin.

Module Type Alternative.
  Include Applicative.
  Include AlternativeMixin.
End Alternative.

Module Type MonadMixin (Import F : Typ1).
  Parameter bind : forall {A B}, t A -> (A -> t B) -> t B.
End MonadMixin.

Module Type Monad.
  Include Applicative.
  Include MonadMixin.
End Monad.

Module Type MonadReaderMixin (Import F : Typ1).
  Parameter r : Type.
  Parameter ask : t r.
  Parameter reader : forall {A}, (r -> A) -> t A.
  Parameter local : forall {A}, (r -> r) -> t A -> t A.
End MonadReaderMixin.

Module Type MonadReader.
  Include Monad.
  Include MonadReaderMixin.
End MonadReader.

Module Type MonadWriterMixin (Import F : Typ1).
  Parameter w : Type.
  Parameter tell : w -> t unit.
  Parameter writer : forall {A}, A * w -> t A.
  Parameter listen : forall {A}, t A -> t (A * w).
  Parameter pass : forall {A}, t (A * (w -> w)) -> t A.
End MonadWriterMixin.

Module Type MonadWriter.
  Include Monad.
  Include MonadWriterMixin.
End MonadWriter.

Module Type MonadStateMixin (Import F : Typ1).
  Parameter s : Type.
  Parameter get : t s.
  Parameter put : s -> t unit.
  Parameter state : forall {A}, (s -> A * s) -> t A.
End MonadStateMixin.

Module Type MonadState.
  Include Monad.
  Include MonadStateMixin.
End MonadState.

Module Type MonadExceptMixin (Import F : Typ1).
  Parameter e : Type.
  Parameter throw : forall {A}, e -> t A.
  Parameter except : forall {A}, e + A -> t A.
  Parameter catch : forall {A}, t A -> (e -> t A) -> t A.
End MonadExceptMixin.

Module Type MonadExcept.
  Include Monad.
  Include MonadExceptMixin.
End MonadExcept.

Module Type MonadContMixin (Import F : Typ1).
  Parameter callcc : forall {A B}, ((A -> t B) -> t A) -> t A.
End MonadContMixin.

Module Type MonadCont.
  Include Monad.
  Include MonadContMixin.
End MonadCont.

Module Type MonadSelectMixin (Import F : Typ1).
  Parameter r : Type.
  Parameter select : forall {A}, ((A -> r) -> A) -> t A.
End MonadSelectMixin.

Module Type MonadSelect.
  Include Monad.
  Include MonadSelectMixin.
End MonadSelect.

Module Type MonadAccumMixin (Import F : Typ1).
  Parameter w : Type.
  Parameter look : t w.
  Parameter add : w -> t unit.
  Parameter accum : forall {A}, (w -> A * w) -> t A.
End MonadAccumMixin.

Module Type MonadAccum.
  Include Monad.
  Include MonadAccumMixin.
End MonadAccum.

Module Type MonadListMixin (Import F : Typ1).
  Parameter cons : forall {A}, A -> t A -> t A.
  Parameter split : forall {A}, t A -> t (option (A * t A)).
End MonadListMixin.

Module Type MonadList.
  Include Monad.
  Include AlternativeMixin.
  Include MonadListMixin.
End MonadList.
