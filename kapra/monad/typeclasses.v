Local Open Scope type_scope.

(** class Functor f where *)

Class Map (F : Type -> Type) : Type :=
  map : forall {A B}, (A -> B) -> F A -> F B.

Class MapConst (F : Type -> Type) : Type :=
  map_const : forall {A B}, B -> F A -> F B.

(** class Functor f => Applicative f where *)

Class Pure (F : Type -> Type) : Type :=
  pure : forall {A}, A -> F A.

Class Apply (F : Type -> Type) : Type :=
  apply : forall {A B}, F (A -> B) -> F A -> F B.

Class SeqLeft (F : Type -> Type) : Type :=
  seq_left : forall {A B}, F A -> F B -> F A.

Class SeqRight (F : Type -> Type) : Type :=
  seq_right : forall {A B}, F A -> F B -> F B.

(** class Applicative f => Alternative f where *)

Class Empty (F : Type -> Type) : Type :=
  empty : forall {A}, F A.

Class Combine (F : Type -> Type) : Type :=
  combine : forall {A}, F A -> F A -> F A.

(** class Applicative m => Monad m where *)

Class Bind (M : Type -> Type) : Type :=
  bind : forall {A B}, M A -> (A -> M B) -> M B.

Class Join (M : Type -> Type) : Type :=
  join : forall {A}, M (M A) -> M A.

(** MonadReader *)

Class Ask (R : Type) (M : Type -> Type) : Type :=
  ask : M R.

Class Local (R' R : Type) (M N : Type -> Type) : Type :=
  local : forall {A}, (R' -> R) -> M A -> N A.

Class Reader (R : Type) (M : Type -> Type) : Type :=
  reader : forall {A}, (R -> A) -> M A.

(** MonadExcept *)

Class Throw (E : Type) (M : Type -> Type) : Type :=
  throw : forall {A}, E -> M A.

Class Catch (E : Type) (M N : Type -> Type) : Type :=
  catch : forall {A}, M A -> (E -> N A) -> N A.

Class Try (E : Type) (M N : Type -> Type) : Type :=
  try : forall {A}, M A -> N (E + A).

Class MapError (E E' : Type) (M N : Type -> Type) : Type :=
  map_error : forall {A}, (E -> E') -> M A -> N A.

Class Except (E : Type) (M : Type -> Type) : Type :=
  except : forall {A}, E + A -> M A.

(** MonadState *)

Class Get (S : Type) (M : Type -> Type) : Type :=
  get : M S.

Class Put (S : Type) (M : Type -> Type) : Type :=
  put : S -> M unit.

Class Gets (S : Type) (M : Type -> Type) : Type :=
  gets : forall {A}, (S -> A) -> M A.

Class Modify (S : Type) (M : Type -> Type) : Type :=
  modify : (S -> S) -> M unit.

Class State (S : Type) (M : Type -> Type) : Type :=
  state : forall {A}, (S -> A * S) -> M A.

(** MonadWriter *)

Class Tell (W : Type) (M : Type -> Type) : Type :=
  tell : W -> M unit.

Class Listen (W : Type) (M : Type -> Type) : Type :=
  listen : forall {A}, M A -> M (A * W).

Class Censor (W W' : Type) (M N : Type -> Type) : Type :=
  censor : forall {A}, (W -> W') -> M A -> N A.

Class Listens (W : Type) (M : Type -> Type) : Type :=
  listens : forall {A B}, (W -> B) -> M A -> M (A * B).

Class Writer (W : Type) (M : Type -> Type) : Type :=
  writer : forall {A}, A * W -> M A.

(** MonadCont *)

Class CallCC (M : Type -> Type) : Type :=
  callcc : forall {A B}, ((A -> M B) -> M A) -> M A.

Class Reset (R : Type) (M N : Type -> Type) : Type :=
  reset : M R -> N R.

Class Shift (R : Type) (M N : Type -> Type) : Type :=
  shift : forall {A}, ((A -> N R) -> M R) -> M A.

Class Cont (R : Type) (M : Type -> Type) : Type :=
  cont : forall {A}, ((A -> R) -> R) -> M A.

(** MonadSelect *)

Class Select (R : Type) (M : Type -> Type) : Type :=
  select : forall {A}, ((A -> R) -> A) -> M A.

(** MonadAccum *)

Class Look (W : Type) (M : Type -> Type) : Type :=
  look : M W.

Class Add (W : Type) (M : Type -> Type) : Type :=
  add : W -> M unit.

Class Looks (W : Type) (M : Type -> Type) : Type :=
  looks : forall {A}, (W -> A) -> M A.

Class Accum (W : Type) (M : Type -> Type) : Type :=
  accum : forall {A}, (W -> A * W) -> M A.

(** MonadList *)

Class Cons (M : Type -> Type) : Type :=
  cons : forall {A}, A -> M A -> M A.

Class Split (M : Type -> Type) : Type :=
  split : forall {A}, M A -> M (option (A * M A)).

(** MonadPipe *)

Class Await (I : Type) (M : Type -> Type) : Type :=
  await : M I.

Class Yield (O : Type) (M : Type -> Type) : Type :=
  yield : O -> M unit.

Class ReplaceAwait (I : Type) (M N : Type -> Type) : Type :=
  replace_await : forall {A}, N I -> M A -> N A.

Class ReplaceYield (O : Type) (M N : Type -> Type) : Type :=
  replace_yield : forall {A B}, M A -> (O -> N B) -> N A.

Class MapInput (I' I : Type) (M N : Type -> Type) : Type :=
  map_input : forall {A}, (I' -> I) -> M A -> N A.

Class MapOutput (O O' : Type) (M N : Type -> Type) : Type :=
  map_output : forall {A}, (O -> O') -> M A -> N A.

(** MonadFinally *)

Class Finally (M : Type -> Type) : Type :=
  finally : forall {A B}, M A -> M B -> M A.

(** Notations *)

Declare Scope monad_scope.
Delimit Scope monad_scope with monad.

Notation "f <$> m" := (map f m) (at level 65, right associativity) : monad_scope.
Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : monad_scope.
Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : monad_scope.
Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : monad_scope.
Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : monad_scope.
Notation "m1 <|> m2" := (combine m1 m2) (at level 55, left associativity) : monad_scope.
Notation "m >>= f" := (bind m f) (at level 50, left associativity) : monad_scope.

Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : monad_scope.
Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : monad_scope.
