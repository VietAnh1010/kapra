Inductive ep_result (E P A : Type) : Type :=
| EPThrow : E -> P -> ep_result E P A
| EPPure : A -> P -> ep_result E P A.

Arguments EPThrow {E P A} _ _.
Arguments EPPure {E P A} _ _.

Inductive pe_result (P E A : Type) : Type :=
| PEThrow : E -> pe_result P E A
| PEPure : A -> P -> pe_result P E A.

Arguments PEThrow {P E A} _.
Arguments PEPure {P E A} _ _.

Inductive emp_result (E P A : Type) : Type :=
| EMPEmpty : P -> emp_result E P A
| EMPThrow : E -> P -> emp_result E P A
| EMPPure : A -> P -> emp_result E P A.

Arguments EMPEmpty {E P A} _.
Arguments EMPThrow {E P A} _ _.
Arguments EMPPure {E P A} _ _.

Inductive triple (A B C : Type) : Type :=
| Triple : A -> B -> C -> triple A B C.

Arguments Triple {A B C} _ _ _.
