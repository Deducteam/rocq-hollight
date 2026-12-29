Require Import HOLLight.HOLLight.
Require Import HOLLight.make_complex_param.
Axiom thm_EQ_REFL : forall (HOLT : HOLTheory) {A : Type'}, forall x : A, heq HOLT x x.
Axiom thm_REFL_CLAUSE : forall (HOLT : HOLTheory) {A : Type'}, forall x : A, heq HOLT (heq HOLT x x) (htrue HOLT).
Axiom thm_EQ_SYM : forall (HOLT : HOLTheory) {A : Type'}, forall x : A, forall y : A, (heq HOLT x y) -> heq HOLT y x.
Axiom thm_EQ_SYM_EQ : forall (HOLT : HOLTheory) {A : Type'}, forall x : A, forall y : A, heq HOLT (heq HOLT x y) (heq HOLT y x).
Axiom thm_EQ_TRANS : forall (HOLT : HOLTheory) {A : Type'}, forall x : A, forall y : A, forall z : A, (hand HOLT (heq HOLT x y) (heq HOLT y z)) -> heq HOLT x z.
Axiom thm_BETA_THM : forall (HOLT : HOLTheory) {A B : Type'}, forall f : A -> B, forall y : A, heq HOLT ((fun x : A => f x) y) (f y).
Axiom thm_ABS_SIMP : forall (HOLT : HOLTheory) {A B : Type'}, forall t1 : A, forall t2 : B, heq HOLT ((fun x : B => t1) t2) t1.
Axiom thm_CONJ_ASSOC : forall (HOLT : HOLTheory), forall t1 : Prop, forall t2 : Prop, forall t3 : Prop, heq HOLT (hand HOLT t1 (hand HOLT t2 t3)) (hand HOLT (hand HOLT t1 t2) t3).
Axiom thm_CONJ_SYM : forall (HOLT : HOLTheory), forall t1 : Prop, forall t2 : Prop, heq HOLT (hand HOLT t1 t2) (hand HOLT t2 t1).
Axiom thm_CONJ_ACI : forall (HOLT : HOLTheory) (r : Prop) (p : Prop) (q : Prop), hand HOLT (heq HOLT (hand HOLT p q) (hand HOLT q p)) (hand HOLT (heq HOLT (hand HOLT (hand HOLT p q) r) (hand HOLT p (hand HOLT q r))) (hand HOLT (heq HOLT (hand HOLT p (hand HOLT q r)) (hand HOLT q (hand HOLT p r))) (hand HOLT (heq HOLT (hand HOLT p p) p) (heq HOLT (hand HOLT p (hand HOLT p q)) (hand HOLT p q))))).
Axiom thm_DISJ_ASSOC : forall (HOLT : HOLTheory), forall t1 : Prop, forall t2 : Prop, forall t3 : Prop, heq HOLT (hor HOLT t1 (hor HOLT t2 t3)) (hor HOLT (hor HOLT t1 t2) t3).
Axiom thm_DISJ_SYM : forall (HOLT : HOLTheory), forall t1 : Prop, forall t2 : Prop, heq HOLT (hor HOLT t1 t2) (hor HOLT t2 t1).
Axiom thm_DISJ_ACI : forall (HOLT : HOLTheory) (r : Prop) (p : Prop) (q : Prop), hand HOLT (heq HOLT (hor HOLT p q) (hor HOLT q p)) (hand HOLT (heq HOLT (hor HOLT (hor HOLT p q) r) (hor HOLT p (hor HOLT q r))) (hand HOLT (heq HOLT (hor HOLT p (hor HOLT q r)) (hor HOLT q (hor HOLT p r))) (hand HOLT (heq HOLT (hor HOLT p p) p) (heq HOLT (hor HOLT p (hor HOLT p q)) (hor HOLT p q))))).
Axiom thm_IMP_CONJ : forall (HOLT : HOLTheory) (p : Prop) (q : Prop) (r : Prop), heq HOLT ((hand HOLT p q) -> r) (p -> q -> r).
Axiom thm_IMP_CONJ_ALT : forall (HOLT : HOLTheory) (q : Prop) (p : Prop) (r : Prop), heq HOLT ((hand HOLT p q) -> r) (q -> p -> r).
Axiom thm_LEFT_OR_DISTRIB : forall (HOLT : HOLTheory), forall p : Prop, forall q : Prop, forall r : Prop, heq HOLT (hand HOLT p (hor HOLT q r)) (hor HOLT (hand HOLT p q) (hand HOLT p r)).
Axiom thm_RIGHT_OR_DISTRIB : forall (HOLT : HOLTheory), forall p : Prop, forall q : Prop, forall r : Prop, heq HOLT (hand HOLT (hor HOLT p q) r) (hor HOLT (hand HOLT p r) (hand HOLT q r)).
Axiom thm_FORALL_SIMP : forall (HOLT : HOLTheory) {A : Type'}, forall t : Prop, heq HOLT (forall x : A, t) t.
Axiom thm_EXISTS_SIMP : forall (HOLT : HOLTheory) {A : Type'}, forall t : Prop, heq HOLT (hex HOLT (fun x : A => t)) t.
Axiom thm_EQ_CLAUSES : forall (HOLT : HOLTheory), forall t : Prop, hand HOLT (heq HOLT (heq HOLT (htrue HOLT) t) t) (hand HOLT (heq HOLT (heq HOLT t (htrue HOLT)) t) (hand HOLT (heq HOLT (heq HOLT (hfalse HOLT) t) (hnot HOLT t)) (heq HOLT (heq HOLT t (hfalse HOLT)) (hnot HOLT t)))).
Axiom thm_NOT_CLAUSES_WEAK : forall (HOLT : HOLTheory), hand HOLT (heq HOLT (hnot HOLT (htrue HOLT)) (hfalse HOLT)) (heq HOLT (hnot HOLT (hfalse HOLT)) (htrue HOLT)).
Axiom thm_AND_CLAUSES : forall (HOLT : HOLTheory), forall t : Prop, hand HOLT (heq HOLT (hand HOLT (htrue HOLT) t) t) (hand HOLT (heq HOLT (hand HOLT t (htrue HOLT)) t) (hand HOLT (heq HOLT (hand HOLT (hfalse HOLT) t) (hfalse HOLT)) (hand HOLT (heq HOLT (hand HOLT t (hfalse HOLT)) (hfalse HOLT)) (heq HOLT (hand HOLT t t) t)))).
Axiom thm_OR_CLAUSES : forall (HOLT : HOLTheory), forall t : Prop, hand HOLT (heq HOLT (hor HOLT (htrue HOLT) t) (htrue HOLT)) (hand HOLT (heq HOLT (hor HOLT t (htrue HOLT)) (htrue HOLT)) (hand HOLT (heq HOLT (hor HOLT (hfalse HOLT) t) t) (hand HOLT (heq HOLT (hor HOLT t (hfalse HOLT)) t) (heq HOLT (hor HOLT t t) t)))).
Axiom thm_IMP_CLAUSES : forall (HOLT : HOLTheory), forall t : Prop, hand HOLT (heq HOLT (htrue HOLT -> t) t) (hand HOLT (heq HOLT (t -> htrue HOLT) (htrue HOLT)) (hand HOLT (heq HOLT (hfalse HOLT -> t) (htrue HOLT)) (hand HOLT (heq HOLT (t -> t) (htrue HOLT)) (heq HOLT (t -> hfalse HOLT) (hnot HOLT t))))).
Axiom thm_EXISTS_UNIQUE_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, heq HOLT (@hex1 HOLT A (fun x : A => P x)) (hand HOLT (hex HOLT (fun x : A => P x)) (forall x : A, forall x' : A, (hand HOLT (P x) (P x')) -> heq HOLT x x')).
Axiom thm_EXISTS_REFL : forall (HOLT : HOLTheory) {A : Type'}, forall a : A, hex HOLT (fun x : A => heq HOLT x a).
Axiom thm_EXISTS_UNIQUE_REFL : forall (HOLT : HOLTheory) {A : Type'}, forall a : A, @hex1 HOLT A (fun x : A => heq HOLT x a).
Axiom thm_UNWIND_THM1 : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall a : A, heq HOLT (hex HOLT (fun x : A => hand HOLT (heq HOLT a x) (P x))) (P a).
Axiom thm_UNWIND_THM2 : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall a : A, heq HOLT (hex HOLT (fun x : A => hand HOLT (heq HOLT x a) (P x))) (P a).
Axiom thm_FORALL_UNWIND_THM2 : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall a : A, heq HOLT (forall x : A, (heq HOLT x a) -> P x) (P a).
Axiom thm_FORALL_UNWIND_THM1 : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall a : A, heq HOLT (forall x : A, (heq HOLT a x) -> P x) (P a).
Axiom thm_SWAP_FORALL_THM : forall (HOLT : HOLTheory) {A B : Type'}, forall P : A -> B -> Prop, heq HOLT (forall x : A, forall y : B, P x y) (forall y : B, forall x : A, P x y).
Axiom thm_SWAP_EXISTS_THM : forall (HOLT : HOLTheory) {A B : Type'}, forall P : A -> B -> Prop, heq HOLT (hex HOLT (fun x : A => hex HOLT (fun y : B => P x y))) (hex HOLT (fun y : B => hex HOLT (fun x : A => P x y))).
Axiom thm_FORALL_AND_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : A -> Prop, heq HOLT (forall x : A, hand HOLT (P x) (Q x)) (hand HOLT (forall x : A, P x) (forall x : A, Q x)).
Axiom thm_AND_FORALL_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : A -> Prop, heq HOLT (hand HOLT (forall x : A, P x) (forall x : A, Q x)) (forall x : A, hand HOLT (P x) (Q x)).
Axiom thm_LEFT_AND_FORALL_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT (hand HOLT (forall x : A, P x) Q) (forall x : A, hand HOLT (P x) Q).
Axiom thm_RIGHT_AND_FORALL_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (hand HOLT P (forall x : A, Q x)) (forall x : A, hand HOLT P (Q x)).
Axiom thm_EXISTS_OR_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : A -> Prop, heq HOLT (hex HOLT (fun x : A => hor HOLT (P x) (Q x))) (hor HOLT (hex HOLT (fun x : A => P x)) (hex HOLT (fun x : A => Q x))).
Axiom thm_OR_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : A -> Prop, heq HOLT (hor HOLT (hex HOLT (fun x : A => P x)) (hex HOLT (fun x : A => Q x))) (hex HOLT (fun x : A => hor HOLT (P x) (Q x))).
Axiom thm_LEFT_OR_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT (hor HOLT (hex HOLT (fun x : A => P x)) Q) (hex HOLT (fun x : A => hor HOLT (P x) Q)).
Axiom thm_RIGHT_OR_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (hor HOLT P (hex HOLT (fun x : A => Q x))) (hex HOLT (fun x : A => hor HOLT P (Q x))).
Axiom thm_LEFT_EXISTS_AND_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT (hex HOLT (fun x : A => hand HOLT (P x) Q)) (hand HOLT (hex HOLT (fun x : A => P x)) Q).
Axiom thm_RIGHT_EXISTS_AND_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (hex HOLT (fun x : A => hand HOLT P (Q x))) (hand HOLT P (hex HOLT (fun x : A => Q x))).
Axiom thm_TRIV_EXISTS_AND_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : Prop, heq HOLT (hex HOLT (fun x : A => hand HOLT P Q)) (hand HOLT (hex HOLT (fun x : A => P)) (hex HOLT (fun x : A => Q))).
Axiom thm_LEFT_AND_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT (hand HOLT (hex HOLT (fun x : A => P x)) Q) (hex HOLT (fun x : A => hand HOLT (P x) Q)).
Axiom thm_RIGHT_AND_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (hand HOLT P (hex HOLT (fun x : A => Q x))) (hex HOLT (fun x : A => hand HOLT P (Q x))).
Axiom thm_TRIV_AND_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : Prop, heq HOLT (hand HOLT (hex HOLT (fun x : A => P)) (hex HOLT (fun x : A => Q))) (hex HOLT (fun x : A => hand HOLT P Q)).
Axiom thm_TRIV_FORALL_OR_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : Prop, heq HOLT (forall x : A, hor HOLT P Q) (hor HOLT (forall x : A, P) (forall x : A, Q)).
Axiom thm_TRIV_OR_FORALL_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : Prop, heq HOLT (hor HOLT (forall x : A, P) (forall x : A, Q)) (forall x : A, hor HOLT P Q).
Axiom thm_RIGHT_IMP_FORALL_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (P -> forall x : A, Q x) (forall x : A, P -> Q x).
Axiom thm_RIGHT_FORALL_IMP_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (forall x : A, P -> Q x) (P -> forall x : A, Q x).
Axiom thm_LEFT_IMP_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT ((hex HOLT (fun x : A => P x)) -> Q) (forall x : A, (P x) -> Q).
Axiom thm_LEFT_FORALL_IMP_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT (forall x : A, (P x) -> Q) ((hex HOLT (fun x : A => P x)) -> Q).
Axiom thm_TRIV_FORALL_IMP_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : Prop, heq HOLT (forall x : A, P -> Q) ((hex HOLT (fun x : A => P)) -> forall x : A, Q).
Axiom thm_TRIV_EXISTS_IMP_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : Prop, heq HOLT (hex HOLT (fun x : A => P -> Q)) ((forall x : A, P) -> hex HOLT (fun x : A => Q)).
Axiom thm_MONO_FORALL : forall (HOLT : HOLTheory) {A : Type'} (P : A -> Prop) (Q : A -> Prop), (forall x : A, (P x) -> Q x) -> (forall x : A, P x) -> forall x : A, Q x.
Axiom thm_MONO_EXISTS : forall (HOLT : HOLTheory) {A : Type'} (P : A -> Prop) (Q : A -> Prop), (forall x : A, (P x) -> Q x) -> (hex HOLT (fun x : A => P x)) -> hex HOLT (fun x : A => Q x).
Axiom thm_WLOG_RELATION : forall (HOLT : HOLTheory) {A : Type'}, forall R' : A -> A -> Prop, forall P : A -> A -> Prop, (hand HOLT (forall x : A, forall y : A, (P x y) -> P y x) (hand HOLT (forall x : A, forall y : A, hor HOLT (R' x y) (R' y x)) (forall x : A, forall y : A, (R' x y) -> P x y))) -> forall x : A, forall y : A, P x y.
Axiom thm_EXISTS_UNIQUE_ALT : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, heq HOLT (@hex1 HOLT A (fun x : A => P x)) (hex HOLT (fun x : A => forall y : A, heq HOLT (P y) (heq HOLT x y))).
Axiom thm_EXISTS_UNIQUE : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, heq HOLT (@hex1 HOLT A (fun x : A => P x)) (hex HOLT (fun x : A => hand HOLT (P x) (forall y : A, (P y) -> heq HOLT y x))).
