Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Require Import Utf8 RelationClasses Relation_Definitions.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype ssrfun zify.
From HB Require Import structures.

Require Import Generic Finite Unfinite.
Search "relation".
HB.mixin Record isOC (A : Type) (X : Type) :=
  { var_eq             : relation A
  ; var_eqb            : A -> A -> bool
  ; var_is_equivalence :: Equivalence var_eq
  ; var_eqP            : forall a b, reflect (var_eq a b) (var_eqb a b)

  ; open  : nat → A → X → X
  ; close : nat → A → X → X

  ; open_idempotent     : ∀ X i   a b, open  i a (open  i b X) = open  i b X
  ; close_idempotent    : ∀ X i j a b, var_eq a b -> close i a (close j b X) = close j b X

  ; open_close_is_close : ∀ X i   a  , close i a (open  i a X) = close i a X
  ; close_open_is_open  : ∀ X i   a  , open  i a (close i a X) = open  i a X

  ; open_comm           : ∀ X i j a b, i ≠ j
                                 → open  i a (open  j b X) = open j b (open i a X)
  ; close_comm          : ∀ X i j a b, ~ (var_eq a b)
                                 → close i a (close j b X) = close j b (close i a X)
  ; open_close_comm     : ∀ X i j a b, i ≠ j → ~ (var_eq a b)
                                 → open i a (close j b X) = close j b (open i a X)

  ; open_double_perm    : ∀ X i j a b, open  i b (close i a (open  j b X)) = open  j b (close j a (open  i a X))
  ; close_double_perm   : ∀ X i j a b, close j a (open  i a (close j b X)) = close j b (open  i b (close i a X))
  }.

HB.structure Definition OC (A : Type) := { X of isOC A X }.

Notation "M ⟨ k ↜ x ⟩" := (@open _ _  k x M) (at level 10, left associativity).
Notation "M ⟨ k ↝ x ⟩" := (@close _ _ k x M) (at level 10, left associativity).
Notation "M ⟨ ↝ x ⟩"   := (close 0 x M) (at level 10, left associativity).
Notation "M ⟨ ↜ x ⟩"   := (open  0 x M) (at level 10, left associativity).

Definition OC_db :=
  (@open_idempotent, @close_idempotent, @open_close_is_close, @close_open_is_open,
   @open_comm, @close_comm, @open_close_comm, @open_double_perm, @close_double_perm).

(**************************************** PROPERTIES ****************************************)

Section Theory.
  Context (A : Type).
  Variable X : OC.type A.
  Implicit Type (a : A) (x : X).
  #[global] Instance OC_var_equivalence : Equivalence (var_eq (s:=X)) := var_is_equivalence.

  Lemma elim_close_any j i a x : x ⟨ i ↝ a ⟩ = x → x ⟨ j ↝ a ⟩ = x.
    intro. crw by apply OC_db. reflexivity.
  Qed.

  Hint Resolve elim_close_any : core.

  Definition freshness a x := (x ⟨ ↝ a ⟩ = x).

  Hint Unfold freshness : core.

  Notation "x ♯ M" := (freshness x M) (at level 69).

  Lemma freshness_elim_close i a x : a ♯ x → x ⟨ i ↝ a ⟩ = x.
    exact: elim_close_any.
  Qed.

  Lemma elim_close_freshness i a x : x ⟨ i ↝ a ⟩ = x → a ♯ x.
    exact: elim_close_any.
  Qed.

  Corollary freshness_inv_open_close i a x : a ♯ x → x ⟨ i ↜ a ⟩ ⟨ i ↝ a ⟩ = x.
     rewrite OC_db. eauto.
  Qed.

  Lemma freshness_open_injective i a x y : a ♯ x → a ♯ y → x ⟨ i ↜ a ⟩ = y ⟨ i ↜ a ⟩ → x = y.
    move=> ? ?. move/(congr1 (fun x => x ⟨ i ↝ a ⟩)). do 2 rewrite freshness_inv_open_close //.
  Qed.

  Definition local_closedness i x := (∀ j, i <= j → ∃ a, x ⟨ j ↜ a ⟩ = x).

  Hint Unfold local_closedness : core.

  Notation "i ≻ x" := (local_closedness i x) (at level 69).

  Lemma local_closedness_weaken i j x : i <= j → i ≻ x → j ≻ x.
    intros=> ? ?.  use_hypothesis; lia.
  Qed.

  Lemma elim_open_renaming i a b x : x ⟨ i ↜ a ⟩ = x → x ⟨ i ↜ b ⟩ = x.
    intros; crw by apply OC_db.
  Qed.

  Lemma local_closedness_elim_open i j a x : i ≻ x → i <= j → x ⟨ j ↜ a ⟩ = x.
    move=> E /E => [[]] *; eapply elim_open_renaming; obvious.
  Qed.

  Corollary local_closedness_inv_close_open i a x : i ≻ x → x ⟨ i ↝ a ⟩ ⟨ i ↜ a ⟩ = x.
    move=> E. bind* (leqnn i). inst.
    rewrite OC_db.
    eapply local_closedness_elim_open; eauto.
  Qed.

  Lemma local_closedness_close_injective {i a} {x y} : i ≻ x → i ≻ y → x ⟨ i ↝ a ⟩ = y ⟨ i ↝ a ⟩ → x = y.
    move=> ? ?. move/(congr1 (fun x => x ⟨ i ↜ a ⟩)). do 2 rewrite local_closedness_inv_close_open //.
  Qed.

  Lemma freshness_preserved_by_open i b a x : a ♯ x → ~ (var_eq (s:=X) a b) → a ♯ x ⟨ i ↜ b ⟩.
    move=> ? ?. apply elim_close_freshness with (i := 1 + i).
    rewrite -open_close_comm; eauto.
    rewrite freshness_elim_close; eauto. move=> H. by symmetry in H.
  Qed.

  Lemma local_closedness_preserved_by_open i a j x : j ≻ x → j ≻ x ⟨ i ↜ a ⟩.
    move=> p k ?. case_eqp on k i; exists a.
    - by rewrite OC_db.
    - rewrite open_comm; obvious.
      rewrite (local_closedness_elim_open _ p); obvious.
  Qed.

  Lemma local_closedness_decremented_by_open i a x : i.+1 ≻ x → i ≻ x ⟨ i ↜ a ⟩.
    move=> p j ?. case_eqp on j i; exists a;
      rewrite OC_db; eauto;
      rewrite (local_closedness_elim_open _ p); eauto; lia.
  Qed.

  Lemma local_closedness_any_close_open a b i j x : i ≻ x → j ≻ x → x ⟨ i ↝ a ⟩ ⟨ i ↜ b ⟩ = x ⟨ j ↝ a ⟩ ⟨ j ↜ b ⟩.
    move=> *.
    rewrite -{1}(@local_closedness_elim_open j j b x); eauto.
    rewrite open_double_perm.
    rewrite (@local_closedness_elim_open i i); eauto.
  Qed.

  Lemma freshness_any_open_close i j {a b x} : a ♯ x → b ♯ x → x ⟨ i ↜ a ⟩ ⟨ j ↝ a ⟩ = x ⟨ i ↜ b ⟩ ⟨ j ↝ b ⟩.
    move=> p q.
    rewrite -{1}(freshness_elim_close j q).
    rewrite close_double_perm.
    by rewrite (freshness_elim_close _ p).
  Qed.
End Theory.

Notation "x ♯ M" := (freshness x M)        (at level 69).
Notation "i ≻ x" := (local_closedness i x) (at level 69).

Hint Unfold freshness local_closedness : core.

Hint Resolve
  elim_close_any freshness_elim_close elim_close_freshness
  local_closedness_weaken elim_open_renaming local_closedness_elim_open : core.

Lemma freshness_preserved_by_close {A : eqType} {X : OC.type A} i (a b : A) (x : X) : a ♯ x → a ♯ x ⟨ i ↝ b ⟩.
  let Z := fresh "Z" in case Z: (var_eqb (s:=X) a b); autounfold.
  rewrite OC_db; obvious. apply/var_eqP; by rw.
  rewrite close_comm; obvious. revert_top. move/var_eqP; by rw.
Qed.

Definition supports {V A} {X : OC.type A} (f : V → A) (S : fin A) (x : X) :=
  ∀ {v}, f v ∉ S → f v ♯ x.

Section Support.
  Context (A V : eqType) {f : V → A}.
  Variable X : OC.type A.
  Context (inj : ∀ m n, var_eq (s:=X) (f m) (f n) → m = n).
  Implicit Type (f : V → A) (a : A) (x : X).

  Lemma supports_open {i S v x} : supports f S x → supports f (S ∪ {{ f v }}) (x ⟨ i ↜ f v ⟩).
    rewrite/supports. move=> H1 v' H2. split_not_in_union.
    have: (x ⟨ i ↜ f v ⟩ ⟨ i + 1 ↝ f v' ⟩ = x ⟨ i ↜ f v ⟩).
      rewrite -open_close_comm; immediate.
      inst. by rewrite (freshness_elim_close (i + 1) H3).
      move/inj. subst_top. done.
    exact/elim_close_any.
  Qed.

  Lemma supports_close {i S v x} : supports f S x → supports f (S ∸ {{ f v }}) (x ⟨ i ↝ f v ⟩).
     rewrite /supports /freshness. move=> H1 v' H2.
     let Z := fresh "Z" in case Z: (var_eqb (s:=X) (f v) (f v')); revert_top=> /var_eqP Z.
     - move: (inj Z). subst_top. by rewrite OC_db.
     - rewrite close_comm; eauto. rewrite H1; eauto.
       move=> ?. apply H2, fin_in_and_not_implies_diff; split; eauto=> ?. simplify using (@fin_in A).
       move: Z. rw. case. reflexivity. move=> Q; symmetry in Q. done.
  Qed.
End Support.


(**************************************** LOCALLY NAMELESS ****************************************)

HB.mixin Record isLN A X of OC A X :=
  { is_locally_closed   : nat → X → bool
  ; locally_closednessP  : ∀ (x : X) (i : nat), reflect (i ≻ x) (is_locally_closed i x)

  ; is_fresh          : A → X → bool
  ; freshP            : ∀ (x : X) (a : A), reflect (a ♯ x) (is_fresh a x)

  ; freshness_support : X → fin A

  ; freshness_cofinite : ∀ (x : X) {V} (f : V → A), supports f (freshness_support x) x
  ; local_closedness_exists : ∀ (x : X), { i : nat | i ≻ x }
  }.

HB.structure Definition LN (A : Type) := { X of isLN A X & }.

(* TODO relativize to var_eq *)
(* Section RENAMING. *)
(*   Context {A : Type}. *)
(*   Context {X : LN.type A}. *)
(*   Implicit Type (a b : A) (x : X). *)

(*   Definition renaming x a b := *)
(*     let i := projT1 (local_closedness_exists x) in *)
(*     x ⟨ i ↝ a ⟩ ⟨ i ↜ b ⟩. *)

(*   Notation "x ⟨ a ↦ b ⟩" := (renaming x a b) (at level 10, left associativity). *)

(*   Lemma rename_unfold a b {x i} : i ≻ x → x ⟨ a ↦ b ⟩ = x ⟨ i ↝ a ⟩ ⟨ i ↜ b ⟩. *)
(*     move=> p. apply local_closedness_any_close_open. *)
(*     exact: projT2 (local_closedness_exists x). done. *)
(*   Qed. *)

(*   Lemma rename_preserves_local_closedness a b {i x} : ∀ c, c ≠ a → i ≻ x → i ≻ x ⟨ a ↦ b ⟩. *)
(*     move=> ? ? p j ?. *)
(*     have: 1 + j ≻ x. apply (local_closedness_weaken (i:=i)); by try lia. *)
(*     move/rename_unfold => E. rewrite {1}E. *)
(*     move=> *. *)
(*     econstructor. *)
(*     rewrite open_comm; try lia. *)
(*     rewrite open_close_comm; eauto. *)
(*     rewrite (local_closedness_elim_open _ p); obvious. *)
(*   Qed. *)

(*   Definition multi_renaming_fold (s : fin A) (f : ∀ v, v ∈ s → A): X → X. *)
(*     induction s=> acc. *)
(*     - exact: acc. *)
(*     - given A as b by (apply (f a); eauto). *)
(*       exact: (acc ⟨ a ↦ b ⟩). *)
(*     - have acc': X. apply IHs1. eauto. exact: acc. *)
(*       have acc'': X. apply IHs2. eauto. exact: acc'. *)
(*       exact: acc''. *)
(*   Defined. *)

(*   Definition multi_renaming (x : X) (f : ∀ v, v ∈ (freshness_support x) → A): X := *)
(*     @multi_renaming_fold (freshness_support x) f x. *)
(* End RENAMING. *)

(* Notation "x ⟨ a ↦ b ⟩" := (renaming x a b) (at level 10, left associativity). *)
