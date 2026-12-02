Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

From Coq Require Import Program.Equality Wf_nat.
From mathcomp Require Import ssreflect fintype ssrbool ssrnat ssrfun eqtype zify seq choice.
From HB Require Import structures.


Require Import Generic Finite Unfinite LocallyNameless.


Declare Scope lp_scope.
Delimit Scope lp_scope with lp.
Open Scope lp_scope.

(* A countable supply of fresh variable names. *)
Parameter V : Generative.type.

(********************************************************** TM **********************************************************)

Inductive sort : Type :=
  | sort_type : sort
  | sort_kind : sort
.

Inductive binder := binder_lam | binder_pi.

Inductive tm : Type :=
  | tm_sort : sort -> tm
  | tm_bvar : nat -> tm
  | tm_fvar : forall (a : tm), Annotated V a -> tm
  | tm_abs  : binder -> sort -> tm -> tm -> tm
  | tm_app  : sort -> tm -> tm -> tm
.

Check @LambdaPi.tm.


Notation "'⋆ₛ'"   := (@sort_type) : lp_scope.
Notation "'□ₛ'"  := (@sort_kind) : lp_scope.
Notation "'⋆'"    := (@tm_sort sort_type) : lp_scope.
Notation "'□'"   := (@tm_sort sort_kind) : lp_scope.
Notation "'♭_' m" := (@tm_bvar m) (at level 8, m at level 1) : lp_scope.
Notation "x ^^ a" := (@tm_fvar _ (annotated_unfinite a x)) (at level 10) : lp_scope.
Notation "A $_ r B"     := (@tm_app r A B)             (at level 15, r at level 1, left associativity, format "A  $_ r  B") : lp_scope.
Notation "'Π⋆' A , B"   := (@tm_abs binder_pi  sort_type A B) (at level 20, A at level 200, right associativity) : lp_scope.
Notation "'Π□' A , B"  := (@tm_abs binder_pi  sort_kind A B) (at level 20, A at level 200, right associativity) : lp_scope.
Notation "'λ⋆' A , B"   := (@tm_abs binder_lam sort_type A B) (at level 20, A at level 200, right associativity) : lp_scope.
Notation "'λ□' A , B"  := (@tm_abs binder_lam sort_kind A B) (at level 20, A at level 200, right associativity) : lp_scope.
Notation "'Π' [ s ] A , B"   := (@tm_abs binder_pi  s A B) (at level 20, A at level 200, right associativity) : lp_scope.
Notation "'λ' [ s ] A , B"   := (@tm_abs binder_lam s A B) (at level 20, A at level 200, right associativity) : lp_scope.


(********************************************************** FV **********************************************************)

Notation free_var a  := (@Annotated V tm a).
Notation fvar        := (@Annotated_box V tm).
Notation mk_fvar v a := (annotated_box_unfinite a v).

Definition free_var_as_tm {a} (v : free_var a) := tm_fvar v.
Definition fvar_as_tm         (v : fvar)       := tm_fvar (annotated_unbox v).

Coercion fvar_as_tm : fvar >-> tm.

Ltac destruct_fvar :=
  match goal with
  | [ H : fvar |- _ ] => let x := fresh "x" in
                        let P := fresh "H" in
                        destruct H as [z P]; destruct P
  | [ H : free_var ?E  |- _ ] => destruct H
  end.

Ltac open_solve := simpl in *; (simpl_eq || destruct_fvar); remove_trivial_eq; immediate.

(********************************************************** EQ **********************************************************)

Definition eq_sort a b : bool :=
  match a, b with
  | sort_type, sort_type => true
  | sort_kind, sort_kind => true
  | _, _ => false
  end.

Lemma eq_sortP : Equality.axiom eq_sort.
Proof. by do 2!case; constructor. Qed.

HB.instance Definition _ := hasDecEq.Build sort eq_sortP.

Lemma eq_sortE : eq_sort = eq_op. Proof. by []. Qed.

Definition eq_binder a b : bool :=
  match a, b with
  | binder_pi, binder_pi => true
  | binder_lam, binder_lam => true
  | _, _ => false
  end.

Lemma eq_binderP : Equality.axiom eq_binder.
Proof. by do 2!case; constructor. Qed.

HB.instance Definition _ := hasDecEq.Build binder eq_binderP.

Lemma eq_binderE : eq_sort = eq_op. Proof. by []. Qed.

Fixpoint eq_tm a b : bool :=
  match a, b with
  | tm_sort s1, tm_sort s2 => s1 == s2
  | tm_bvar m, tm_bvar n => m == n
  | x ^^ t, y ^^ u => (x == y) && eq_tm t u
  | tm_abs b s t u, tm_abs d r v w => (b == d) && (s == r) && eq_tm t v && eq_tm u w
  | tm_app s t u, tm_app r v w => (s == r) && eq_tm t v && eq_tm u w
  | _, _ => false
  end.

Lemma eq_tmP : Equality.axiom eq_tm.
Proof. elim; intros; repeat destruct_fvar; destruct y; try constructor; immediate; repeat destruct_fvar.
       case_eqp; constructor; immediate.
       case_eqp; constructor; immediate.
       eapply iffP. apply/andP. case. move=> /eqP -> /H -> //=. case; subst_top_all. split. by apply/eqP. by apply/H.
       eapply iffP. apply/andP. move=> [] /andP [] /andP [] /eqP -> /eqP -> /H -> /H0 ->. done.
       case; subst_top_all. split. apply/andP. split. apply/andP. split. by apply/eqP. by apply/eqP. by apply/H. by apply/H0.
       eapply iffP. apply/andP. case. move=> /andP [] /eqP -> /H -> /H0 -> //=. case=>/eqP -> /H -> /H0 -> //=.
Qed.

HB.instance Definition _ := hasDecEq.Build tm eq_tmP.

Lemma eq_tmE : eq_tm = eq_op. Proof. by []. Qed.

(********************************************************** WF **********************************************************)

Fixpoint size_tm (t : tm): nat :=
  match t with
  | tm_sort s => 1
  | tm_bvar m => 1
  | x ^^ t    => 1 + size_tm t
  | tm_abs b s t u => 1 + size_tm t + size_tm u
  | tm_app s t u   => 1 + size_tm t + size_tm u
  end.

Theorem well_founded_size_tm  : well_founded (ltof tm size_tm). exact: well_founded_ltof. Qed.

Definition wf_tm_ind : forall P : tm -> Prop, (forall x : tm, (forall y : tm, ltof tm size_tm y x -> P y) -> P x) -> forall a : tm, P a :=
  well_founded_ind well_founded_size_tm.

Definition wf_tm_rect : forall P : tm -> Type, (forall x : tm, (forall y : tm, ltof tm size_tm y x -> P y) -> P x) -> forall a : tm, P a :=
  @Fix _ _ (well_founded_ltof _ size_tm).

(********************************************************** OC **********************************************************)

Local Hint Unfold open close : core.

Section OPEN.
  Context {A : Type}.
  Variable F : A -> tm.

  Fixpoint open_tm (i : nat) (v : A) (t : tm) : tm :=
    match t with
    | tm_sort s      => tm_sort s
    | ♭_n            => if n == i then F v else ♭_n
    | x ^^ A         => x ^^ A
    | t $_s u        => (open_tm i v t) $_s (open_tm i v u)
    | tm_abs b s t u => tm_abs b s (open_tm i v t) (open_tm i.+1 v u)
    end.
End OPEN.

Notation open_tm_fvar := (open_tm fvar_as_tm).
Notation open_tm_tm   := (open_tm (fun x => x)).

Notation "M ⟨ k ↜≔ N ⟩" := (open_tm_tm k N M) (at level 10, left associativity) : lp_scope.
Notation "M ⟨   ↜≔ N ⟩" := (open_tm_tm 0 N M) (at level 10, left associativity) : lp_scope.

Fixpoint close_tm (i : nat) (v : fvar) (t : tm) : tm :=
  match t with
  | tm_sort s      => tm_sort s
  | ♭_n            => ♭_n
  | x ^^ A         => if (fvar_as_tm v) == (x ^^ A) then ♭_i else x ^^ A
  | t $_s u        => (close_tm i v t) $_s (close_tm i v u)
  | tm_abs b s t u => tm_abs b s (close_tm i v t) (close_tm i.+1 v u)
  end.

Lemma open_fvar_idempotent :
  (forall X i a b, open_tm_fvar i a (open_tm_fvar i b X) = open_tm_fvar i b X).
  elim=> //=; obvious; repeat open_solve.
Qed.

Lemma close_idempotent :
  (forall X i j a, close_tm i a (close_tm j a X) = close_tm j a X).
  intros. subst. reverts. elim=> //=; obvious; repeat open_solve.
Qed.

Lemma open_fvar_close_is_close :
  (forall X i a, close_tm i a (open_tm_fvar i a X) = close_tm i a X).
  elim=> //=; obvious; repeat open_solve.
Qed.

Lemma close_open_is_open :
  (forall X i a, open_tm_fvar i a (close_tm i a X) = open_tm_fvar i a X).
  elim=> //=; obvious; repeat open_solve.
Qed.

Lemma open_fvar_comm :
  (forall X i j a b, i <> j -> open_tm_fvar i a (open_tm_fvar j b X) = open_tm_fvar j b (open_tm_fvar i a X)).
  elim=> //=; obvious; repeat open_solve; crw; try crw; trivial; lia.
Qed.

Lemma close_comm :
  (forall X i j a b, a <> b -> close_tm i a (close_tm j b X) = close_tm j b (close_tm i a X)).
  elim=> //=; obvious; repeat open_solve; try crw; try crw; by cnstr_injective_.
Qed.

Lemma close_open_comm :
  (forall X i j a b, i <> j -> a <> b -> open_tm_fvar i a (close_tm j b X) = close_tm j b (open_tm_fvar i a X)).
  elim=> //=; obvious; repeat open_solve; try crw; try crw; by cnstr_injective_ + immediate.
Qed.

Lemma open_fvar_double_perm :
  (forall X i j a b, open_tm_fvar i b (close_tm i a (open_tm_fvar j b X)) = open_tm_fvar j b (close_tm j a (open_tm_fvar i a X))).
  elim=> //=; obvious; repeat open_solve.
Qed.

Lemma close_double_perm :
  (forall X i j a b, close_tm j a (open_tm_fvar i a (close_tm j b X)) = close_tm j b (open_tm_fvar i b (close_tm i a X))).
  elim=> //=; obvious; repeat open_solve.
Qed.

HB.instance Definition _ :=
  (isOC.Build fvar tm
         (open_fvar_idempotent)
         (close_idempotent)
         (open_fvar_close_is_close)
         (close_open_is_open)
         (open_fvar_comm)
         (close_comm)
         (close_open_comm)
         (open_fvar_double_perm)
         (close_double_perm)).

Lemma open_fvar_inj : (forall (X Y : tm) n x, x ♯ X -> x ♯ Y -> X ⟨ n ↜ x ⟩ = Y ⟨ n ↜ x ⟩ -> X = Y).
   intros; eapply freshness_open_injective; eauto.
Qed.

(********************************************************** FV **********************************************************)

Section FV.
  Variable (g : fvar -> fin fvar -> fin fvar).

  Fixpoint fv_tm_ (f : fvar -> fin fvar -> fin fvar) (t : tm) : fin fvar :=
    match t with
    | tm_sort _ | ♭__ => {}
    | tm_fvar t v     => f (annotated_box v) (fv_tm_ g t)
    | t $_s u         => (fv_tm_ f t) ∪ (fv_tm_ f u)
    | tm_abs s b t u  => (fv_tm_ f t) ∪ (fv_tm_ f u)
    end.
End FV.

Notation fv_tm   t := (@fv_tm_ (fun x y => {{ x }} ∪ y) (fun x _ => {{ x }}    ) t).
Notation hfv_tm  t := (@fv_tm_ (fun x y => {{ x }} ∪ y) (fun x y => {{ x }} ∪ y) t).
Notation hfvt_tm t := (@fv_tm_ (fun x y => {{ x }} ∪ y) (fun _ y =>           y) t).

Lemma fv_sub_hfv : forall (x : tm), fv_tm x ⊆ hfv_tm x.
  autounfold; elim=> //=; obvious using @fin_in.
Qed.

Lemma hfvt_sub_hfv : forall (x : tm), hfvt_tm x ⊆ hfv_tm x.
  autounfold; elim=> //=; obvious using @fin_in.
Qed.

Lemma fv_hfv_sub_fv_hfvt : forall (x : tm), hfv_tm x ⊆ (fv_tm x ∪ hfvt_tm x).
  autounfold; elim=> //= *; inst; simplify using @fin_in; eauto; inst; simplify using @fin_in; eauto.
Qed.

Lemma fv_hfvt_equiv_hfv : forall (x : tm),  (fv_tm x ∪ hfvt_tm x) ⇔ hfv_tm x.
  intuition; try apply fv_hfv_sub_fv_hfvt; move=> ? ?; simplify using @fin_in; by [ apply fv_sub_hfv | apply hfvt_sub_hfv ].
Qed.

Lemma annotation_lt : forall t u x, (mk_fvar x u) ∈  hfv_tm t -> size_tm u < size_tm t.
  elim=> //= t IH A x *; inst; try lia; simplify using @fin_in; inst; try lia; simplify using @fin_in; open_solve.
Qed.

Lemma annotation_noncyclic_hfv : forall t x, (mk_fvar x t) ∉ hfv_tm t.
  move=> A x ?. apply/negP /negbT /ltnn. apply/negPn. eapply annotation_lt; eauto.
Qed.

Lemma annotation_noncyclic_fv : forall t x, (mk_fvar x t) ∉ fv_tm t.
  by move=> A x /fv_sub_hfv /annotation_noncyclic_hfv.
Qed.

Lemma annotation_noncyclic_hfvt : forall t x, (mk_fvar x t) ∉ hfvt_tm t.
  by move=> A x /hfvt_sub_hfv /annotation_noncyclic_hfv.
Qed.

Local Hint Resolve annotation_noncyclic_hfv annotation_noncyclic_fv annotation_noncyclic_hfvt : core.

Ltac gather_fvars :=
  let A := gather_fin_with (fun x : fin fvar => x) in
  let B := gather_fin_with (fun x : tm  => fv_tm x) in
  let C := gather_fin_with (fun x : tm  => hfvt_tm x) in
  constr:(A ∪ B ∪ C).

Ltac generate_fvar x A :=
  let Z := gather_fvars in
  let P := fresh "P" in
  move: (choose_annotated_unfinite A Z) => [x P];
  repeat split_not_in_union.

Notation  is_fresh_tm   a X := (~~ (a ∈? fv_tm X)).
Notation  is_hfresh_tm  a X := (~~ (a ∈? hfv_tm X)).
Notation  is_htfresh_tm a X := (~~ (a ∈? hfvt_tm X)).

Lemma hfvt_ignores_open : forall t x, x ∉ hfvt_tm t -> forall n, x ∉ hfvt_tm (t ⟨ n ↜ x ⟩).
  autounfold; elim=> //= *; repeat open_solve; first (eapply annotation_noncyclic_hfv; eauto); simplify using @fin_in; eauto.
Qed.

Lemma open_ignores_hfvt : forall t x n, x ∉ hfvt_tm (t ⟨ n ↜ x ⟩) -> x ∉ hfvt_tm t.
  autounfold; elim=> //= *; repeat open_solve;  simplify using @fin_in; eauto.
Qed.

Lemma freshness_implies_is_fresh  : forall (x : tm)  a, forall n, x ⟨ n ↝ a ⟩ = x -> (is_fresh_tm a x).
  autounfold. simpl in *; elim=> //= *; repeat simplify;
  first ((repeat open_solve)=> ?; apply/eqP=> ?; repeat simplify; eauto);
  apply/orP => * []; apply/negP; eauto.
Qed.

Lemma is_fresh_implies_freshness  : forall (x : tm) a n, (is_fresh_tm a x) -> x ⟨ n ↝ a ⟩ = x.
  autounfold.
  elim; obvious; revert_top;
  first [ move/eqP; repeat destruct_fvar; rewrite /fvar_as_tm //; case_eqp
        | move/orP ]; obvious; f_equal; obvious.
Qed.

Lemma freshness_iff_is_fresh  : forall (x : tm)  a, (a ♯ x) <-> (is_fresh_tm a x).
  intuition; first [ eapply freshness_implies_is_fresh | eapply is_fresh_implies_freshness ]; eauto.
Qed.

Lemma freshnessP : forall (x : tm)  a, reflect (a ♯ x) (is_fresh_tm  a x).
  intros; apply Bool.iff_reflect; apply freshness_iff_is_fresh.
Qed.

Lemma in_fv_implies_freshness : forall (x : tm)  {V} (f : V -> fvar), supports f (fv_tm x) x.
  rewrite/supports. by elim=> *; apply/freshnessP; apply/fin_inP.
Qed.

Lemma freshness_implies_in_fv : forall (x : tm)  {V} f (a : V), (f a ♯ x) -> (f a) ∉ (fv_tm x).
  elim=> *; apply/fin_inP; apply/freshnessP; eauto; unfold freshness in *; by simplify.
Qed.

(********************************************************** LC **********************************************************)

Fixpoint lc_tm (m : nat) (t : tm) : bool :=
  match t with
  | tm_sort _  | tm_fvar _ _ => true
  | ♭_n            => n < m
  | t $__ u        => (lc_tm m t) && (lc_tm m u)
  | tm_abs _ _ t u => (lc_tm m t) && (lc_tm m.+1 u)
 end.

Fixpoint mi_tm (t : tm) : nat :=
  match t with
  | tm_sort _ | tm_fvar _ _ => 0
  | ♭_n      => n.+1
  | t $_s u  => maxn (mi_tm t) (mi_tm u)
  | tm_abs _ _ t u => maxn (mi_tm t) (mi_tm u).-1
 end.

Lemma local_closedness_implies_lc :  forall (x : tm)  (i : nat), (i ≻ x) -> (lc_tm  i x).
  autounfold; elim=> //=; intros; intros; try (apply/andP; split);
    first [ (apply/(@contra_ltn 0 i.+1) => *; eauto; inst; simpl_eq; simplify; immediate)
          | use_hypothesis; move=> j ?; try (given* (0 < j) by lia; given* (i <= j.-1) by lia; bind* j.-1);
            inst; repeat simplify; obvious ];
  do 2 revert_top; rewrite prednK; eauto.
Qed.

Lemma lc_implies_local_closedness :  forall (x : tm)  (i : nat), (lc_tm i x) -> (i ≻ x).
  autounfold; elim=> //=; obvious; exists (choose_annotated_box (♭_0) {});
  given* (i.+1 <= j.+1) by lia; bind* (i.+1); bind* (j.+1) => //=;
  by first [ case_eqp; immediate; lia | destruct_fvar |   move: H1=> /andP [*]; inst; repeat simplify; move=> *; f_equal; eapply elim_open_renaming; eauto ].
Qed.

Lemma local_closedness_iff_lc : forall (x : tm) (i : nat), (lc_tm i x) <-> (i ≻ x).
  intuition; by first [ apply local_closedness_implies_lc | apply lc_implies_local_closedness ].
Qed.

Lemma local_closednessP : forall (x : tm) (i : nat), reflect (i ≻ x) (lc_tm i x).
  intros; apply/equivP; [ apply idP | apply local_closedness_iff_lc ].
Qed.

Lemma local_closedness_from_mi : forall (x : tm), mi_tm x ≻ x.
  move=> x. apply/local_closednessP. elim: x=> //=; intros; apply/andP; split;
  move: H0 H=> /local_closednessP ? /local_closednessP ?;
  apply/local_closednessP; autounfold in *=> j;
  first [ rewrite geq_max | rewrite gtn_max ]=> /andP [*];
                                               try given* ((mi_tm t0) <= j) by lia;
                                               inst; done.
Qed.

Lemma local_closedness_existsT : forall (x : tm), { i : nat | i ≻ x }.
  econstructor. eapply local_closedness_from_mi.
Qed.

HB.instance Definition _ :=
  (isLN.Build fvar tm local_closednessP freshnessP in_fv_implies_freshness local_closedness_existsT).


(********************************************************** SUB **********************************************************)

Section SUBST.
  Variable (f : V -> tm -> tm -> tm).

  Fixpoint subst_tm_ (t : tm) (v : fvar) (X : tm) {struct t} : tm :=
    match t with
    | tm_sort s => tm_sort s
    | ♭_n    => ♭_n
    | x ^^ t =>
        if (mk_fvar x t) == v
        then X
        else f x t (subst_tm_ t v X)
    | t $_s u  => (subst_tm_ t v X) $_s (subst_tm_ u v X)
    | tm_abs s b t u => tm_abs s b (subst_tm_ t v X) (subst_tm_ u v X)
    end.
End SUBST.

Notation  subst_tm  M x X := (subst_tm_ (fun y A _ => y ^^ A) M x X).
Notation  hsubst_tm M x X := (subst_tm_ (fun y _ A => y ^^ A) M x X).

Notation "M [s|  x ≔  X ]" := (subst_tm  M x X) (at level 5, left associativity) : lp_scope.
Notation "M [h| x ≔  X ]" := (hsubst_tm M x X) (at level 5, left associativity) : lp_scope.

Notation "M ⟨ k ↜ x ≔ N ⟩" := (M ⟨ k ↜ x ⟩ [s| x ≔ N ]) (at level 10, left associativity) : lp_scope.
Notation "M ⟨   ↜ x ≔ N ⟩" := (M ⟨ 0 ↜ x ⟩ [s| x ≔ N ]) (at level 10, left associativity) : lp_scope.

Lemma is_fresh_implies_elim_subst : forall t x, x ∉ fv_tm t -> forall u, t [s| x ≔ u ] = t.
  autounfold. elim=> //= *; obvious; first repeat open_solve; crush.
Qed.

Lemma not_hfv_implies_elim_hsubst : forall t x, x ∉ hfv_tm t -> forall u, t [h| x ≔ u ] = t.
  autounfold. elim=> //= *; first repeat open_solve; crush.
Qed.

Lemma freshness_implies_elim_subst : forall t x, x ♯ t -> forall u, t [s| x ≔ u ] = t.
  move=> t x; by move/freshnessP /fin_inP /is_fresh_implies_elim_subst.
Qed.

Lemma subst_comm : forall t u L x y, x ♯ L -> x <> y -> t [s| x ≔  u ] [s| y ≔  L ] = t [s| y ≔ L ] [s| x ≔  u [s| y ≔ L ] ].
  elim=> //= *; by [ repeat open_solve; rewrite freshness_implies_elim_subst | f_equal; eauto ].
Qed.

Lemma open_tm_is_open_subst : forall x t u k, x ♯ t -> t ⟨ k ↜≔ u ⟩ = t ⟨ k ↜ x ≔  u ⟩.
  autounfold=> x. elim=> //= *; first repeat open_solve; first (repeat open_solve; obvious); crw; try crw; obvious; eapply elim_close_any; eauto.
Qed.

Lemma local_closedness_open_tm : forall t n, n ≻ t -> forall u, t ⟨ n ↜≔ u  ⟩ = t.
  intros; generate_fvar x u.
  unshelve erewrite open_tm_is_open_subst. exact (mk_fvar x u).
  rewrite freshness_implies_elim_subst; rewrite (local_closedness_elim_open _ H); eauto.
  apply in_fv_implies_freshness; eauto. apply in_fv_implies_freshness; eauto.
Qed.

Lemma hsubst_to_subst : forall t x, x ∉ hfvt_tm t -> forall u, t [h| x ≔  u ] = t [s| x ≔  u ].
  elim; obvious; first (repeat open_solve; by rewrite (not_hfv_implies_elim_hsubst)); f_equal; eauto.
Qed.

Lemma open_hsubst_is_hsubst_open : forall t : tm, forall A B u n x y, n ≻ u -> x <> y ->  t ⟨ n ↜ mk_fvar x A ⟩ [h| mk_fvar y B ≔  u] = t [h| mk_fvar y B ≔  u] ⟨ n ↜ mk_fvar x (A [h| mk_fvar y B ≔ u]) ⟩.
  autounfold. elim=> //=; intros; [ repeat open_solve; obvious | repeat open_solve; obvious | .. ];
  first (symmetry; eapply local_closedness_elim_open; eauto);
  crw; eauto; try crw; eauto; given (n <= n.+1) => *; eapply local_closedness_weaken; eauto.
  Unshelve. all: eapply choose_annotated_box; eauto.
Qed.

Lemma open_tm_hsubst_is_hsubst_open_tm : forall t : tm, forall u L n x, n ≻ L -> t ⟨ n ↜≔  u ⟩ [h| x ≔  L ] =  t [h| x ≔  L ] ⟨ n ↜≔  u [h| x ≔ L ] ⟩.
  elim; crush; repeat open_solve; symmetry; by eapply local_closedness_open_tm.
Qed.

Lemma subst_fvar_is_close_open : forall t x (y : fvar) n, n ≻ t -> t [s| x ≔ y ] = t ⟨ n ↝ x ⟩ ⟨ n ↜ y ⟩.
  autounfold; elim=> //=; intros.
  - open_solve. given* (n0 <= n0) by lia. inst. simplify. simpl_eq. immediate.
  - destruct a0. case_eqp on  (mk_fvar s a) x. rewrite eq_refl. simpl. rewrite eq_refl. done.
                                               erewrite ifN_eqC; eauto. apply/eqP. destruct x.
                                               by case.
  - crw. crw. done. intros. inst. simplify. simplify. eauto. intros. bind j.-1 as j'. given (n <= j') by lia. move/(H1 j')=> [[? ? []]]. subst. rewrite prednK; try lia. eauto.
  - crush.
Qed.

(* Lemma rename_is_subst_fvar : forall t (x y : fvar), t [s| x ≔ y ] = t ⟨ x ↦ y ⟩. *)
(*   move=> t; bind (local_closedness_exists t)=> [[i p] ?] *; erewrite rename_unfold; try eapply subst_fvar_is_close_open; eauto. *)
(* Qed. *)

(********************************************************** RED **********************************************************)

Inductive step : tm -> tm -> Type :=
  | step_abs_l : forall b s A A' B , step A A' -> step (tm_abs b s A B) (tm_abs b s A' B)
  | step_abs_r : forall b s A B  B', step B B' -> step (tm_abs b s A B) (tm_abs b s A  B')
  | step_app_l : forall   s A A' B , step A A' -> step (tm_app   s A B) (tm_app   s A' B)
  | step_app_r : forall   s A B  B', step B B' -> step (tm_app   s A B) (tm_app   s A  B')
  | step_step  : forall A t u s, step (tm_app s (tm_abs binder_lam s A t) u) (t ⟨ ↜≔ u ⟩)
.

Inductive multistep : tm -> tm -> Type :=
  | multistep_refl  : forall t, multistep t t
  | multistep_step  : forall t u v, step t u -> multistep u v -> multistep t v
.

Local Hint Constructors step       : core.
Local Hint Constructors multistep  : core.

Notation "A →_β B" := (@step       A B)%type (at level 80) : lp_scope.
Notation "A ↠_β B" := (@multistep  A B)%type (at level 80) : lp_scope.

Lemma  step_subst  : forall A B, A →_β B -> forall x C u, 0 ≻ u -> (A [h|mk_fvar x C ≔ u]) →_β (B [h|mk_fvar x C ≔ u]).
  move=> A B. elim=> //= *; try rewrite open_tm_hsubst_is_hsubst_open_tm; econstructor; eauto.
  Unshelve. all: eauto; apply choose_annotated_box; eauto.
Qed.

Lemma multistep_subst : forall A B, A ↠_β B -> forall x C u, 0 ≻ u -> A [h|mk_fvar x C ≔ u] ↠_β B [h|mk_fvar x C ≔ u].
  move=> A B. elim=> //=; intros; eauto using step_subst.
Qed.

(**************************************************************************************************)
(**************************************************************************************************)
(******************************************* TYPE SYSTEM ******************************************)
(**************************************************************************************************)
(**************************************************************************************************)

Notation "'ℵ_' x ⦂ A , P" := ({ ℵ₁ : fin fvar & forall (y : V), (annotated_box_unfinite A y) ∉ ℵ₁ -> (fun x => P) (annotated_box_unfinite A y) }) (at level 200, x name, A at level 200, right associativity) : lp_scope.
Reserved Notation "⊢ t ⦂ A"     (at level 80, t, A at level 30, no associativity).

Inductive tc : tm -> tm -> Type :=
  | tc_ax  : ⊢ ⋆ ⦂ □
  | tc_var : forall s x A, ⊢ A ⦂ tm_sort s -> ⊢ x ^^ A ⦂ A
  | tc_pi_  : forall s A B, ⊢ A ⦂ ⋆ -> forall {ℵ₁}, (forall x, mk_fvar x A ∉ ℵ₁ -> ⊢ B ⟨↜ mk_fvar x A⟩ ⦂ tm_sort s) -> ⊢ tm_abs binder_pi s A B ⦂ tm_sort s
  | tc_lam_ : forall s t A B, forall {ℵ₁}, (forall x, mk_fvar x A ∉ ℵ₁ -> ⊢ t ⟨↜ mk_fvar x A⟩ ⦂ B ⟨↜ mk_fvar x A⟩) -> ⊢ tm_abs binder_pi s A B ⦂ tm_sort s -> ⊢ tm_abs binder_lam s A t ⦂ tm_abs binder_pi s A B
  | tc_app : forall s t u A B, ⊢ t ⦂ tm_abs binder_pi s A B -> ⊢ u ⦂ A -> ⊢ tm_app s t u ⦂ B ⟨↜≔ u⟩
  | tc_conv : forall s t A B, ⊢ t ⦂ A -> ⊢ B ⦂ tm_sort s -> (A ↠_β B) + (B ↠_β A) -> ⊢ t ⦂ B
where "⊢ t ⦂ A"     := (@tc t A) : lp_scope.

Definition tc_pi : forall s A B, ⊢ A ⦂ ⋆ -> (ℵ_ x ⦂ A, ⊢ B ⟨↜ x⟩ ⦂ tm_sort s) -> ⊢ tm_abs binder_pi s A B ⦂ tm_sort s.
  unfold Cofinite=> *; simplify; econstructor; eauto.
Defined.

Definition tc_lam : forall s t A B, (ℵ_ x ⦂ A, ⊢ t ⟨↜ x⟩ ⦂ B ⟨↜ x⟩) -> ⊢ tm_abs binder_pi s A B ⦂ tm_sort s -> ⊢ tm_abs binder_lam s A t ⦂ tm_abs binder_pi s A B.
  unfold Cofinite=> *; simplify; econstructor; eauto.
Defined.

Definition tc_constructor := (@tc_conv, @tc_ax, @tc_var, @tc_pi, @tc_lam, @tc_app).

Hint Resolve tc_ax tc_var tc_pi tc_lam tc_app tc_conv : core.

(********************************************************** FACTS **********************************************************)

Lemma lc_incremented_by_open (a : fvar) : forall (x : tm)  i,  lc_tm i (x ⟨ i ↜ a ⟩) -> lc_tm i.+1 x.
  autounfold. elim=> //= *; first open_solve; apply/andP; revert_top=> /andP; case=> *; split; eauto.
Qed.

Lemma local_closedness_incremented_by_open i (a : fvar) : forall (x : tm),  i ≻ x ⟨ i ↜ a ⟩ -> i.+1 ≻ x.
  move=> ?; move/local_closedness_implies_lc;
  move=> *; apply lc_implies_local_closedness; eapply lc_incremented_by_open; eauto.
Qed.

Theorem tc_implies_local_closedness {t A} : ⊢ t ⦂ A -> 0 ≻ t.
  elim=> /= *; apply lc_implies_local_closedness; try apply/andP; intuition; apply local_closedness_implies_lc; eauto.
  eapply local_closedness_incremented_by_open; use_hypothesis; eapply unfinite_annotated_box.
  revert_top; move/local_closednessP=> /= /andP [] /local_closednessP ? /local_closednessP ?; eauto.
  eapply local_closedness_incremented_by_open; use_hypothesis; eapply unfinite_annotated_box.
Qed.

Local Hint Resolve tc_implies_local_closedness : core.

Theorem tc_hsubstitution : forall t A, ⊢ t ⦂ A -> forall u B, ⊢ u ⦂ B -> forall x, ⊢ t [h| mk_fvar x B ≔ u  ] ⦂ A [h| mk_fvar x B ≔ u ].
  move=> t A.
  elim=> //=; intros; eauto;
        first (open_solve; simplify; rewrite (not_hfv_implies_elim_hsubst); eauto);
        last (simplify_with sum; eapply tc_constructor; eauto; by (left + right); eauto using multistep_subst);
        try (rewrite open_tm_hsubst_is_hsubst_open_tm; eauto);
        eapply tc_constructor; eauto;
        exists (fin_map (annotated_box_rebuild A0 [h|mk_fvar x B0 ≔ u]) (ℵ₁ ∪ {{mk_fvar x A0}}));
        move=> y *; repeat (rewrite -open_hsubst_is_hsubst_open); eauto;
        try (use_hypothesis; eauto);
        try (eapply (fin_not_in_map (annotated_box_rebuild (_ [h| _ ≔ _])))); obvious.
  Unshelve. all: eauto; apply choose_annotated_box; eauto.
Qed.

Theorem tc_substitution : forall t A, ⊢ t ⦂ A -> forall u B, ⊢ u ⦂ B -> forall x, mk_fvar x B ∉ hfvt_tm t -> mk_fvar x B ∉ hfvt_tm A -> ⊢ t [s| mk_fvar x B ≔ u  ] ⦂ A [s| mk_fvar x B ≔ u ].
  move=> *. by do 2 (rewrite -hsubst_to_subst //=); apply tc_hsubstitution.
Qed.

Lemma tc_cofinite_open_implies_open_tm : forall t u A B, (ℵ_ x ⦂ B, ⊢ t ⟨ ↜ x ⟩ ⦂ A ⟨ ↜ x ⟩) -> ⊢ u ⦂ B -> ⊢ t ⟨  ↜≔ u ⟩ ⦂ A ⟨  ↜≔ u ⟩.
  intros. simplify.
  generate_fvar v B.
  rewrite (open_tm_is_open_subst (x := mk_fvar v B)).
  rewrite (open_tm_is_open_subst (x := mk_fvar v B)).
  inst; eapply tc_substitution; eauto using hfvt_ignores_open.
  by apply in_fv_implies_freshness. by apply in_fv_implies_freshness.
Qed.

Lemma tc_pi_strip {s A B R} : ⊢ Π[s] A, B ⦂ R -> ⊢ A ⦂ ⋆ * (ℵ_ x ⦂ A, ⊢ B ⟨↜ x⟩ ⦂ tm_sort s).
  move=> H. dependent induction H=> //=;
  last (bind* (IHtc1 s A B ltac:(eauto)) noeqn; repeat simplify_with prod);
                                  repeat split; eauto.
Qed.

Theorem tc_correctness : forall t A, ⊢ t ⦂ A -> { s : sort & (A = tm_sort s) + (⊢ A ⦂ tm_sort s) }%type.
  move=> t A; elim=> //=; obvious.
  bind* (tc_pi_strip b) noeqn; repeat simplify_with prod.
  exists s. right. fold ((tm_sort s) ⟨ ↜≔ u ⟩). eapply tc_cofinite_open_implies_open_tm; eauto.
  bind* (tc_pi_strip b0) noeqn; repeat simplify_with prod.
  exists s. right. fold ((tm_sort s) ⟨ ↜≔ u ⟩). eapply tc_cofinite_open_implies_open_tm; eauto.
Qed.



