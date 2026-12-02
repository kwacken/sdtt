Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

From Coq Require Import Program.Equality Wf_nat.
From mathcomp Require Import ssreflect fintype ssrbool ssrnat ssrfun eqtype zify seq choice.
From HB Require Import structures.
From Equations Require Import Equations.

Require Import Generic Finite Unfinite LocallyNameless.
Require Import LambdaPi.

Declare Scope ln_scope.
Delimit Scope ln_scope with ln.
Open Scope ln_scope.

Definition V := LambdaPi.V.

(********************************************************** TM **********************************************************)

Definition lvl := nat.

Inductive sort : Type :=
  | sort_type : lvl -> sort
  | sort_kind : lvl -> sort
.


Inductive tm : Type :=
  | tm_sort : sort -> tm
  | tm_bvar : nat -> lvl -> tm
  | tm_fvar : lvl -> forall (a : tm), Annotated V a -> tm
  | tm_abs  : binder -> sort -> tm -> tm -> tm
  | tm_app  : sort -> tm -> tm -> tm
.

Notation tm_at := (tm * lvl)%type.
Notation "A ＠ i" := (@pair tm lvl A i) (at level 8) : ln_scope.

Notation "'⋆ₛ_'  i"    := (@sort_type i)   (at level 8, i at level 1) : ln_scope.
Notation "'⋆_' i"      := (@tm_sort ⋆ₛ_i)  (at level 8, i at level 1) : ln_scope.
Notation "'□ₛ_' i"    := (@sort_kind i)   (at level 8, i at level 1) : ln_scope.
Notation "'□_' i"     := (@tm_sort □ₛ_i) (at level 8, i at level 1) : ln_scope.
Notation "'♭_' m n"    := (@tm_bvar m n)   (at level 8, m at level 1) : ln_scope.
Notation "x '^^_' i a" := (@tm_fvar i _ (annotated_unfinite a x)) (at level 10, i at level 1) : ln_scope.
Notation "A $_ r B"    := (@tm_app r A B)                    (at level 15, r at level 1, left associativity, format "A  $_ r  B") : ln_scope.
Notation "'Π⋆_' i A , B"   := (@tm_abs binder_pi  ⋆ₛ_i A B)  (at level 20, i at level 1, A at level 200, right associativity) : ln_scope.
Notation "'Π□_' i A , B"  := (@tm_abs binder_pi  □ₛ_i A B) (at level 20, i at level 1, A at level 200, right associativity) : ln_scope.
Notation "'λ⋆_' i A , B"   := (@tm_abs binder_lam ⋆ₛ_i A B)  (at level 20, i at level 1, A at level 200, right associativity) : ln_scope.
Notation "'λ□_' i A , B"  := (@tm_abs binder_lam □ₛ_i A B) (at level 20, i at level 1, A at level 200, right associativity) : ln_scope.
Notation "'Π' [ s ] A , B" := (@tm_abs binder_pi  s A B) (at level 20, A at level 200, right associativity) : ln_scope.
Notation "'λ' [ s ] A , B" := (@tm_abs binder_lam s A B) (at level 20, A at level 200, right associativity) : ln_scope.

(********************************************************** FV **********************************************************)

Notation free_var a  := (@Annotated V tm a).
Notation fvar        := (@Annotated_box V tm).
Notation mk_fvar v a := (annotated_box_unfinite a v).

Definition free_var_as_tm (ℓ : lvl) {a} (v : free_var a) : tm := tm_fvar ℓ v.
Definition fvar_as_tm     (ℓ : lvl)     (v : fvar)       : tm := tm_fvar ℓ (annotated_unbox v).

Coercion fvar_as_tm : fvar >-> tm.

Ltac destruct_fvar :=
  match goal with
  | [ H : fvar |- _ ] => let x := fresh "x" in
                        let P := fresh "H" in
                        destruct H as [z P]; destruct P
  | [ H : free_var ?E  |- _ ] => destruct H
  end.

Ltac open_solve := simpl in *; (simpl_cmp || destruct_fvar); remove_trivial_eq; immediate.

(********************************************************** EQ **********************************************************)

Definition eq_sort a b : bool :=
  match a, b with
  | sort_type i, sort_type j => i == j
  | sort_kind i, sort_kind j => i == j
  | _, _ => false
  end.

Lemma eq_sortP : Equality.axiom eq_sort.
Proof. case=> ?; case=> //= *; try case_eqp; econstructor; immediate. Qed.

HB.instance Definition _ := hasDecEq.Build sort eq_sortP.

Lemma eq_sortE : eq_sort = eq_op. Proof. by []. Qed.

Fixpoint eq_tm a b : bool :=
  match a, b with
  | tm_sort s1, tm_sort s2 => s1 == s2
  | tm_bvar m i, tm_bvar n j => (m == n) && (i == j)
  | x ^^_i t, y ^^_j u => (i == j) && (x == y) && eq_tm t u
  | tm_abs b s t u, tm_abs d r v w => (b == d) && (s == r) && eq_tm t v && eq_tm u w
  | tm_app s t u, tm_app r v w => (s == r) && eq_tm t v && eq_tm u w
  | _, _ => false
  end.

Lemma eq_tmP : Equality.axiom eq_tm.
Proof. elim; intros; repeat destruct_fvar; destruct y; try constructor; immediate; repeat destruct_fvar.
       case_eqp; constructor; immediate.
       eapply iffP. apply/andP. by move=> [] /eqP -> /eqP ->. by move=> [] /eqP ? /eqP.
       eapply iffP. apply/andP. case. move=> /(andPP eqP eqP) [] -> -> /H -> //=. case; subst_top_all. split. by apply/(andPP eqP eqP). by apply/H.
       eapply iffP. apply/andP. move=> [] /andP [] /andP [] /eqP -> /eqP -> /H -> /H0 ->. done.
       case; subst_top_all. split. apply/andP. split. apply/andP. split. by apply/eqP. by apply/eqP. by apply/H. by apply/H0.
       eapply iffP. apply/andP. case. move=> /andP [] /eqP -> /H -> /H0 -> //=. case=>/eqP -> /H -> /H0 -> //=.
Qed.

HB.instance Definition _ := hasDecEq.Build tm eq_tmP.

Lemma eq_tmE : eq_tm = eq_op. Proof. by []. Qed.

(********************************************************** WF **********************************************************)

Fixpoint size_tm (t : tm): nat :=
  match t with
  | tm_sort _      => 1
  | tm_bvar _ _    => 1
  | @tm_fvar _ t _ => 1 + size_tm t
  | tm_abs _ _ t u => 1 + size_tm t + size_tm u
  | tm_app _ t u   => 1 + size_tm t + size_tm u
  end.

Theorem well_founded_size_tm  : well_founded (ltof tm size_tm). exact: well_founded_ltof. Qed.

Definition wf_tm_ind : forall P : tm -> Prop, (forall x : tm, (forall y : tm, ltof tm size_tm y x -> P y) -> P x) -> forall a : tm, P a :=
  well_founded_ind well_founded_size_tm.

Definition wf_tm_rect : forall P : tm -> Type, (forall x : tm, (forall y : tm, ltof tm size_tm y x -> P y) -> P x) -> forall a : tm, P a :=
  @Fix _ _ (well_founded_ltof _ size_tm).

(********************************************************** ⇑/⇓ **********************************************************)

Inductive wf : tm -> lvl -> Type :=
  | wf_type : forall ℓ,   wf ⋆_ℓ ℓ
  | wf_kind : forall ℓ,   wf □_ℓ ℓ
  | wf_bvar : forall ℓ m, wf (♭_m ℓ) ℓ
  | wf_fvar : forall ℓ t x, wf t 0 -> wf (x ^^_ℓ t) ℓ
  | wf_abs_type  : forall ℓ b t u, wf t ℓ    -> wf u ℓ -> wf (tm_abs b (⋆ₛ_ℓ) t u) ℓ
  | wf_abs_kind  : forall ℓ b t u, wf t ℓ.+1 -> wf u ℓ -> wf (tm_abs b (□ₛ_ℓ) t u) ℓ

  | wf_app_type  : forall ℓ t u, wf t ℓ -> wf u ℓ    -> wf (t $_(⋆ₛ_ℓ)  u) ℓ
  | wf_app_kind  : forall ℓ t u, wf t ℓ -> wf u ℓ.+1 -> wf (t $_(□ₛ_ℓ) u) ℓ
.

Fixpoint lift_tm (n : nat) (t : tm): tm :=
  match t with
  | tm_sort s  => tm_sort (match s with
                          | ⋆ₛ_ℓ  => ⋆ₛ_(ℓ + n)
                          | □ₛ_ℓ => □ₛ_(ℓ + n)
                          end)
  | ♭_m ℓ     => ♭_m (ℓ + n)
  | tm_fvar ℓ _ x  => tm_fvar (ℓ + n) x

  | tm_abs b ⋆ₛ_ℓ  t u => tm_abs b ⋆ₛ_(ℓ + n) (lift_tm n t) (lift_tm n u)
  | tm_abs b □ₛ_ℓ t u => tm_abs b □ₛ_(ℓ + n) (lift_tm n t) (lift_tm n u)

  | t $_(⋆ₛ_ℓ)  u => (lift_tm n t) $_(⋆ₛ_(ℓ + n)) (lift_tm n u)
  | t $_(□ₛ_ℓ) u => (lift_tm n t) $_(□ₛ_(ℓ + n)) (lift_tm n u)
  end.

Fixpoint lower_tm (n : nat) (t : tm): tm :=
  match t with
  | tm_sort s  => tm_sort (match s with
                          | ⋆ₛ_ℓ  => ⋆ₛ_(ℓ - n)
                          | □ₛ_ℓ => □ₛ_(ℓ - n)
                          end)
  | ♭_m ℓ     => ♭_m (ℓ - n)
  | tm_fvar ℓ _ x  => tm_fvar (ℓ - n) x

  | tm_abs b ⋆ₛ_ℓ  t u => tm_abs b ⋆ₛ_(ℓ - n) (lower_tm n t) (lower_tm n u)
  | tm_abs b □ₛ_ℓ t u => tm_abs b □ₛ_(ℓ - n) (lower_tm n t) (lower_tm n u)

  | t $_(⋆ₛ_ℓ)  u => (lower_tm n t) $_(⋆ₛ_(ℓ - n)) (lower_tm n u)
  | t $_(□ₛ_ℓ) u => (lower_tm n t) $_(□ₛ_(ℓ - n)) (lower_tm n u)
  end.

Notation "'⇑'  A"    := (@lift_tm 1 A)  (at level 5) : ln_scope.
Notation "'⇑_' n  A" := (@lift_tm n A)  (at level 5, n at level 2, format "'⇑_' n  A") : ln_scope.

Notation "'⇓'  A"    := (@lower_tm 1 A) (at level 5) : ln_scope.
Notation "'⇓_' n  A" := (@lower_tm n A) (at level 5, n at level 2, format "'⇓_' n  A") : ln_scope.

Lemma lift_wf : forall t ℓ, wf t ℓ -> forall n, wf (⇑_n t) (ℓ + n).
  move=> t ℓ. elim=> //=; intros; try destruct_fvar; econstructor; use_hypothesis.
Qed.

Lemma lower_wf : forall t ℓ, wf t ℓ -> forall n, n <= ℓ -> wf (⇓_n t) (ℓ - n).
  move=> t ℓ. elim=> //=; intros; try destruct_fvar; econstructor; try rewrite -subSn; use_hypothesis; lia.
Qed.

Lemma lift_lower_wf_inv : forall t ℓ, wf t ℓ.+1 -> ⇑ (⇓ t) = t.
  elim; intros; bind* (ℓ.+1); revert_top=> Q; inversion Q; subst; simpl; try (erewrite H; eauto);
  f_equal; f_equal; try lia; eauto.
Qed.

Lemma lower_lift_wf_inv : forall t ℓ, wf t ℓ -> ⇓ (⇑ t) = t.
  move=> t ℓ. elim=> //=; intros; try destruct_fvar; f_equal; eauto; f_equal; try lia; simpl; rw.
Qed.

Fixpoint base_tm  (t : tm): lvl :=
  match t with
  | ⋆_ℓ   => ℓ
  | □_ℓ  => ℓ
  | ♭_m ℓ => ℓ
  | _ ^^_ℓ _ => ℓ

  | tm_abs b ⋆ₛ_ℓ  t u => minn ℓ (minn (base_tm t) (base_tm u))
  | tm_abs b □ₛ_ℓ t u => minn ℓ (minn (base_tm t) (base_tm u))
  | t $_(⋆ₛ_ℓ)  u => minn ℓ (minn (base_tm t) (base_tm u))
  | t $_(□ₛ_ℓ) u => minn ℓ (minn (base_tm t) (base_tm u))
  end.

Notation "∥ t ∥" := (@base_tm t) (at level 20) : ln_scope.

Lemma base_wf : forall t {ℓ}, wf t ℓ -> ∥ t ∥ = ℓ.
  move=> t ℓ. elim=> //=; intros; try destruct_fvar; eauto; repeat rw; try lia.
Qed.

Fixpoint peak_tm  (t : tm): lvl :=
  match t with
  | ⋆_ℓ   => ℓ
  | □_ℓ  => ℓ
  | ♭_m ℓ => ℓ
  | tm_fvar ℓ t _ => ℓ + (peak_tm t)

  | tm_abs b ⋆ₛ_ℓ  t u => maxn ℓ (maxn (peak_tm t) (peak_tm u))
  | tm_abs b □ₛ_ℓ t u => maxn ℓ (maxn (peak_tm t) (peak_tm u))
  | t $_(⋆ₛ_ℓ)  u => maxn ℓ (maxn (peak_tm t) (peak_tm u))
  | t $_(□ₛ_ℓ) u => maxn ℓ (maxn (peak_tm t) (peak_tm u))
  end.

Lemma peak_wf : forall t ℓ, wf t ℓ -> ℓ <= peak_tm t.
  move=> t ℓ. elim=> //=; intros; try destruct_fvar; eauto; lia.
Qed.

Definition width_tm t := peak_tm t - ∥ t ∥.

Definition rebase (t : tm) (ℓ : lvl): tm :=
  if ℓ <= ∥ t ∥ then
    ⇓_(∥ t ∥ - ℓ) t
  else
    ⇑_(ℓ - ∥ t ∥) t.

Lemma lift_base : forall t ℓ, ∥ ⇑_ℓ t ∥ = ∥ t ∥ + ℓ.
  elim=> //=; first case; intros; try destruct_fvar; simpl; eauto; try (rw; lia); destruct s=> //=; rewriter; lia.
Qed.

Lemma lower_base : forall t ℓ, ∥ ⇓_ℓ t ∥ = ∥ t ∥ - ℓ.
  elim=> //=; first case; intros; try destruct_fvar; eauto; simpl; try (rw; lia); destruct s=> //=; rewriter; lia.
Qed.

Lemma rebase_base : forall t ℓ, ∥ rebase t ℓ ∥ = ℓ.
  unfold rebase; intros.
  simpl_cmp; [ rewrite lower_base | rewrite lift_base ]; lia.
Qed.

Lemma rebase_wf : forall t ℓ, wf t ℓ -> forall n, wf (rebase t n) n.
  unfold rebase; intros.
  simpl_cmp; revert_top; erewrite base_wf; eauto=> *.
  rewrite -{2}(@subKn n ℓ). eapply lower_wf. done. lia. lia.
  rewrite -{2}(@subnKC ℓ n). by eapply lift_wf. lia.
Qed.
Definition canonize (t : tm): tm := ⇓_(∥ t ∥) t.

Lemma rebase_canonize : forall t, canonize t = rebase t 0.
  unfold canonize, rebase; intros. (given (0 <= ∥ t ∥))=> ->. by rewrite subn0.
Qed.

Definition eq_tm_rel  (A B : tm): Prop := ⇓_(∥ A ∥) A = ⇓_(∥ B ∥) B.
Definition eq_tm_relb (A B : tm): bool := ⇓_(∥ A ∥) A == ⇓_(∥ B ∥) B.

Notation "A ≃  B" := (@eq_tm_rel  A B) (at level 80) : ln_scope.
Notation "A ≃≃ B" := (@eq_tm_relb A B) (at level 80) : ln_scope.

Lemma lift_zero : forall t, ⇑_0 t = t.
  elim=> //=; first case; intros; try destruct_fvar; try destruct s; simpl; rewriter; f_equal; try lia; f_equal; lia.
Qed.

Lemma lower_zero : forall t, ⇓_0 t = t.
  elim=> //=; first case; intros; try destruct_fvar; try destruct s; simpl; rewriter; f_equal; try lia; f_equal; lia.
Qed.

Lemma lift_lower_merge_to_lower : forall t ℓ₁ ℓ₂, ℓ₁ <= ℓ₂ -> ⇓_ℓ₂ (⇑_ℓ₁ t) = ⇓_(ℓ₂ - ℓ₁) t.
  elim=> //=; first case; intros; try destruct_fvar; try destruct s; simpl; rewriter; f_equal; try lia; f_equal; lia.
Qed.

Lemma lower_lift_merge_to_lift : forall t ℓ₁ ℓ₂, ℓ₁ <= ℓ₂ -> ℓ₁ <= ∥ t ∥ -> ⇑_ℓ₂ (⇓_ℓ₁ t) = ⇑_(ℓ₂ - ℓ₁) t.
  elim=> //=; first case; intros; try destruct_fvar; try destruct s; simpl; rewriter; f_equal; try lia; f_equal; try lia.
Qed.

Lemma lower_lift_merge_to_lower : forall t ℓ₁ ℓ₂, ℓ₂ <= ℓ₁ -> ℓ₁ <= ∥ t ∥ -> ⇑_ℓ₂ (⇓_ℓ₁ t) = ⇓_(ℓ₁ - ℓ₂) t.
  elim=> //=; first case; intros; try destruct_fvar; try destruct s; simpl; rewriter; f_equal; try lia; f_equal; lia.
Qed.

Lemma lift_lower_merge_to_lift : forall t ℓ₁ ℓ₂, ℓ₂ <= ℓ₁ -> ⇓_ℓ₂ (⇑_ℓ₁ t) = ⇑_(ℓ₁ - ℓ₂) t.
  elim=> //=; first case; intros; try destruct_fvar; try destruct s; simpl; rewriter; f_equal; try lia; f_equal; lia.
Qed.

Lemma lift_merge : forall t ℓ₁ ℓ₂, ⇑_ℓ₂ (⇑_ℓ₁ t) = ⇑_(ℓ₂ + ℓ₁) t.
  elim=> //=; first case; intros; try destruct_fvar; try destruct s; simpl; rewriter; f_equal; try lia; f_equal; lia.
Qed.

Lemma lower_merge : forall t ℓ₁ ℓ₂, ⇓_ℓ₂ (⇓_ℓ₁ t) = ⇓_(ℓ₂ + ℓ₁) t.
  elim=> //=; first case; intros; try destruct_fvar; try destruct s; simpl; rewriter; f_equal; try lia; f_equal; lia.
Qed.

Lemma lift_rebase : forall t ℓ₁ ℓ₂,  ⇑_ℓ₂ (rebase t ℓ₁) = rebase t (ℓ₁ + ℓ₂).
  unfold rebase; intros; simpl_cmp; simpl_cmp; try lia.
  rewrite lower_lift_merge_to_lower. f_equal. lia. lia. lia.
  rewrite lower_lift_merge_to_lift. f_equal. lia. lia. lia.
  rewrite lift_merge. f_equal. lia.
Qed.

Lemma lower_rebase : forall t ℓ₁ ℓ₂, ℓ₂ <= ℓ₁ -> ⇓_ℓ₂ (rebase t ℓ₁) = rebase t (ℓ₁ - ℓ₂).
  unfold rebase; intros; simpl_cmp; simpl_cmp; try lia.
  rewrite lower_merge. f_equal. lia.
  rewrite lift_lower_merge_to_lower. f_equal. lia. lia.
  rewrite lift_lower_merge_to_lift. f_equal. lia. lia.
Qed.

Lemma rebase_ignore_lift : forall t ℓ₁ ℓ₂, rebase (⇑_ℓ₁ t) ℓ₂ = rebase t ℓ₂.
  intros. unfold rebase; repeat simpl_cmp; do 2 revert_top; rewrite lift_base; intros.
  rewrite lift_lower_merge_to_lower. f_equal. lia. lia.
  rewrite lift_lower_merge_to_lift. f_equal. lia. lia.
  lia.
  rewrite lift_merge. f_equal. lia.
Qed.

Lemma rebase_ignore_lower : forall t ℓ₁ ℓ₂, ℓ₁ <= ∥ t ∥ -> rebase (⇓_ℓ₁ t) ℓ₂ = rebase t ℓ₂.
  intros. unfold rebase; repeat simpl_cmp; do 2 revert_top; rewrite lower_base; intros.
  rewrite lower_merge. f_equal. lia.
  lia.
  rewrite lower_lift_merge_to_lower. f_equal. lia. lia. lia.
  rewrite lower_lift_merge_to_lift. f_equal. lia. lia. lia.
Qed.



(********************************************************** OC **********************************************************)


Notation "'⇑f'  x"    := (annotated_box_map x (lift_tm 1)) (at level 5) : ln_scope.
Notation "'⇑f_' n  x" := (annotated_box_map x (lift_tm n)) (at level 5, n at level 2, format "'⇑f_' n  x") : ln_scope.

Notation "'⇓f'  x"    := (annotated_box_map x (lower_tm 1)) (at level 5) : ln_scope.
Notation "'⇓f_' n  x" := (annotated_box_map x (lower_tm n)) (at level 5, n at level 2, format "'⇓f_' n  x") : ln_scope.

Notation rebase_fvar x ℓ := (annotated_box_map x (fun x => rebase x ℓ)).

Local Hint Unfold open close : core.

Section OPEN.
  Context {A : Type}.
  Variable F : A -> lvl -> tm.

  Fixpoint open_tm (i : nat) (v : A) (t : tm) : tm :=
    match t with
    | tm_sort s      => tm_sort s
    | ♭_n ℓ          => if n == i then F v ℓ else ♭_n ℓ
    | tm_fvar ℓ _ x  => tm_fvar ℓ x
    | t $_s u        => (open_tm i v t) $_s (open_tm i v u)
    | tm_abs b s t u => tm_abs b s (open_tm i v t) (open_tm i.+1 v u)
    end.
End OPEN.

Notation open_tm_tm   := (open_tm (fun x ℓ => rebase x ℓ)).
Notation open_tm_fvar := (open_tm (fun x ℓ => fvar_as_tm ℓ x)).

Notation "M ⟨ k ↜≔ N ⟩" := (open_tm_tm k N M) (at level 10, left associativity) : ln_scope.
Notation "M ⟨   ↜≔ N ⟩" := (open_tm_tm 0 N M) (at level 10, left associativity) : ln_scope.

Fixpoint close_tm (i : nat) (v : fvar) (t : tm) : tm :=
  match t with
  | tm_sort s      => tm_sort s
  | ♭_n ℓ          => ♭_n ℓ
  | x ^^_ℓ A       => if (mk_fvar x A) == v then ♭_i ℓ else x ^^_ℓ A
  | t $_s u        => (close_tm i v t) $_s (close_tm i v u)
  | tm_abs b s t u => tm_abs b s (close_tm i v t) (close_tm i.+1 v u)
  end.

Lemma open_fvar_idempotent :
  (forall X i a b, open_tm_fvar i a (open_tm_fvar i b X) = open_tm_fvar i b X).
  elim=> //=; obvious; repeat open_solve.
Qed.

Lemma close_idempotent :
  (forall X i j a, close_tm i a (close_tm j a X) = close_tm j a X).
  elim=> //=; obvious; repeat open_solve.
Qed.

Lemma open_fvar_close_is_close :
  (forall X i a, close_tm i a (open_tm_fvar i a X) = close_tm i a X).
  elim=> //=; obvious; repeat open_solve.
Qed.

Lemma close_open_is_open :
  (forall X i a, open_tm_fvar i a (close_tm i a X) = open_tm_fvar i a X).
  elim=> //=; obvious; repeat open_solve; rewriter.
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
  elim=> //=; obvious; unfold rebase; repeat open_solve.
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

Lemma open_fvar_inj : forall (X Y : tm) n x, x ♯ X -> x ♯ Y -> X ⟨ n ↜ x ⟩ = Y ⟨ n ↜ x ⟩ -> X = Y.
   intros; eapply freshness_open_injective; eauto.
Qed.


Lemma open_fvar_lift : forall X n x ℓ, (⇑_ℓ X) ⟨ n ↜ x ⟩ = ⇑_ℓ (X ⟨ n ↜ x ⟩).
  autounfold. elim=> //=; intros; repeat open_solve; destruct s; rewriter.
Qed.

Lemma open_fvar_lower : forall X n x ℓ, (⇓_ℓ X) ⟨ n ↜ x ⟩ = ⇓_ℓ (X ⟨ n ↜ x ⟩).
  autounfold. elim=> //=; intros; repeat open_solve; destruct s; rewriter.
Qed.

Lemma open_fvar_base : forall X n x, ∥ X ⟨ n ↜ x ⟩ ∥ = ∥ X ∥.
  autounfold. elim=> //=; intros; repeat open_solve; destruct s; rewriter.
Qed.

Lemma open_fvar_rebase : forall X n x ℓ, (rebase X ℓ) ⟨ n ↜ x ⟩ = rebase (X ⟨ n ↜ x ⟩) ℓ.
  unfold rebase; intros; simpl; repeat simpl_cmp;
    first [ rewrite open_fvar_lift open_fvar_base
          | rewrite open_fvar_lower open_fvar_base ]; eauto;
  revert_top; rewrite open_fvar_base; lia.
Qed.

Lemma open_fvar_wf : forall X ℓ, wf X ℓ -> forall n x A, wf A 0 -> wf (X ⟨ n ↜ mk_fvar x A ⟩) ℓ.
  autounfold. move=> X ℓ. elim=> //=; intros; try econstructor; eauto; open_solve; by econstructor.
Qed.

Lemma open_lift : forall X n x ℓ, (⇑_ℓ X) ⟨ n ↜≔ x ⟩ = ⇑_ℓ (X ⟨ n ↜≔ x ⟩).
  autounfold. elim=> //=; intros; first (open_solve; rewrite lift_rebase //=);
  destruct s; rewriter.
Qed.

Lemma open_lift_lift : forall X n x ℓ, (⇑_ℓ X) ⟨ n ↜≔ ⇑_ℓ x ⟩ = ⇑_ℓ (X ⟨ n ↜≔ x ⟩).
  autounfold. elim=> //=; intros; first (open_solve; rewrite lift_rebase //=);
  first (repeat rewrite -lift_rebase; f_equal; eapply rebase_ignore_lift);
  destruct s; rewriter.
Qed.

Lemma open_lower : forall X n x ℓ, ℓ <= ∥ X ∥ -> (⇓_ℓ X) ⟨ n ↜≔ x ⟩ = ⇓_ℓ (X ⟨ n ↜≔ x ⟩).
  autounfold. elim=> //=; intros; first (open_solve; rewrite lower_rebase; eauto);
  destruct s; do 2 rw-; try lia; eauto.
Qed.

Lemma open_lower_lower : forall X n x ℓ, ℓ <= ∥ X ∥ -> ℓ <= ∥ x ∥ -> (⇓_ℓ X) ⟨ n ↜≔ ⇓_ℓ x ⟩ = ⇓_ℓ (X ⟨ n ↜≔ x ⟩).
  autounfold. elim=> //=; intros; first (open_solve; rewrite lower_rebase //=);
  first (repeat rewrite -lower_rebase //=; f_equal; by eapply rebase_ignore_lower);
  destruct s=> //=; do 2 rw-; try lia; eauto.
Qed.

Lemma open_base : forall X n x, ∥ X ⟨ n ↜≔ x ⟩ ∥ = ∥ X ∥.
  autounfold. elim=> //=; intros; first (open_solve; exact: rebase_base); destruct s; rewriter.
Qed.

Lemma open_rebase : forall X n x ℓ, (rebase X ℓ) ⟨ n ↜≔ x ⟩ = rebase (X ⟨ n ↜≔ x ⟩) ℓ.
  unfold rebase; fold rebase; intros; repeat simpl_cmp;
    first [ rewrite open_lift open_base
          |   rewrite open_lower; last lia; rewrite open_base ]; eauto;
  revert_top; rewrite open_base; lia.
Qed.

Lemma open_wf : forall X ℓ, wf X ℓ -> forall n x ℓ', wf x ℓ' -> wf (X ⟨ n ↜≔ x ⟩) ℓ.
  move=> X ℓ. elim=> //=; try econstructor; intros; first simpl_cmp; eauto.
  eapply rebase_wf; eauto.
  econstructor; eauto.
Qed.

(********************************************************** FV **********************************************************)

Section FV.
  Variable (g : fvar -> fin fvar -> fin fvar).

  Fixpoint fv_tm_ (f : fvar -> fin fvar -> fin fvar) (t : tm) : fin fvar :=
    match t with
    | tm_sort _ | ♭__ _ => {}
    | tm_fvar _ t v     => f (annotated_box v) (fv_tm_ g t)
    | t $_s u           => (fv_tm_ f t) ∪ (fv_tm_ f u)
    | tm_abs s b t u    => (fv_tm_ f t) ∪ (fv_tm_ f u)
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

Lemma lift_size : forall t, forall ℓ, size_tm t = size_tm ⇑_ℓ t.
  elim=> //=; intros; try destruct_fvar=> //=; rewriter; destruct s=> //=; rewriter.
Qed.

Lemma lower_size : forall t, forall ℓ, size_tm t = size_tm ⇓_ℓ t.
  elim=> //=; intros; try destruct_fvar=> //=; rewriter; destruct s=> //=; rewriter.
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

Lemma annotation_noncyclic_hfv_lift : forall t x ℓ, (mk_fvar x t) ∉ hfv_tm (⇑_ℓ t).
  move=> A x ℓ ?. apply/negP /negbT /ltnn. apply/negPn. revert_top. move/annotation_lt.
  rewrite -lift_size. eauto.
Qed.

Lemma annotation_noncyclic_hfv_lower : forall t x ℓ, (mk_fvar x t) ∉ hfv_tm (⇓_ℓ t).
  move=> A x ℓ ?. apply/negP /negbT /ltnn. apply/negPn. revert_top. move/annotation_lt.
  rewrite -lower_size. eauto.
Qed.

Lemma annotation_noncyclic_fv_lift : forall t x ℓ, (mk_fvar x t) ∉ fv_tm (⇑_ℓ t).
  by move=> A x ℓ /fv_sub_hfv /annotation_noncyclic_hfv_lift.
Qed.

Lemma annotation_noncyclic_fv_lower : forall t x ℓ, (mk_fvar x t) ∉ fv_tm (⇓_ℓ t).
  by move=> A x ℓ /fv_sub_hfv /annotation_noncyclic_hfv_lower.
Qed.

Lemma annotation_noncyclic_hfvt_lift : forall t x ℓ, (mk_fvar x t) ∉ hfvt_tm (⇑_ℓ t).
  by move=> A x ℓ /hfvt_sub_hfv /annotation_noncyclic_hfv_lift.
Qed.

Lemma annotation_noncyclic_hfvt_lower : forall t x ℓ, (mk_fvar x t) ∉ hfvt_tm (⇓_ℓ t).
  by move=> A x ℓ /hfvt_sub_hfv /annotation_noncyclic_hfv_lower.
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
  first [ repeat destruct_fvar; repeat simpl_cmp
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
  | tm_sort _  | tm_fvar _ _ _ => true
  | ♭_n _          => n < m
  | t $__ u        => (lc_tm m t) && (lc_tm m u)
  | tm_abs _ _ t u => (lc_tm m t) && (lc_tm m.+1 u)
 end.

Fixpoint mi_tm (t : tm) : nat :=
  match t with
  | tm_sort _ | tm_fvar _ _ _ => 0
  | ♭_n _    => n.+1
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
  autounfold; elim=> //=; obvious; exists (choose_annotated_box (♭_0 0) {});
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
  Variable (f : V -> lvl -> tm -> tm -> tm).

  Fixpoint subst_tm_ (t : tm) (v : fvar) (X : tm) {struct t} : tm :=
    match t with
    | tm_sort s => tm_sort s
    | ♭_n ℓ     => ♭_n ℓ
    | x ^^_ℓ t =>
        if (mk_fvar x t) == v
        then rebase X ℓ
        else f x ℓ t (subst_tm_ t v X)
    | t $_s u  => (subst_tm_ t v X) $_s (subst_tm_ u v X)
    | tm_abs s b t u => tm_abs s b (subst_tm_ t v X) (subst_tm_ u v X)
    end.
End SUBST.

Notation  subst_tm  M x X := (subst_tm_ (fun y ℓ A _ => y ^^_ℓ A) M x X).
Notation  hsubst_tm M x X := (subst_tm_ (fun y ℓ _ A => y ^^_ℓ A) M x X).

Notation "M [s| x ≔  X ]" := (subst_tm  M x X) (at level 5, left associativity) : ln_scope.
Notation "M [h| x ≔  X ]" := (hsubst_tm M x X) (at level 5, left associativity) : ln_scope.

Notation "M ⟨ k ↜ x ≔ N ⟩" := (M ⟨ k ↜ x ⟩ [s| x ≔ N ]) (at level 10, left associativity) : ln_scope.
Notation "M ⟨   ↜ x ≔ N ⟩" := (M ⟨ 0 ↜ x ⟩ [s| x ≔ N ]) (at level 10, left associativity) : ln_scope.

Lemma subst_lift : forall t x u, forall ℓ, (⇑_ℓ t) [s| x ≔ u ] = ⇑_ℓ (t [s| x ≔ u ]).
  autounfold. elim=> //=; intros; obvious; try destruct s; unfold rebase; repeat open_solve.
  - rewrite lower_lift_merge_to_lower. f_equal. lia. lia. lia.
  - rewrite lower_lift_merge_to_lift. f_equal. lia. lia. lia.
  - repeat rewrite lift_merge. f_equal. lia.
Qed.

Lemma hsubst_lift : forall t x u, forall ℓ, (⇑_ℓ t) [h| x ≔ u ] = ⇑_ℓ (t [h| x ≔ u ]).
  autounfold. elim=> //=; intros; obvious; try destruct s; unfold rebase; repeat open_solve.
  - rewrite lower_lift_merge_to_lower. f_equal. lia. lia. lia.
  - rewrite lower_lift_merge_to_lift. f_equal. lia. lia. lia.
  - repeat rewrite lift_merge. f_equal. lia.
Qed.

Lemma hsubst_lower : forall t x u, forall ℓ, ℓ <= ∥ t ∥ -> (⇓_ℓ t) [h| x ≔ u ] = ⇓_ℓ (t [h| x ≔ u ]).
  autounfold. elim=> //=; intros; obvious; try destruct s; unfold rebase; repeat open_solve.
  - rewrite lower_merge. f_equal. lia.
  - rewrite lift_lower_merge_to_lower. f_equal. lia. lia.
  - rewrite lift_lower_merge_to_lift. f_equal. lia. lia.
  - rw. rw. done. lia. lia.
  - rw. rw. done. lia. lia.
  - rw. rw. done. lia. lia.
  - rw. rw. done. lia. lia.
Qed.

Lemma hsubst_base : forall t x u, ∥ t [h| x ≔ u] ∥ = ∥ t ∥.
  elim=> //=; intros; repeat open_solve; eauto using rebase_base; destruct s; rewriter.
Qed.

Lemma subst_base : forall t x u, ∥ t [s| x ≔ u] ∥ = ∥ t ∥.
  elim=> //=; intros; repeat open_solve; eauto using rebase_base; destruct s; rewriter.
Qed.

Lemma hsubst_rebase : forall t x u, forall ℓ, (rebase t ℓ) [h| x ≔ u ] = rebase (t [h| x ≔ u ]) ℓ.
  intros. unfold rebase. simpl_cmp; simpl_cmp.
  rewrite hsubst_base. rewrite hsubst_lower //=; lia.
  revert_top. rewrite hsubst_base. lia.
  revert_top. rewrite hsubst_base. lia.
  by rewrite hsubst_base hsubst_lift.
Qed.

Lemma is_fresh_implies_elim_subst : forall t x, x ∉ fv_tm t -> forall u, t [s| x ≔ u ] = t.
  autounfold. elim=> //= *; obvious; first repeat open_solve; crush.
Qed.

Lemma not_hfv_implies_elim_hsubst : forall t x, x ∉ hfv_tm t -> forall u, t [h| x ≔ u ] = t.
  autounfold. elim=> //= *; first repeat open_solve; crush.
Qed.

Lemma freshness_implies_elim_subst : forall t x, x ♯ t -> forall u, t [s| x ≔ u ] = t.
  move=> t x; by move/freshnessP /fin_inP /is_fresh_implies_elim_subst.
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

Lemma local_closedness_rebase : forall t n ℓ, n ≻ t -> n ≻ (rebase t ℓ).
  unfold local_closedness. intros. inst. simplify. (do 2 revert_top)=> Q ?.
  exists Q. rewrite open_fvar_rebase. by rw.
Qed.

Lemma open_hsubst_is_hsubst_open : forall t : tm, forall A B u n x y, n ≻ u -> x <> y ->  t ⟨ n ↜ mk_fvar x A ⟩ [h| mk_fvar y B ≔  u] = t [h| mk_fvar y B ≔  u] ⟨ n ↜ mk_fvar x (A [h| mk_fvar y B ≔ u]) ⟩.
  autounfold. elim=> //=; intros.
  repeat open_solve; obvious.
  repeat open_solve. move: open_fvar_rebase=> Z. unfold open in Z. rewrite Z. simpl. f_equal.
  symmetry. eapply local_closedness_elim_open; eauto.
  crw; eauto; try crw; eauto; given (n <= n.+1) => *; eapply local_closedness_weaken; eauto.
  crw; eauto; try crw; eauto; given (n <= n.+1) => *; eapply local_closedness_weaken; eauto.
  Unshelve. all: eapply choose_annotated_box; eauto.
Qed.

Lemma open_tm_hsubst_is_hsubst_open_tm : forall t : tm, forall u L n x, n ≻ L -> t ⟨ n ↜≔  u ⟩ [h| x ≔  L ] =  t [h| x ≔  L ] ⟨ n ↜≔  u [h| x ≔ L ] ⟩.
  elim; crush; repeat open_solve.
  by rewrite hsubst_rebase.
  rewrite local_closedness_open_tm. done. by eapply local_closedness_rebase.
Qed.
(********************************************************** OPEN REC **********************************************************)

Fixpoint multiplicity (i : nat) (t : tm) : nat :=
  match t with
  | tm_sort _      => 0
  | ♭_n _          => if n == i then 1 else 0
  | tm_fvar _ _ _  => 0
  | t $__ u        => (multiplicity i t) + (multiplicity i u)
  | tm_abs _ _ t u => (multiplicity i t) + (multiplicity i.+1 u) + ((multiplicity i t) * (multiplicity 0 u))
  end.

Fixpoint size_open_tm (t : tm): nat :=
  match t with
  | tm_sort _      => 1
  | tm_bvar _ _    => 1
  | @tm_fvar _ t _ => 1 + size_open_tm t
  | tm_abs _ _ t u => 1 + size_open_tm t + (size_open_tm u + (size_open_tm t * multiplicity 0 u))
  | tm_app _ t u   => 1 + size_open_tm t + size_open_tm u
  end.

Lemma multiplicity_open : forall t x i j, i <> j -> multiplicity i (t ⟨j ↜ x⟩) = multiplicity i t.
  autounfold. elim=> //=; intros.
  - repeat open_solve.
  - repeat rw; crush.
  - repeat rw; crush.
Qed.

Lemma size_open_tm_open_lte : forall t x A n, (size_open_tm (t ⟨n ↜ mk_fvar x A ⟩) = size_open_tm t + (size_open_tm A * (multiplicity n t))).
  autounfold. elim=> //=; intros.
  - simpl. repeat simpl_cmp; simpl. lia.
  - simpl. repeat simpl_cmp; simpl. lia. lia.
  - simpl. repeat simpl_cmp; simpl. lia.
  - rewrite (multiplicity_open); try lia. rewriter. lia.
  - rewriter. lia.
Qed.

Theorem well_founded_size_open_tm  : well_founded (ltof tm size_open_tm). exact: well_founded_ltof. Qed.

Definition wf_tm_open_ind : forall P : tm -> Prop, (forall x : tm, (forall y : tm, ltof tm size_open_tm y x -> P y) -> P x) -> forall a : tm, P a :=
  well_founded_ind well_founded_size_open_tm.

Definition wf_tm_open_rect : forall P : tm -> Type, (forall x : tm, (forall y : tm, ltof tm size_open_tm y x -> P y) -> P x) -> forall a : tm, P a :=
  @Fix _ _ (well_founded_ltof _ size_open_tm).

Definition tm_open_rect
     : forall P : tm -> Type,
       (forall s : sort, P (tm_sort s)) ->
       (forall (n : nat) (l : lvl), P ♭_ n l) ->
       (forall (l : lvl) (a : tm), P a -> forall a0 : free_var a, P (tm_fvar l a0)) ->
       (forall (b : binder) (s : sort) (t : tm), P t ->
             forall t0 : tm, forall S, (forall x, mk_fvar x t ∉ S -> P (t0 ⟨↜ mk_fvar x t⟩)) -> P (tm_abs b s t t0)) ->
       (forall (s : sort) (t : tm), P t -> forall t0 : tm, P t0 -> P (t $_s t0)) -> forall t : tm, P t.
  intros. eapply wf_tm_open_rect=> x. dependent destruction x; move=> //= IH.
  - use_hypothesis. eapply IH. unfold ltof. simpl. lia.
  - use_hypothesis. eapply IH. unfold ltof. simpl. lia.
    intros. eapply IH. unfold ltof. simpl.
    rewrite size_open_tm_open_lte. lia.
  - use_hypothesis; eapply IH; unfold ltof; simpl; lia.
  Unshelve. constructor.
Defined.

Lemma multiplicity_lift : forall t n ℓ, multiplicity  n (⇑_ℓ t) = multiplicity n t.
  elim=> //=; intros; destruct s; simpl; by repeat rw.
Qed.

Lemma size_open_tm_lift : forall t ℓ, size_open_tm (⇑_ℓ t) = size_open_tm t.
  elim=> //=; intros; destruct s; simpl; repeat rw; eauto; by rewrite multiplicity_lift.
Qed.

Lemma multiplicity_lower : forall t n ℓ, multiplicity n (⇓_ℓ t) = multiplicity n t.
  elim=> //=; intros; destruct s; simpl; by repeat rw.
Qed.

Lemma size_open_tm_lower : forall t ℓ, size_open_tm (⇓_ℓ t) = size_open_tm t.
  elim=> //=; intros; destruct s; simpl; repeat rw; eauto; by rewrite multiplicity_lower.
Qed.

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

Inductive beta_equiv : tm -> tm -> Type :=
  | beta_equiv_ms    : forall a b, multistep a b -> beta_equiv a b
  | beta_equiv_symm  : forall a b, beta_equiv a b -> beta_equiv b a
  | beta_equiv_trans : forall a b c, beta_equiv a b -> beta_equiv b c -> beta_equiv a c.

Local Hint Constructors step       : core.
Local Hint Constructors multistep  : core.
Local Hint Constructors beta_equiv : core.

Notation "A →_β B" := (@step       A B)%type (at level 80) : ln_scope.
Notation "A ↠_β B" := (@multistep  A B)%type (at level 80) : ln_scope.
Notation "A ≈_β  B" := (@beta_equiv A B)%type (at level 80) : ln_scope.

Lemma beta_equiv_refl : forall t, t ≈_β t.
  eauto.
Qed.

Lemma multistep_trans : forall t u v, t ↠_β u -> u ↠_β v -> t ↠_β v.
  induction 1; eauto.
Qed.

Lemma  step_subst  : forall A B, A →_β B -> forall x C u, 0 ≻ u -> (A [h|mk_fvar x C ≔ u]) →_β (B [h|mk_fvar x C ≔ u]).
  move=> A B. elim=> //= *; try rewrite open_tm_hsubst_is_hsubst_open_tm; econstructor; eauto.
  Unshelve. all: eauto; apply choose_annotated_box; eauto.
Qed.

Lemma multistep_subst : forall A B, A ↠_β B -> forall x C u, 0 ≻ u -> A [h|mk_fvar x C ≔ u] ↠_β B [h|mk_fvar x C ≔ u].
  move=> A B. elim=> //=; intros; eauto using step_subst.
Qed.

Lemma beta_equiv_subst : forall A B, A ≈_β B -> forall x C u, 0 ≻ u -> A [h|mk_fvar x C ≔ u] ≈_β B [h|mk_fvar x C ≔ u].
  move=> A B. elim; intros; eauto using multistep_subst.
Qed.

Lemma step_wf : forall A B, A →_β B -> forall ℓ, wf A ℓ -> wf B ℓ.
  move=> A B. elim=> //=; intros; simplify_with wf; eauto; try (econstructor; eauto);
  inversion X0; subst; eapply open_wf; eauto.
Qed.

Lemma multistep_wf : forall A B, A ↠_β B -> forall ℓ, wf A ℓ -> wf B ℓ.
  move=> A B. elim=> //=; intros; eauto using step_wf.
Qed.

Lemma step_base : forall A B, step A B -> forall ℓ, wf A ℓ -> ∥ A ∥ = ∥ B ∥.
  move=> A B. elim=> //=; intros; destruct s; simplify_with wf; try (erewrite H; eauto);
  inversion X0; subst; rewrite open_base (base_wf X) (base_wf X2) (base_wf X1); lia.
Qed.

Lemma step_mono_base : forall A B, step A B -> forall ℓ, ℓ <= ∥ A ∥ -> ℓ <= ∥ B ∥.
  move=> A B. elim=> //=; intros; destruct s.
  assert (ℓ <= ∥ A' ∥). use_hypothesis; lia. lia.
  assert (ℓ <= ∥ A' ∥). use_hypothesis; lia. lia.
  assert (ℓ <= ∥ B' ∥). use_hypothesis; lia. lia.
  assert (ℓ <= ∥ B' ∥). use_hypothesis; lia. lia.
  assert (ℓ <= ∥ A' ∥). use_hypothesis; lia. lia.
  assert (ℓ <= ∥ A' ∥). use_hypothesis; lia. lia.
  assert (ℓ <= ∥ B' ∥). use_hypothesis; lia. lia.
  assert (ℓ <= ∥ B' ∥). use_hypothesis; lia. lia.
  rewrite open_base. lia.   rewrite open_base. lia.
Qed.

Lemma multistep_mono_base : forall A B, multistep A B -> forall ℓ, ℓ <= ∥ A ∥ -> ℓ <= ∥ B ∥.
  move=> A B. elim=> //=; intros; eauto using step_mono_base.
Qed.


Lemma step_lift : forall A B, step A B -> forall ℓ, step (⇑_ℓ A) (⇑_ℓ B).
  move=> A B. elim=> //=; intros; destruct s; try rewrite -open_lift_lift; econstructor; eauto.
Qed.

Lemma multistep_lift : forall A B, multistep A B -> forall ℓ, multistep (⇑_ℓ A) (⇑_ℓ B).
  move=> A B. elim=> //=; intros; eauto using step_lift.
Qed.

Lemma beta_equiv_lift : forall A B, A ≈_β B -> forall ℓ, (⇑_ℓ A) ≈_β (⇑_ℓ B).
  move=> A B. elim=> //=; eauto using multistep_lift.
Qed.

Lemma step_lower : forall A B, step A B -> forall ℓ₁ ℓ₂, ℓ₂ <= ∥ A ∥ -> ℓ₁ <= ℓ₂ -> step (⇓_ℓ₁ A) (⇓_ℓ₁ B).
  move=> A B. elim=> //=; intros; destruct s; eauto; try econstructor.
  use_hypothesis; last eauto; lia.
  use_hypothesis; last eauto; lia.
  use_hypothesis; last eauto; lia.
  use_hypothesis; last eauto; lia.
  use_hypothesis; last eauto; lia.
  use_hypothesis; last eauto; lia.
  use_hypothesis; last eauto; lia.
  use_hypothesis; last eauto; lia.
  rewrite -open_lower_lower. econstructor. lia. lia.
  rewrite -open_lower_lower. econstructor. lia. lia.
Qed.

Lemma multistep_lower : forall A B, multistep A B -> forall ℓ₁ ℓ₂, ℓ₂ <= ∥ A ∥ -> ℓ₁ <= ℓ₂ -> multistep (⇓_ℓ₁ A) (⇓_ℓ₁ B).
  move=> A B. elim=> //=; intros; eauto using step_lower.
  econstructor. eapply step_lower; eauto. use_hypothesis; last eauto.
  eapply step_mono_base; eauto.
Qed.


(**************************************************************************************************)
(**************************************************************************************************)
(******************************************* TYPE SYSTEM ******************************************)
(**************************************************************************************************)
(**************************************************************************************************)

Reserved Notation "⊢_ i t ⦂ A"     (at level 80, t, A at level 30, i at level 1, no associativity).

Notation tvar x A := (mk_fvar x (canonize A)).


Inductive tc : lvl -> tm -> tm -> Type :=
  | tc_ax  : forall ℓ,
                                 (*-------------------------*)
                                        ⊢_ℓ ⋆_ℓ ⦂ □_ℓ

  | tc_var : forall s x A ℓ,                  ⊢_0 A ⦂ tm_sort s
                                 (*------------------------------*)
                     ->                ⊢_ℓ x ^^_ℓ A ⦂ ⇑_ℓ A

  | tc_pi_type_ : forall A B ℓ,                                       ⊢_ℓ A ⦂ ⋆_ℓ
                     ->                   forall {ℵ₁}, (forall x, tvar x A ∉ ℵ₁ -> ⊢_ℓ B ⟨↜ tvar x A ⟩ ⦂ ⋆_ℓ)
                                 (*---------------------------------------------------------------------------*)
                     ->                                       ⊢_ℓ Π⋆_ℓ A, B ⦂ ⋆_ℓ

  | tc_pi_kind_ : forall A B ℓ,                                      ⊢_(ℓ.+1) A ⦂ ⋆_(ℓ.+1)
                     ->                   forall {ℵ₁}, (forall x, tvar x A ∉ ℵ₁ -> ⊢_ℓ B ⟨↜ tvar x A ⟩ ⦂ □_ℓ)
                                 (*---------------------------------------------------------------------------*)
                     ->                                       ⊢_ℓ Π□_ℓ A, B ⦂ □_ℓ

  | tc_lam_type_ : forall t A B ℓ,         forall {ℵ₁}, (forall x, tvar x A ∉ ℵ₁ -> ⊢_ℓ t ⟨↜ tvar x A⟩ ⦂ B ⟨↜ tvar x A ⟩)
                     ->                                      ⊢_ℓ Π⋆_ℓ A, B ⦂ ⋆_ℓ
                                 (*------------------------------------------------------------------------------*)
                     ->                                    ⊢_ℓ λ⋆_ℓ A, t ⦂ Π⋆_ℓ A, B

  | tc_lam_kind_ : forall t A B ℓ,         forall {ℵ₁}, (forall x, tvar x A ∉ ℵ₁ -> ⊢_ℓ t ⟨↜ tvar x A⟩ ⦂ B ⟨↜ tvar x A ⟩)
                     ->                                      ⊢_ℓ Π□_ℓ A, B ⦂ □_ℓ
                                 (*------------------------------------------------------------------------------*)
                     ->                                    ⊢_ℓ λ□_ℓ A, t ⦂ Π□_ℓ A, B

  | tc_app_type : forall t u A B ℓ,                       ⊢_ℓ t ⦂ Π⋆_ℓ A, B    ->    ⊢_ℓ u ⦂ A
                                 (*------------------------------------------------------------------------------*)
                     ->                                   ⊢_ℓ t $_(⋆ₛ_ℓ) u ⦂ B ⟨↜≔ u⟩

  | tc_app_kind : forall t u A B ℓ,                       ⊢_ℓ t ⦂ Π□_ℓ A, B    ->    ⊢_(ℓ.+1) u ⦂ A
                                 (*------------------------------------------------------------------------------*)
                     ->                                   ⊢_ℓ t $_(□ₛ_ℓ) u ⦂ B ⟨↜≔ u⟩

  | tc_conv : forall s t A B ℓ,                     ⊢_ℓ t ⦂ A    ->    ⊢_ℓ B ⦂ tm_sort s    ->  (A ↠_β B) + (B ↠_β A)
                                 (*------------------------------------------------------------------------------*)
                     ->                                             ⊢_ℓ t ⦂ B
where "⊢_ i t ⦂ A"     := (@tc i t A) : ln_scope.

Notation "'ℵ_' x ⦂ A , P" := ({ ℵ₁ : fin fvar & forall (y : V), (annotated_box_unfinite (canonize A) y) ∉ ℵ₁ -> (fun x => P) (annotated_box_unfinite (canonize A) y) }) (at level 200, x name, A at level 200, right associativity) : ln_scope.

Definition tc_pi_type : forall A B ℓ,            ⊢_ℓ A ⦂ ⋆_ℓ    ->    (ℵ_ x ⦂ A, ⊢_ℓ B ⟨↜ x⟩ ⦂ ⋆_ℓ)
                                 (*------------------------------------------------------------------*)
                     ->                               ⊢_ℓ Π⋆_ℓ A, B ⦂ ⋆_ℓ.
  unfold Cofinite=> *; simplify; eapply tc_pi_type_; eauto.
Defined.

Definition tc_pi_kind : forall A B ℓ,      ⊢_(ℓ.+1) A ⦂ ⋆_(ℓ.+1)    ->    (ℵ_ x ⦂ A, ⊢_ℓ B ⟨↜ x⟩ ⦂ □_ℓ)
                                 (*------------------------------------------------------------------*)
                     ->                             ⊢_ℓ Π□_ℓ A, B ⦂ □_ℓ.
  unfold Cofinite=> *; simplify; eapply tc_pi_kind_; eauto.
Defined.

Definition tc_lam_type : forall t A B ℓ,       (ℵ_ x ⦂ A, ⊢_ℓ t ⟨↜ x⟩ ⦂ B ⟨↜ x⟩)    ->    ⊢_ℓ Π⋆_ℓ A, B ⦂ ⋆_ℓ
                                     (*------------------------------------------------------------------------------*)
                     ->                                      ⊢_ℓ λ⋆_ℓ A, t ⦂ Π⋆_ℓ A, B.
  unfold Cofinite=> *; simplify; eapply tc_lam_type_; eauto.
Defined.

Definition tc_lam_kind : forall t A B ℓ,       (ℵ_ x ⦂ A, ⊢_ℓ t ⟨↜ x⟩ ⦂ B ⟨↜ x⟩)    ->    ⊢_ℓ Π□_ℓ A, B ⦂ □_ℓ
                                     (*------------------------------------------------------------------------------*)
                     ->                                      ⊢_ℓ λ□_ℓ A, t ⦂ Π□_ℓ A, B.
  unfold Cofinite=> *; simplify; eapply tc_lam_kind_; eauto.
Defined.


Definition tc_constructor := (@tc_conv, @tc_ax, @tc_var, @tc_pi_type, @tc_pi_kind, @tc_lam_type, @tc_lam_kind, @tc_app_type, @tc_app_kind).

Hint Resolve tc_ax tc_var tc_pi_type tc_pi_kind tc_lam_type tc_lam_kind tc_app_type tc_app_kind tc_conv : core.

(********************************************************** FACTS **********************************************************)

Ltac generate_tvar x A := generate_fvar x (canonize A).

Lemma open_fvar_wf_inv : forall X ℓ n x A, wf A 0 -> wf (X ⟨ n ↜ mk_fvar x A ⟩) ℓ -> wf X ℓ.
  autounfold. elim=> //=; intros; try open_solve; intros; simplify_with wf; econstructor; eauto.
Qed.

Lemma tc_tm_wf : forall ℓ t A, ⊢_ℓ t ⦂ A -> wf t ℓ.
  move=> ℓ t A. elim=> //=; try econstructor; eauto.
  - generate_tvar x A0. inst. eapply open_fvar_wf_inv; eauto.
    rewrite -(subnn (∥ A0 ∥)). eapply lower_wf. erewrite base_wf; eauto. done.
  - generate_tvar x A0. inst. eapply open_fvar_wf_inv; eauto.
    rewrite -(subnn (∥ A0 ∥)). eapply lower_wf. erewrite base_wf; eauto. done.
  - simplify_with wf; eauto.
  - simplify_with wf; eauto. generate_tvar x A0. inst. eapply open_fvar_wf_inv; eauto.
    rewrite -(subnn (∥ A0 ∥)). eapply lower_wf. erewrite base_wf; eauto. done.
  - simplify_with wf; eauto.
  - simplify_with wf; eauto. generate_tvar x A0. inst. eapply open_fvar_wf_inv; eauto.
    rewrite -(subnn (∥ A0 ∥)). eapply lower_wf. erewrite base_wf; eauto. done.
Qed.

Lemma tc_ty_wf : forall ℓ t A, ⊢_ℓ t ⦂ A -> wf A ℓ.
  move=> ℓ t A. elim=> //=; try econstructor; eauto; intros.
  - rewrite -{2}(add0n ℓ0). eapply lift_wf. eapply tc_tm_wf; eauto.
  - bind* (tc_tm_wf t2) noeqn. simplify_with wf. eauto.
  - bind* (tc_tm_wf t2) noeqn. simplify_with wf. eauto.
  - bind* (tc_tm_wf t2) noeqn. simplify_with wf. eauto.
  - bind* (tc_tm_wf t2) noeqn. simplify_with wf. eauto.
  - inversion X; subst. eapply open_wf; eauto. eapply tc_tm_wf; eauto.
  - inversion X; subst. eapply open_wf; eauto. eapply tc_tm_wf; eauto.
  - eapply tc_tm_wf; eauto.
Qed.

Theorem tc_base_eq : forall ℓ t A, ⊢_ℓ t ⦂ A -> ∥ t ∥ = ∥ A ∥.
  move=> ℓ t A H.
  by move: (tc_tm_wf H) (tc_ty_wf H)=> /base_wf -> /base_wf ->.
Qed.

Corollary tc_tm_base : forall ℓ t A, ⊢_ℓ t ⦂ A -> ∥ t ∥ = ℓ.
  move=> ℓ t A. by move/tc_tm_wf/base_wf.
Qed.

Corollary tc_ty_base : forall ℓ t A, ⊢_ℓ t ⦂ A -> ∥ A ∥ = ℓ.
  move=> ℓ t A. by move/tc_ty_wf/base_wf.
Qed.

Lemma lift_canonize : forall A n, canonize (⇑_n A) = canonize A.
  unfold canonize; intros.
  rewrite lift_base lift_lower_merge_to_lower.
  (given (∥ A ∥ + n - n = ∥ A ∥) by lia)=> -> //=.
  lia.
Qed.

(* Lemma lift_peak : forall t, forall ℓ, peak_tm (⇑_ℓ t) = ℓ + peak_tm t. Admitted. *)

Lemma tc_lift : forall ℓ t A, ⊢_ℓ t ⦂ A -> forall n, ⊢_(ℓ + n) ⇑_n t ⦂ ⇑_n A.
  move=> ℓ t A H.
  dependent induction H=> //=; intros;
  first (rewrite lift_merge addnC; eapply tc_constructor; eauto);
  last  (simplify_with sum; eapply tc_constructor; eauto; by (left + right); eauto using multistep_lift);
  try rewrite -open_lift_lift;
  eapply tc_constructor; eauto using beta_equiv_lift;
   exists ℵ₁; rewrite lift_canonize; intros; repeat rewrite open_fvar_lift; eauto.
Qed.

Lemma lower_canonize : forall A n, n <= ∥ A ∥ -> canonize (⇓_n A) = canonize A.
  unfold canonize; intros.
  rewrite lower_base lower_merge.
  (given (∥ A ∥ - n + n = ∥ A ∥) by lia)=> -> //=.
Qed.

Lemma tc_strip_pi_type : forall A B C ℓ, ⊢_ℓ Π⋆_ℓ A, B ⦂ C
                            -> ( ⊢_ℓ A ⦂ ⋆_ℓ) * (ℵ_ x ⦂ A, ⊢_ℓ B ⟨↜ x⟩ ⦂ ⋆_ℓ).
  move=> A B C ℓ H. dependent induction H.
  - repeat split; eauto using beta_equiv_refl.
  - case: (IHtc1 A B ltac:(eauto)). intros; subst; repeat split; eauto.
Qed.

Lemma tc_strip_pi_kind : forall A B C ℓ, ⊢_ℓ Π□_ℓ A, B ⦂ C
                            -> ( ⊢_(ℓ.+1) A ⦂ ⋆_(ℓ.+1)) * (ℵ_ x ⦂ A, ⊢_ℓ B ⟨↜ x⟩ ⦂ □_ℓ).
  move=> A B C ℓ H. dependent induction H.
  - repeat split; eauto using beta_equiv_refl.
  - case: (IHtc1 A B ltac:(eauto)). intros; subst; repeat split; eauto.
Qed.

Lemma tc_lower : forall ℓ t A, ⊢_ℓ t ⦂ A -> forall n, n <= ℓ -> ⊢_(ℓ - n) ⇓_n t ⦂ ⇓_n A.
  move=> ℓ t A H.
  dependent induction H=> //=; intros.
  - rewrite lift_lower_merge_to_lift //=. eapply tc_constructor; eauto.
  - eapply tc_constructor; eauto.
    exists ℵ₁. rewrite lower_canonize. intros. repeat rewrite open_fvar_lower. eauto. erewrite tc_tm_base; last eauto; lia.
  - eapply tc_constructor; eauto.
    rewrite -subSn //; eauto.
    exists ℵ₁. rewrite lower_canonize. intros. repeat rewrite open_fvar_lower. eauto. erewrite tc_tm_base; last eauto; lia.
  - eapply tc_constructor; eauto.
    exists ℵ₁. rewrite lower_canonize. intros. repeat rewrite open_fvar_lower. eauto.
    bind* (tc_strip_pi_type H) noeqn. repeat simplify_with prod.
    erewrite tc_tm_base; last eauto. lia.
  - eapply tc_constructor; eauto.
    exists ℵ₁. rewrite lower_canonize. intros. repeat rewrite open_fvar_lower. eauto.
    bind* (tc_strip_pi_kind H) noeqn. repeat simplify_with prod.
    erewrite tc_tm_base; last eauto. lia.
  - rewrite -open_lower_lower. eapply tc_constructor; eauto.
    move: (tc_ty_base H); simpl; lia.
    move: (tc_tm_base H0); simpl; lia.
  - rewrite -open_lower_lower. eapply tc_constructor; try rewrite -subSn; eauto.
    move: (tc_ty_base H); simpl; lia.
    move: (tc_tm_base H0); simpl; lia.
  - eapply tc_constructor; eauto.
    move: (tc_ty_wf H) (tc_tm_wf H0)=> /base_wf ? /base_wf ?.
    case: s0.
    left; eapply multistep_lower. done. rw. eauto. done.
    right; eapply multistep_lower. done. rw. eauto. done.
Qed.

Theorem tc_rebase : forall ℓ t A, ⊢_ℓ t ⦂ A -> forall ℓ', ⊢_ℓ' rebase t ℓ' ⦂ rebase A ℓ'.
  unfold rebase; intros. rewrite (tc_base_eq X). simpl_cmp.
  (given (ℓ' = ∥ A ∥ - (∥ A ∥ - ℓ')) by lia)=>  {1}->.
  rewrite {1}(tc_ty_base X). eapply tc_lower; eauto. rewrite {1}(tc_ty_base X). lia.
  Search "maxn".
  (given (ℓ' = ∥ A ∥ + (ℓ' - ∥ A ∥)) by lia)=>  {1}->.
  rewrite {1}(tc_ty_base X). eapply tc_lift; eauto.
Qed.

Lemma lc_incremented_by_open (a : fvar) : forall (x : tm)  i,  lc_tm i (x ⟨ i ↜ a ⟩) -> lc_tm i.+1 x.
  autounfold. elim=> //= *; first open_solve; apply/andP; revert_top=> /andP; case=> *; split; eauto.
Qed.

Lemma local_closedness_incremented_by_open i (a : fvar) : forall (x : tm),  i ≻ x ⟨ i ↜ a ⟩ -> i.+1 ≻ x.
  move=> ?; move/local_closedness_implies_lc;
  move=> *; apply lc_implies_local_closedness; eapply lc_incremented_by_open; eauto.
Qed.

Lemma tc_implies_local_closedness {ℓ t A} : ⊢_ℓ t ⦂ A -> 0 ≻ t.
  elim=> //= *; eapply lc_implies_local_closedness; try apply/andP; intuition; apply local_closedness_implies_lc; eauto.
  eapply local_closedness_incremented_by_open; use_hypothesis; eapply unfinite_annotated_box.
  eapply local_closedness_incremented_by_open; use_hypothesis; eapply unfinite_annotated_box.
  revert_top. move/local_closednessP=> /= /andP [] /local_closednessP ? /local_closednessP ?; eauto.
  eapply local_closedness_incremented_by_open; use_hypothesis; eapply unfinite_annotated_box.
  revert_top. move/local_closednessP=> /= /andP [] /local_closednessP ? /local_closednessP ?; eauto.
  eapply local_closedness_incremented_by_open; use_hypothesis; eapply unfinite_annotated_box.
Qed.

Local Hint Resolve tc_implies_local_closedness : core.

(* Theorem tc_hsubstitution : forall ℓ t A, ⊢_ℓ t ⦂ A -> forall ℓ' u B, ⊢_ℓ' u ⦂ B -> forall x, ⊢_ℓ t [h| tvar x B ≔ u  ] ⦂ A [h| tvar x B ≔ u ]. *)
(*   move=> ℓ t A. *)
(*   elim=> //=; intros; eauto. *)
(*   - repeat open_solve; try simplify; rewrite not_hfv_implies_elim_hsubst; eauto; *)
(*       try rewrite rebase_canonize lift_rebase add0n; *)
(*       try eapply annotation_noncyclic_hfv_lift. *)
(*       eapply tc_rebase; eauto. *)
(* Admitted. *)
(*  *)
(* Theorem tc_substitution : forall ℓ t A, ⊢_ℓ t ⦂ A -> forall ℓ' u B, ⊢_ℓ' u ⦂ B -> forall x, tvar x B ∉ hfvt_tm t -> tvar x B ∉ hfvt_tm A *)
(*                        -> ⊢_ℓ t [s| tvar x B ≔ u  ] ⦂ A [s| tvar x B ≔ u ]. *)
(*   move=> *. do 2 rewrite -hsubst_to_subst //=. eapply tc_hsubstitution; eauto. *)
(* Qed. *)

(* Lemma subst_intro : forall t x y A, (mk_fvar x A) ♯ t -> forall n, (t ⟨ n ↜ mk_fvar x A ⟩) [s| mk_fvar x A ≔ mk_fvar y A] = (t ⟨ n ↜ mk_fvar y A ⟩). *)
(*  *)
(* Theorem tc_rename : forall ℓ t A, forall x B, ⊢_ℓ t ⟨↜ tvar x B⟩ ⦂ A *)
(*                           -> forall ℓ', ⊢_ℓ' B ⦂ ⋆_ℓ' *)
(*                           -> tvar x B ∉ hfvt_tm t *)
(*                           -> forall y, tvar y B ∉ hfvt_tm t -> ⊢_ℓ t ⟨↜ tvar y B⟩ ⦂ A. *)
(*   intros. *)
(*   move: (tc_hsubstitution X (tc_var y ℓ' (tc_rebase X0 0)) x). *)
(*   rewrite open_hsubst_is_hsubst_open. *)


(********************************************************************************)
(********************************************************************************)
(********************************************************************************)
(********************************************************************************)
(********************************************************************************)
(********************************************************************************)
(********************************************************************************)
(********************************************************************************)

(* Section LevelVar. *)
(*   Variable (op : lvl -> lvl -> lvl). *)
(*  *)
(*   Fixpoint level_var (v : fvar) (t : tm): option lvl := *)
(*     match t with *)
(*     | tm_sort s      => None *)
(*     | ♭_n ℓ'         => None *)
(*     | x ^^_ℓ A       => if (mk_fvar x A)  == v then Some ℓ else None *)
(*     | t $_s u        => *)
(*         match level_var v t, level_var v u with *)
(*         | None, None => None *)
(*         | Some x, None => Some x *)
(*         | None, Some x => Some x *)
(*         | Some x, Some y => Some (op x y) *)
(*         end *)
(*     | tm_abs b s t u => *)
(*         match level_var v t, level_var v u with *)
(*         | None, None => None *)
(*         | Some x, None => Some x *)
(*         | None, Some x => Some x *)
(*         | Some x, Some y => Some (op x y) *)
(*         end *)
(*     end. *)
(* End LevelVar. *)
(*  *)
(* Notation height_var := (level_var maxn). *)
(* Notation depth_var  := (level_var minn). *)
(*  *)
(* Lemma level_var_none_freshness {op} : forall t x, level_var op x t = None -> x ♯ t. *)
(*   elim=> //=; intros; autounfold=> //=; first repeat open_solve; *)
(*   f_equal; revert_top; case E1: (level_var _ _ _); case E2: (level_var _ _ _); immediate. *)
(* Qed. *)
(*  *)
(* Lemma freshness_level_var_none {op} : forall t x, x ♯ t -> level_var op x t = None. *)
(*   elim=> //=; intros; revert_top; autounfold; first repeat open_solve; *)
(*   case=> //= *; repeat rw; immediate; eauto using freshness_elim_close. *)
(* Qed. *)
(*  *)
(*  *)
(* Definition ctx : Type := seq tm. *)
(*  *)
(* Inductive is_in_at (a : tm): ctx -> nat -> Type := *)
(*   | is_in_at_here  : forall {Γ}, is_in_at a (a :: Γ) 0 *)
(*   | is_in_at_there : forall {Γ} {b} {n}, is_in_at a Γ n -> is_in_at a (b :: Γ) (n.+1). *)
(*  *)
(* Lemma is_in_at_functional : forall {n Γ A B}, is_in_at A Γ n -> is_in_at B Γ n -> A = B. *)
(*   elim=> //=; intros. *)
(*   by do 2 simplify_with is_in_at. *)
(*   inversion X; subst. inversion X0; subst; eapply H; eauto. *)
(* Qed. *)
(*  *)
(* Inductive scoped : ctx -> tm -> Type := *)
(*   | scoped_type : forall ℓ, scoped Γ *)
(*  *)
(*  *)
(* Fixpoint degree (ctx : degree_ctx) (t : tm): lvl := *)
(*   match t with *)
(*   | ⋆_ℓ   => ℓ + 2 *)
(*   | □_ℓ  => ℓ + 3 *)
(*   | ♭_n ℓ => ℓ + (nth 0 ctx n - 1) *)
(*   | (@tm_fvar ℓ A _) => ℓ + (degree nil A - 1) *)
(*   | t $__ u          => degree ctx t *)
(*   | tm_abs _ _ t u   => degree (degree ctx t :: ctx) u *)
(*   end. *)
(*  *)
(* Lemma degree_lift : forall t ℓ, forall Γ, degree Γ (⇑_ℓ t) = (degree Γ t) + ℓ. *)
(* Admitted. *)
(*  *)
(* Lemma degree_open : forall B, forall A Γ x, length Γ ≻ B -> degree (degree Γ A :: Γ) B = degree Γ (B ⟨ ↜ mk_fvar x A ⟩). *)
(*   elim=> //=; intros. *)
(* Admitted. *)
(*  *)
(* Lemma degree_tc : forall t A ℓ , ⊢_ℓ t ⦂ A -> forall Γ, degree Γ t = degree Γ A - 1. *)
(*   move=> t A ℓ. *)
(*   elim=> //=; intros. *)
(*   - lia. *)
(*   - destruct s; rewrite degree_lift; rw; lia. *)
(*   - generate_tvar x A0. inst. *)
(*  *)
(* Lemma degree_renaming : forall t x y A B, degree (canonize A) = degree (canonize B) -> forall n, degree (t ⟨n ↜ tvar x A ⟩) = degree (t ⟨n ↜ tvar y B ⟩). *)
(*   autounfold. move=> t //=; induction t using wf_tm_open_ind; dependent destruction t; intros; simp degree. *)
(*   - destruct s; simpl; simp degree; lia. *)
(*   - simpl. repeat open_solve. do 2 rewrite degree_equation_3. simpl. by rw. *)
(*   - done. *)
(*   - simpl. simp degree. autounfold. eapply H. unfold ltof. simpl. lia. done. *)
(*   - simpl. simp degree. eapply H. unfold ltof. simpl. lia. done. *)
(* Qed. *)
(*  *)
(* Admitted. *)
(*  *)
(* Lemma degreep_lift : forall t ℓ x, degreep (⇑_ℓ t) x -> degreep t (x - ℓ). *)
(* Admitted. *)
(*  *)
(*  *)
(* Lemma degree_tc : forall t A ℓ , ⊢_ℓ t ⦂ A -> forall ℓt, degreep t ℓt -> forall ℓA, degreep A ℓA -> ℓt = ℓA - 1. *)
(*   move=> t A ℓ. *)
(*   elim=> //=; intros. *)
(*   - repeat simplify using degreep. lia. *)
(*   - move: (degreep_lift X0)=> ?. inversion X; subst. *)
(*     destruct s; move: (tc_ty_base t0) => //=; subst_top. rewrite -(H (ℓA - ℓ0)). *)
(*   - lia. *)
(*   - rewrite degree_lift. *)
(*     destruct s; move: (tc_ty_base t0) => //=; subst_top; rw; simp degree; lia. *)
(*   - simp degree in H0. *)
(*     generate_tvar x A0. *)
(*     inst. *)
(*     inst. revert_top. simp degree=> <-. *)
(*  *)
(*  *)
(*  *)
(*  *)
(*  *)
(*  *)
(*  *)
(*  *)
(*  *)
(* Fixpoint open_lvl_tm (i : nat) (ℓ : lvl) (v : fvar) (t : tm) : tm := *)
(*   match t with *)
(*   | tm_sort s      => tm_sort s *)
(*   | ♭_n ℓ'         => if (n == i) && (ℓ' == ℓ) then tm_fvar ℓ  else ♭_n ℓ' *)
(*   | tm_fvar ℓ _ x  => tm_fvar ℓ x *)
(*   | t $_s u        => (open_tm i v t) $_s (open_tm i v u) *)
(*   | tm_abs b s t u => tm_abs b s (open_tm i v t) (open_tm i.+1 v u) *)
(*   end. *)
(*  *)
(* Notation open_tm_tm   := (open_tm (fun x ℓ => rebase x ℓ)). *)
(* Notation open_tm_fvar := (open_tm (fun x ℓ => fvar_as_tm ℓ x)). *)
(*  *)
(* Notation "M ⟨ k ↜≔ N ⟩" := (open_tm_tm k N M) (at level 10, left associativity) : ln_scope. *)
(* Notation "M ⟨   ↜≔ N ⟩" := (open_tm_tm 0 N M) (at level 10, left associativity) : ln_scope. *)
(*  *)
(* Fixpoint close_tm (i : nat) (v : fvar) (t : tm) : tm := *)
(*   match t with *)
(*   | tm_sort s      => tm_sort s *)
(*   | ♭_n ℓ          => ♭_n ℓ *)
(*   | x ^^_ℓ A       => if (mk_fvar x A) == v then ♭_i ℓ else x ^^_ℓ A *)
(*   | t $_s u        => (close_tm i v t) $_s (close_tm i v u) *)
(*   | tm_abs b s t u => tm_abs b s (close_tm i v t) (close_tm i.+1 v u) *)
(*   end. *)
(*  *)
(* Lemma open_fvar_idempotent : *)
(*   (forall X i a b, open_tm_fvar i a (open_tm_fvar i b X) = open_tm_fvar i b X). *)
(*   elim=> //=; obvious; repeat open_solve. *)
(* Qed. *)


