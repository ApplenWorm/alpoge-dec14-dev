module

public import P.M03255
public import P.M92030
public import P.M81776

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w356819
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P]
  (F : Flat) (s G : ℝ)

private theorem w523742 (t : v879065 B) (u : v879065 A) (t' : v879065 B') (u' : v879065 A')
    (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (v796793 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) *
          u'.T α fun l => z (.inr (.inr l)) := by
  simp only [v796793, v879065.mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem w321522 (t : v879065 B) (u : v879065 A) (t' : v879065 B') (u' : v879065 A') (k : B → A → ℚ)
    (k' : B' → A' → ℚ) :
    (v796793 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (v796793 s t u k).ex F G * (v796793 s t' u' k').ex F G := by
  rw [← w930260.w354129 F]
  refine w930260.w380113 F G ?_ ?_ <;>
    refine w930260.w671985.w071958 (Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr))
      (by rintro ((_ | _) | (_ | _)) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with (_ | _) | (_ | _) <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact w523742 ..
    | exact Eq.symm (w523742 s t u t' u' k k' _)
    | (erw [w190916.w974871, w008458, w008458, w008458, v879065.w974871, v879065.w974871]
       exact add_add_add_comm ..)

theorem w094048 [Nonempty A] [Nonempty B] :
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) *
      Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [← Real.exp_add, Fintype.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  congr 1
  ring

theorem w661773 [IsEmpty A] (t u : v879065 A) : (v908891 s t u).ex F G = 0 :=
  w930260.w045268 F G (funext fun _ => Fintype.sum_empty _)

theorem w845403 (t u : v879065 A) :
    v908891 s t u = (v796793 s t u fun β α => w344779 (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem w657224 {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → v879065 A) (a : ι → v879065 A)
    (m : Matrix κ ι ℚ) :
    w482381 s b a m = (v796793 s (v879065.w683382 b) (v879065.w683382 a) fun β α => w344779 (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (v796793 s (v879065.w683382 b) (v879065.w683382 a) k).up (-(s * Real.log (Fintype.card A))))
    (funext fun _ => funext fun _ => w184558 _)

theorem w462091 (t u : v879065 A) (t' u' : v879065 B) :
    (v908891 s (t.mul t') (u.mul u')).ex F G = (v908891 s t u).ex F G * (v908891 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [w661773 F s G, w661773 F s G t u, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [w661773 F s G, w661773 F s G t' u', mul_zero]
  have hk : (fun β α : A × B => w344779 (β = α)) = fun β α => w344779 (β.1 = α.1) * w344779 (β.2 = α.2) :=
    funext fun _ => funext fun _ => (congrArg w344779 (propext Prod.ext_iff)).trans (w171781 _ _)
  rw [w845403, w845403, w845403, w930260.w079485, w930260.w079485, w930260.w079485, hk,
    w321522 F s G t u t' u' (fun β α => w344779 (β = α)) fun β α => w344779 (β = α), w094048]
  ring

theorem w653808 (Y : P → w930260) : (w190916.v361912 Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · rw [w930260.w668142 F G (w190916.v666559 h), w190916.w569598 F Y h,
      Finset.sum_div, Real.exp_sum]
    exact prod_congr rfl fun p _ => (w930260.w668142 F G (h p)).symm
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    rw [w930260.w045268 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun hp _)),
      prod_eq_zero (mem_univ p) (w930260.w045268 F G hp)]

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, v879065 (ℬ p)) (u : ∀ p, v879065 (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem w070007 (z) :
    (v796793 s (v879065.v361912 t) (v879065.v361912 u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) *
      (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  simp only [v796793, v879065.v361912]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]

private theorem w667674 (K) (z) : (v796793 s (v879065.v361912 t) (v879065.v361912 u) K).v764731 z =
    ∑ p, ((t p).v764731 (fun l => z (.inl ⟨p, l⟩)) + (u p).v764731 fun l => z (.inr ⟨p, l⟩)) :=
  (w008458 ..).trans <|
    (congrArg₂ (· + ·) (v879065.w856518 ..) (v879065.w856518 ..)).trans sum_add_distrib.symm

private theorem w354957 (z) : (w190916.v361912 fun p => v796793 s (t p) (u p) (k p)).v764731 z =
    ∑ p, ((t p).v764731 (fun l => z ⟨p, .inl l⟩) + (u p).v764731 fun l => z ⟨p, .inr l⟩) :=
  (w190916.w856518 ..).trans (sum_congr rfl fun _ _ => w008458 ..)

theorem w084808 : (v796793 s (v879065.v361912 t) (v879065.v361912 u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (v796793 s (t p) (u p) (k p)).ex F G := by
  rw [← w653808]
  refine w930260.w380113 F G
    (w930260.w671985.w071958 (fun v => v.2.map (Sigma.mk v.1) (Sigma.mk v.1) :
        (Σ p, (t p).L ⊕ (u p).L) → (Σ p, (t p).L) ⊕ (Σ p, (u p).L))
      (by rintro ⟨_, _ | _⟩ <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _ | _⟩ <;> exact x) (fun z => ?_) fun z _ => le_of_eq ?_)
    (w930260.w671985.w071958 (Sum.elim (fun v => ⟨v.1, .inl v.2⟩) fun v => ⟨v.1, .inr v.2⟩ :
        (Σ p, (t p).L) ⊕ (Σ p, (u p).L) → Σ p, (t p).L ⊕ (u p).L)
      (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_)
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact w070007 ..
    | exact Eq.symm (w070007 s t u k _)
    | (simp only [w667674, w354957] <;> rfl)

theorem w916196 (h : ∀ p, Nonempty (𝒜 p)) :
    Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod,
    Real.log_prod fun p _ => Nat.cast_ne_zero.2 (@Fintype.card_ne_zero _ _ (h p)),
    ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem w353526 (t u : ∀ p, v879065 (𝒜 p)) :
    (v908891 s (v879065.v361912 t) (v879065.v361912 u)).ex F G = ∏ p, (v908891 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · have hk : (fun β α : (∀ p, 𝒜 p) => w344779 (β = α)) = fun β α => ∏ p, w344779 (β p = α p) :=
      funext fun _ => funext fun _ => (congrArg w344779 (propext funext_iff)).trans (w091010 _)
    rw [w845403, w930260.w079485, hk, w084808 F s G t u fun p β α => w344779 (β = α),
      w916196 s G h, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [w845403, w930260.w079485]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have : IsEmpty (𝒜 p) := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := isEmpty_pi.2 ⟨p, this⟩
    rw [w661773 F s G,
      prod_eq_zero (mem_univ p) (w661773 F s G (t p) (u p))]

end w357961.v174784.w356819
