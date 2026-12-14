module

public import P.M03255
public import P.M92030
public import P.M81776

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w356819
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem w523742 (t : v879065 B) (u : v879065 A) (t' : v879065 B') (u' : v879065 A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (v796793 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem w655941 (t : v879065 B) (u : v879065 A) (t' : v879065 B') (u' : v879065 A') (K) (z) :
    (v796793 s (t.mul t') (u.mul u') K).v764731 z =
      (t.v764731 (fun l => z (.inl (.inl l))) + u.v764731 fun l => z (.inr (.inl l))) +
        (t'.v764731 (fun l => z (.inl (.inr l))) + u'.v764731 fun l => z (.inr (.inr l))) :=
  (w008458 ..).trans ((congrArg₂ (· + ·) (v879065.w974871 ..) (v879065.w974871 ..)).trans (add_add_add_comm ..))

private theorem w398796 (t : v879065 B) (u : v879065 A) (t' : v879065 B') (u' : v879065 A') (k k') (z) :
    ((v796793 s t u k).mul (v796793 s t' u' k')).v764731 z =
      (t.v764731 (fun l => z (.inl (.inl l))) + u.v764731 fun l => z (.inl (.inr l))) +
        (t'.v764731 (fun l => z (.inr (.inl l))) + u'.v764731 fun l => z (.inr (.inr l))) :=
  (w190916.w974871 ..).trans (congrArg₂ (· + ·) (w008458 ..) (w008458 ..))

theorem w321522 (t : v879065 B) (u : v879065 A) (t' : v879065 B') (u' : v879065 A') (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (v796793 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (v796793 s t u k).ex F G * (v796793 s t' u' k').ex F G := by
  rw [← w930260.w354129]
  refine w930260.w380113 F G ?_ ?_
  · refine w930260.w671985.w071958 (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact w523742 s t u t' u' k k' z
    · rw [w655941, w398796]
      rfl
  · refine w930260.w671985.w071958 (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((w523742 ..).trans rfl)
    · rw [w655941, w398796]
      rfl

theorem w094048 [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem w661773 [IsEmpty A] (t u : v879065 A) : (v908891 s t u).ex F G = 0 :=
  w930260.w045268 F G (funext fun _ => Fintype.sum_empty _)

theorem w845403 (t u : v879065 A) :
    v908891 s t u = (v796793 s t u fun β α => w344779 (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem w657224 {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → v879065 A) (a : ι → v879065 A) (m : Matrix κ ι ℚ) :
    w482381 s b a m = (v796793 s (v879065.w683382 b) (v879065.w683382 a) fun β α => w344779 (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (v796793 s (v879065.w683382 b) (v879065.w683382 a) k).up _) (funext₂ fun _ _ => w184558 _)

theorem w462091 (t u : v879065 A) (t' u' : v879065 B) :
    (v908891 s (t.mul t') (u.mul u')).ex F G = (v908891 s t u).ex F G * (v908891 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [w661773, w661773, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [w661773, w661773 F s G t', mul_zero]
  simp only [w845403, w930260.w079485, w094048, Prod.ext_iff, w171781]
  rw [w321522 F s G t u t' u' (fun β α => w344779 (β = α)) fun β α => w344779 (β = α), mul_mul_mul_comm]

theorem w653808 (Y : P → w930260) : (w190916.v361912 Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [w930260.w668142 F G (w190916.v666559 h), w930260.w668142 F G (h _), w190916.w569598 F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (w930260.w045268 F G (not_not.1 hp))]
    exact w930260.w045268 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, v879065 (ℬ p)) (u : ∀ p, v879065 (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem w070007 (z) : (v796793 s (v879065.v361912 t) (v879065.v361912 u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem w667674 (K) (z) : (v796793 s (v879065.v361912 t) (v879065.v361912 u) K).v764731 z =
    ∑ p, ((t p).v764731 (fun l => z (.inl ⟨p, l⟩)) + (u p).v764731 fun l => z (.inr ⟨p, l⟩)) :=
  (w008458 ..).trans ((congrArg₂ (· + ·) (v879065.w856518 ..) (v879065.w856518 ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem w354957 (z) : (w190916.v361912 fun p => v796793 s (t p) (u p) (k p)).v764731 z =
    ∑ p, ((t p).v764731 (fun l => z ⟨p, .inl l⟩) + (u p).v764731 fun l => z ⟨p, .inr l⟩) :=
  (w190916.w856518 ..).trans (sum_congr rfl fun _ _ => w008458 ..)

theorem w084808 : (v796793 s (v879065.v361912 t) (v879065.v361912 u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (v796793 s (t p) (u p) (k p)).ex F G := by
  rw [← w653808]
  refine w930260.w380113 F G ?_ ?_
  · refine w930260.w671985.w071958 (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact w070007 s t u k z
    · rw [w667674, w354957]
      rfl
  · refine w930260.w671985.w071958 (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((w070007 ..).trans rfl)
    · rw [w667674, w354957]
      rfl

theorem w916196 (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem w353526 (t u : ∀ p, v879065 (𝒜 p)) :
    (v908891 s (v879065.v361912 t) (v879065.v361912 u)).ex F G = ∏ p, (v908891 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [w845403, w930260.w079485, w916196 s G h, funext_iff, w091010, prod_mul_distrib]
    rw [w084808 F s G t u fun _ β α => w344779 (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [w661773, prod_eq_zero (mem_univ p) (w661773 ..)]

end w357961.v174784.w356819
