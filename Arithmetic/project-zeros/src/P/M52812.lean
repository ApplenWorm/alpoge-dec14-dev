module

public import P.M29847
public import P.M42083
public import P.M49936
public import P.M54848
public import P.M62688
public import P.M08693
public import P.M78848

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w831772

theorem w498609 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (F : w831772 A k) (a H : ℕ) (c : w569116 A.M)
    (κ : ℝ) (b : ℕ) (a' : Fin k → A.M.F),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 0 < κ → 1 ≤ b → b ∣ 2 * F.w669257 →
      (1 / k : ℝ) * ∑ w, d.D (F.E.v892529 (v385319 (F.v749107 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.w931005 +
          6 * (2 * F.w669257 : ℕ) * ∑ v, F.w156585 v * w310104 c (F.E.g v) κ b (F.E.z v) (a' v) +
          2 * (2 * F.w669257 : ℕ) / (κ * b) * ∑ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
            F.w415796 v ℓ * w883580.v166931 ℓ c (F.node v : ZMod ℓ) b +
          C * k * (2 * F.w669257 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.w669257 : ℕ) * Real.log (2 * a * H * k * (2 * F.w669257 : ℕ)) := by
  obtain ⟨C, hC⟩ := w616870
  refine ⟨C, fun A d k F a H c κ b a' ha hH hn hu hκ hb w457901 => ?_⟩
  have w125219 : ∀ v ℓ, 0 ≤ F.w415796 v ℓ := fun v ℓ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  obtain ⟨θ, w965683, w511358, hθ⟩ := v821188.w869635 c hκ hb F.w669257 F.node (fun v ℓ => F.w415796 v ℓ) w125219
    (fun v => w339620.w473136 (F.w739387 v).natAbs)
  have hdisc : ∀ v, F.w739387 v ≠ 0 := by
    intro v
    unfold w831772.w739387 w831772.w313477
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro w hw
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hw (F.inj h).symm
  have hΛ : ∀ v, 0 ≤ F.w156585 v := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hdisc v))
  have hB : Antitone (w338620 c κ F.w669257 θ) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact c.anti (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hfin : ∀ i, (w338620 c κ F.w669257 θ i).w015542 := fun i => c.deg _
  have hloc := F.w717618 d hb w457901 hB hfin
  have w359813 := hC A d k F a H ha hH hn hu
  have hz : ∀ v, w327685 (F.E.z v) F.w669257 := fun v => by
    have h := F.E.int v
    rwa [F.w282092 v] at h
  have w409173 : ∀ v, _ := fun v => w977826 A.mass c (F.E.det v) hκ hb w457901 w965683 w511358 (hz v) (a' v)
  have hΔ : ∀ v, 0 ≤ w310104 c (F.E.g v) κ b (F.E.z v) (a' v) := fun v => by
    unfold w310104
    positivity
  have hR : (0 : ℝ) ≤ ((2 * F.w669257 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ∑ v, F.w156585 v * w225675 (F.w846178 v) ^ 2 ≤ w243430 F.w669257 b (w338620 c κ F.w669257 θ) * ∑ v, F.w156585 v +
      2 * ((2 * F.w669257 : ℕ) : ℝ) * ∑ v, F.w156585 v * w310104 c (F.E.g v) κ b (F.E.z v) (a' v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := mul_le_mul_of_nonneg_left (w409173 v).2 (hΛ v)
    have hzs : F.w846178 v = (F.E.z v).v933416 F.w669257 := rfl
    rw [hzs]
    nlinarith [h]
  have h2 : 2 * ((2 * F.w669257 : ℕ) : ℝ) * ∑ v, F.w156585 v * F.delta b (w338620 c κ F.w669257 θ) v ≤
      2 * ((2 * F.w669257 : ℕ) : ℝ) * ∑ v, F.w156585 v * w310104 c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w409173 v).1 (hΛ v))
      (by positivity)
  have h3 : 0 ≤ ((2 * F.w669257 : ℕ) : ℝ) * ∑ v, F.w156585 v * w310104 c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_nonneg hR (Finset.sum_nonneg fun v _ => mul_nonneg (hΛ v) (hΔ v))
  have h4 := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ 2 * ((2 * F.w669257 : ℕ) : ℝ))
  have h5 : 2 * ((2 * F.w669257 : ℕ) : ℝ) * ((∑ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
        F.w415796 v ℓ * w883580.v166931 ℓ c (F.node v : ZMod ℓ) b) / (κ * b)) =
      2 * ((2 * F.w669257 : ℕ) : ℝ) / (κ * b) * ∑ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
        F.w415796 v ℓ * w883580.v166931 ℓ c (F.node v : ZMod ℓ) b := by ring
  linarith [w359813, hloc, h1, h2, h3, h4, h5]

theorem w202334 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (F : w831772 A k) (a H : ℕ) (k' : ℕ)
    (D' : w904492.v999155 A.M k') (b : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.w669257 →
    (∀ v, D'.w932892 (w110438 (F.E.g v))) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.v892529 (v385319 (F.v749107 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.w931005 +
          6 * (2 * F.w669257 : ℕ) * ∑ v, F.w156585 v *
            (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 (F.E.g v))) + b) +
          2 * (2 * F.w669257 : ℕ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ w339620.w473136 (F.w739387 v).natAbs,
            F.w415796 v ℓ * w883580.v166931 ℓ D'.v565840 (F.node v : ZMod ℓ) b +
          C * k * (2 * F.w669257 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.w669257 : ℕ) * Real.log (2 * a * H * k * (2 * F.w669257 : ℕ)) := by
  obtain ⟨C, hC⟩ := w498609
  refine ⟨C, fun A d k F a H k' D' b ha hH hn hu hk' hb w457901 hoff => ?_⟩
  have w532320 : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have h := hC A d k F a H D'.v565840 (k' : ℝ) b (fun v => ((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 (F.E.g v)))
    ha hH hn hu w532320 hb w457901
  have w432456 : ∀ v, w310104 D'.v565840 (F.E.g v) (k' : ℝ) b (F.E.z v)
      (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 (F.E.g v))) =
        2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 (F.E.g v))) + b := by
    intro v
    unfold w310104
    have hc := v375591.w642300 A.mass D' hk' (F.E.det v) (hoff v)
    push_cast at hc ⊢
    rw [hc]
    ring
  simp only [w432456] at h
  exact h

end w831772

end w920300.w403676
