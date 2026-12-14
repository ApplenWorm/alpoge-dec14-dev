import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

theorem w457199 : w404269 := by
  intro T K _ _ _ X s b hb v β N w r p e w573381 hN h1 p0 p1 hw hi hs lo up
  have cs : ∀ {c ρ μ}, 0 < ρ → v930162 β X.x c ρ μ → ∀ a, μ (algebraMap w687479 K a) = β a := fun {c ρ μ} hρ hμ a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly w687479 β c ρ hρ).const] at this
    exact_mod_cast this
  have mem : ∀ a : Fin r → w687479, ∑ j, a j • e j ∈ X.R w 0 := fun a =>
    hs.le (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have ho := T.w475112 w687479 K X s b hb v v.nonneg v.map_zero v.map_mul w
  have one : ∀ a : Fin r → w687479, (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → 1 ≤ w482155 v X b w (∑ j, a j • e j) :=
    fun a a1 a2 => by
    by_contra! h
    have q0 : 0 < v p := v.pos (by exact_mod_cast p0)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one q0 h
    have w450000 : k ≠ 0 := fun h' => by
      rw [h', pow_zero] at hk
      linarith
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : w687479) (Nat.pos_of_ne_zero w450000)
    rw [← hl, map_pow] at hk p1 q0
    have w702372 : 0 < v l := (v.nonneg l).lt_of_ne fun h' => by simp [← h', w450000] at q0
    obtain ⟨V, v1, v2⟩ := up a (Finset.univ.image fun i => X.x - algebraMap w687479 K (b i)) a1 a2
    obtain ⟨i, m⟩ := T.w868626 w687479 K X s b hb β N w V hN (by rw [w573381] at h1; exact NNReal.coe_eq_one.mp h1)
      (fun c => (v1 c).trans (by rw [w573381]; exact NNReal.coe_le_one)) _ (Submodule.smul_mem _ l⁻¹ (mem a)) (by
        rw [← w573381, (ho _ (mem a) _).2.2, map_inv₀]
        exact inv_mul_le_one_of_le₀ (lt_of_pow_lt_pow_left₀ k w702372.le hk).le w702372.le)
    have w085608 : ∑ j, a j • e j ≠ 0 := fun h' => by
      obtain ⟨j, hj⟩ := a2
      simp [Fintype.linearIndependent_iff.mp hi a h' j] at hj
    have x0 : X.x - algebraMap w687479 K (b i) ≠ 0 := sub_ne_zero.mpr fun h' =>
      (T.w308158 w687479 K X s b hb).1 (h' ▸ isAlgebraic_algebraMap _)
    have := V.mul_mem _ _ m (v2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero, Algebra.smul_def] at this
    have := (v1 l⁻¹).mp (by convert this using 1; rw [div_pow, one_pow]; field_simp)
    rw [map_inv₀, inv_le_one₀ w702372] at this
    exact (one_le_pow₀ this).not_gt p1
  refine ⟨hs, fun a => ?_⟩
  rw [Real.exp_zero, one_mul, one_mul]
  have s0 : 0 ≤ ⨆ i, v (a i) := Real.iSup_nonneg fun i => v.nonneg _
  refine ⟨Real.iSup_le (fun i => ?_) (ho _ (mem a) 0).2.1, Real.iSup_le (fun π => ?_) s0⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => v (a j)) ⟨i, Finset.mem_univ _⟩
    refine (hj i (Finset.mem_univ _)).trans ?_
    by_cases a0 : a j = 0
    · simpa [a0] using (ho _ (mem a) 0).2.1
    have := one (fun k => (a j)⁻¹ * a k) (fun k => by
      rw [map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hj k (Finset.mem_univ _)) (v.nonneg _)) ⟨j, by simp [a0]⟩
    simp only [mul_smul, ← Finset.smul_sum] at this
    rwa [(ho _ (mem a) _).2.2, map_inv₀, one_le_inv_mul₀ (v.pos a0)] at this
  · rcases (v.nonneg (b π.1 - b π.2)).eq_or_lt with h | h
    · rwa [w648733, ← h, zero_div, zero_pow hw.ne', mul_zero]
    obtain ⟨μ, m1, w066881⟩ := T.w141777 w687479 K X s b hb β _ _ (mem a) (b π.1) _ h
    rw [← w573381] at w066881
    refine w066881.trans ((le_div_iff₀ (pow_pos h w)).mp (NNReal.coe_le_coe.mpr (μ.map_sum_le
      (g := ⟨_, div_nonneg s0 (pow_pos h w).le⟩) fun j _ => NNReal.coe_le_coe.mp ((le_div_iff₀ (pow_pos h w)).mpr ?_))))
    rw [Algebra.smul_def, map_mul, cs h m1, NNReal.coe_mul, mul_assoc]
    exact (mul_le_of_le_one_right (NNReal.coe_nonneg _) (lo j _ _ h μ m1)).trans
      ((congrFun w573381 _).ge.trans (le_ciSup (Finite.bddAbove_range fun i => v (a i)) j))

end w439130.w893729.v010040
