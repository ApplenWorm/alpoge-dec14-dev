import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w023561 {Ω ι : Type} [Field Ω] [Fintype ι] (b : Valuation Ω ℝ≥0) (m : Matrix ι ι Ω)
    (h : ∀ i j, b (m i j - if j = i then 1 else 0) < 1) (i : ι) :
    ∃ c : ι → Ω, (∀ k, b (c k) ≤ 1) ∧ ∀ j, ∑ k, c k * m k j = if j = i then 1 else 0 := by
  have key : ∀ c : ι → Ω, ∃ j, ∀ k, b (c k) ≤ b (m.vecMulLinear c j) := fun c => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => b (c k)) ⟨i, Finset.mem_univ _⟩
    refine ⟨j, fun k => (hj k (Finset.mem_univ _)).trans ?_⟩
    by_cases h0 : b (c j) = 0
    · simp [h0]
    refine (b.map_eq_of_sub_lt ?_).ge
    have : m.vecMulLinear c j - c j = ∑ k, c k * (m k j - if j = k then 1 else 0) := by
      simp [mul_sub, Matrix.vecMul, dotProduct]
    rw [this]
    refine b.map_sum_lt h0 fun k _ => ?_
    rw [map_mul]
    exact (mul_le_mul_left (hj k (Finset.mem_univ _)) _).trans_lt
      (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr h0) (h k j))
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero m.vecMulLinear).mpr
    fun c hc => funext fun k => by
      obtain ⟨j, hj⟩ := key c
      simpa [hc] using hj k) fun j => if j = i then 1 else 0
  obtain ⟨j, hj⟩ := key c
  refine ⟨c, fun k => (hj k).trans ?_, fun j => congrFun hc j⟩
  rw [hc]
  dsimp only
  split_ifs <;> simp

theorem w566903 : w392872 := by
  intro T hb hI h1 h2 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS n hn E hE β hβ
  have w283160 := hb L Ω F t₀ hB X b S M hM.pre n
  choose l l1 w079641 using fun γ : E => h1 L Ω F t₀ hB X b S M hM.pre γ.1 (Finset.mem_filter.mp (hE.1 γ.2)).1
  choose s s1 s2 using fun γ : E => (h2 L Ω F t₀ hB hg X b S M hM hS n).2.1 hn E hE.1
    (fun β h => (hE.2 β (hE.1 h)).mp h) fun β' => if β' = γ.1 then 1 else 0
  obtain ⟨c, c1, c2⟩ := w023561 b.1 (fun i j : E => l j (s i * M.gen X j ^ n)) (fun i j => by
    have := (w079641 j _ ((w283160.1 _).mp (s1 i) j)).1
    rw [show M.ev j (s i * M.gen X j ^ n) = _ from s2 i j j.2] at this
    by_cases h : j = i
    · simpa [h] using this
    · simpa [h, mt Subtype.ext h] using this) ⟨β, hβ⟩
  have m := w283160.2.2.1 (w656315 Finset.univ _ fun k _ => w872667 (c1 k) (w173369 (s1 k)))
  refine ⟨_, m, fun γ hγ => (w079641 ⟨γ, hγ⟩ _ ((M.ring T.w537204.w482450 γ).sub_mem ((w283160.1 _).mp m γ) (by
    split_ifs <;> simp))).2.mpr ?_⟩
  have := c2 ⟨γ, hγ⟩
  simp only [Finset.sum_mul, map_sub, map_sum, smul_mul_assoc, map_smul, smul_eq_mul, this, Subtype.mk.injEq]
  split_ifs <;> simp [l1]

end w439130.w893729.Loc
