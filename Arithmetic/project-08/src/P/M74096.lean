module
public import P.M65051

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix ComplexConjugate
open scoped MatrixGroups

namespace w206263

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ}

def w202726 (w573381 : IsNonarchimedean v) : Subring ℂ where
  carrier := {z | ∃ a : L, (a : ℂ) = z ∧ v a ≤ 1}
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a * b, by simp, by rw [map_mul]; nlinarith [v.nonneg a, v.nonneg b]⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a + b, by simp, (w573381 a b).trans (max_le ha hb)⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨-a, by simp, by rwa [map_neg_eq_map]⟩

variable {p : ℕ} [Fact p.Prime]

theorem w275242 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]

theorem w936278 (t : ZMod p) :
    (ZMod.stdAddChar t : ℂ) * conj (ZMod.stdAddChar t : ℂ) = 1 := by
  rw [Complex.mul_conj', AddChar.norm_apply]; simp

theorem w710371 {z : ℂ} (hz : z ∈ w012249 p) : conj z ∈ w012249 p := by
  have hζ : conj (ZMod.stdAddChar (1 : ZMod p) : ℂ) = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) := by
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) * ZMod.stdAddChar (1 : ZMod p) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, w275242]
    calc conj (ZMod.stdAddChar (1 : ZMod p) : ℂ)
        = ((ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) * ZMod.stdAddChar (1 : ZMod p)) *
            conj (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by rw [h, one_mul]
      _ = _ := by rw [mul_assoc, w936278, mul_one]
  have hle : w012249 p ≤ (w012249 p).comap (starRingEnd ℂ) := by
    unfold w012249
    rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Subring.mem_comap, hζ]
    exact pow_mem (Subring.subset_closure (Set.mem_singleton _)) _
  exact hle hz

theorem w612828 {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : w106290 ρ)
    (g : SL(2, ZMod p)) (x y : ZMod p) (hz : ρ g x y ≠ 0) :
    ρ g x y * conj (ρ g x y) = (p : ℂ)⁻¹ ∨ ρ g x y * conj (ρ g x y) = 1 := by
  have hU : ∑ y, ρ g x y * conj (ρ g x y) = 1 := by
    have := congrFun (congrFun (hρ.1 g) x) x
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  by_cases hg : g 1 0 = 0
  · obtain ⟨c, -, hc⟩ := hρ.2.2.2 g hg
    right
    simp only [hc] at hU hz ⊢
    split_ifs at hz ⊢ with hy
    · simpa [hy, mul_mul_mul_comm, w341795, w936278] using hU
    · exact absurd rfl hz
  · obtain ⟨c, hc⟩ := hρ.2.2.1 g hg
    left
    simp only [hc, map_mul, mul_mul_mul_comm, w341795, w936278, mul_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul] at hU ⊢
    exact eq_inv_of_mul_eq_one_right hU

end w206263

open w206263 in
theorem w818465 : w206263 := by
  intro p _ ρ L v _ hρ w573381 hζ w710571 g x y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpL : v (p : L) = 1 := w710571 _ (by simp)
  have w663548 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ w202726 w573381 := by
    set w034203 : L := ⟨_, hζ⟩ with w901455
    refine ⟨w034203, rfl, ?_⟩
    have h : w034203 ^ p = 1 := Subtype.ext (by simpa [w901455] using w275242)
    have := congrArg v h
    rw [map_pow, v.map_one] at this
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).mp this).le
  have hint : w012249 p ≤ w202726 w573381 := by
    unfold w012249
    exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr w663548)
  have entry : ∀ z : ℂ, (p : ℂ) ^ 2 * z ∈ w012249 p → ∃ a : L, (a : ℂ) = z ∧ v a ≤ 1 := by
    intro z hz
    obtain ⟨a, ha, hva⟩ := hint hz
    refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
    · push_cast [ha]
      field_simp
    · rw [map_div₀, map_pow, hpL]
      simpa using hva
  obtain ⟨a, ha, hva⟩ := entry _ (hρ.2.1 g x y)
  refine ⟨a, ha, hva, fun hz => ?_⟩
  obtain ⟨b, hb, hvb⟩ := entry (conj (ρ g x y)) (by
    simpa using w710371 (hρ.2.1 g x y))
  have hab : v (a * b) = 1 := by
    rcases w612828 hρ g x y hz with h | h
    · have : a * b = (p : L)⁻¹ := Subtype.ext (by push_cast [ha, hb]; exact h)
      rw [this, map_inv₀, hpL, inv_one]
    · have : a * b = 1 := Subtype.ext (by push_cast [ha, hb]; exact h)
      rw [this, map_one]
  rw [map_mul] at hab
  nlinarith [v.nonneg a, v.nonneg b]

end w439130.v262029.v131027
