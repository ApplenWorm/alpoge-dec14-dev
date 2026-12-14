module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w944816
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

theorem v511322 : v121985 q (0 : K) = 0 := by
  simp [v121985]

theorem v755959 (x : K) : v121985 q (-x) = v121985 q x := by
  simp [v121985, Valuation.map_neg]

theorem w628587 (x y : K) : v121985 q (x - y) = v121985 q (y - x) := by
  rw [← neg_sub, v755959]

theorem v232594 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v121985 q (x * y) = v121985 q x + v121985 q y := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  simp only [v121985, map_mul, WithZero.log_mul hx' hy']
  ring

theorem w926864 (x : K) : v121985 q x⁻¹ = -v121985 q x := by
  simp [v121985, map_inv₀, WithZero.log_inv]

theorem w620740 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : v121985 q (x / y) = v121985 q x - v121985 q y := by
  rw [div_eq_mul_inv, v232594 q hx (inv_ne_zero hy), w926864]
  ring

theorem w219087 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (v121985 q x) (v121985 q y) ≤ v121985 q (x + y) := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  have hxy' : q.valuation K (x + y) ≠ 0 := by simpa using hxy
  have h := Valuation.map_add (q.valuation K) x y
  simp only [v121985]
  rcases le_total (q.valuation K x) (q.valuation K y) with hle | hle
  · rw [max_eq_right hle] at h
    have := (WithZero.log_le_log hxy' hy').2 h
    exact (min_le_right _ _).trans (by omega)
  · rw [max_eq_left hle] at h
    have := (WithZero.log_le_log hxy' hx').2 h
    exact (min_le_left _ _).trans (by omega)

def w775179 (n : ℤ) : AddSubgroup K where
  carrier := {x | x = 0 ∨ n ≤ v121985 q x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    right
    rcases hx with hx | hx
    · subst hx
      rcases hy with hy | hy
      · simp [hy] at hxy
      · simpa using hy
    rcases hy with hy | hy
    · subst hy
      simpa using hx
    by_cases hx0 : x = 0
    · subst hx0
      simpa using hy
    by_cases hy0 : y = 0
    · subst hy0
      simpa using hx
    exact (le_min hx hy).trans (w219087 q hx0 hy0 hxy)
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by simp [hx])
    · exact Or.inr (by rw [v755959]; exact hx)

theorem w332722 {n : ℤ} {x : K} : x ∈ w775179 q n ↔ x = 0 ∨ n ≤ v121985 q x := Iff.rfl

theorem w534520 {n n' : ℤ} (h : n ≤ n') : w775179 q n' ≤ w775179 q n := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem w368736 {n : ℤ} {x c : K} (hx : x ∈ w775179 q n) (hc : c ≠ 0) :
    x * c ∈ w775179 q (n + v121985 q c) := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  · exact Or.inr (by rw [v232594 q hx0 hc]; omega)

theorem w985051 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K)
    (hq : q ∈ P) : v711957 P n x q = {y | y - x ∈ w775179 q (n q)} := by
  ext y
  simp [v711957, hq, w332722, sub_eq_zero]

theorem w861951 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K)
    (hq : q ∈ P) : v711957 P n x q = v711957 P n y q ↔ x - y ∈ w775179 q (n q) := by
  rw [w985051 q n x hq, w985051 q n y hq]
  constructor
  · intro h
    have hx : x ∈ {z : K | z - x ∈ w775179 q (n q)} := by simp
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (w775179 q (n q)).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (w775179 q (n q)).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

theorem w961434 {c₀ c₁ : K} {k : ℤ} (h₀ : c₀ ≠ 0) (h₁₀ : c₁ ≠ c₀)
    (hk : k ≤ v121985 q (c₁ - c₀)) : k - v121985 q c₀ ≤ v121985 q (c₁ / c₀ - 1) := by
  have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.2 h₁₀
  have : c₁ / c₀ - 1 = (c₁ - c₀) / c₀ := by field_simp
  rw [this, w620740 q hsub h₀]
  omega

end w387988.w898504.w944816
