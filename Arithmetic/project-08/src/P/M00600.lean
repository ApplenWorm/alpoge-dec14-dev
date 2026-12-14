module
public import P.M48646

@[expose] public section

namespace w387988.w875162.w044109

namespace w973916

theorem v145542 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    LinearIndependent ℝ ![u * L.ω₁, u * L.ω₂] := by
  have hinj : Function.Injective ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) := by
    intro a b h
    simpa [hu] using h
  have h := L.indep.map' ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  ext i
  fin_cases i <;> simp

noncomputable def w364974 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) : PeriodPair :=
  ⟨u * L.ω₁, u * L.ω₂, v145542 L hu⟩

theorem w726738 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    z ∈ (w364974 L hu).lattice ↔ u⁻¹ * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, w364974]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have : z = u * (u⁻¹ * z) := by field_simp
    rw [this, ← h]; ring

noncomputable def w404391 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    L.lattice ≃ (w364974 L hu).lattice where
  toFun l := ⟨u * l, (w726738 L hu _).mpr (by simp [hu])⟩
  invFun l := ⟨u⁻¹ * l, (w726738 L hu _).mp l.2⟩
  left_inv l := by ext; simp [hu]
  right_inv l := by ext; simp [hu]

theorem w231050 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) :
    ∑' l : (w364974 L hu).lattice, f l = ∑' l : L.lattice, f (u * l) :=
  ((w404391 L hu).tsum_eq (fun l => f l)).symm

end w973916

open w973916 in
theorem w716249 : w973916 := by
  intro L u hu
  refine ⟨w364974 L hu, rfl, rfl, w726738 L hu, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [PeriodPair.weierstrassP, w231050 L hu (fun l => 1 / (z - l) ^ 2 - 1 / l ^ 2),
      PeriodPair.weierstrassP, ← tsum_mul_left]
    congr 1; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [one_div, mul_pow, mul_inv, inv_pow]; ring
  · intro z
    rw [PeriodPair.derivWeierstrassP, w231050 L hu (fun l => 2 / (z - l) ^ 3),
      PeriodPair.derivWeierstrassP, mul_neg, ← tsum_mul_left]
    congr 2; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₂, PeriodPair.g₂, PeriodPair.G, PeriodPair.G,
      w231050 L hu (fun l => (l ^ 4)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, PeriodPair.G, PeriodPair.G,
      w231050 L hu (fun l => (l ^ 6)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring

end w387988.w875162.w044109
