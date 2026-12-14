module

public import P.M56815

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w959719
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section w696799
variable {R : Type} [CommRing R]

theorem w830422 {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    v089970 W t x k = ∑ i, t k i • x i := rfl

theorem w963817 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : v089970 W (s * t) x = v089970 W s (v089970 W t x) := by
  funext m
  simp only [w830422, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem v834731 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    v089970 W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [w830422, Matrix.one_apply]

variable {M : v747052.{u} R}

theorem v501117 {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, v089970 M.W t x = y := Submodule.mem_map

theorem v205885 {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.v663963 t).1 ↔ v089970 M.W t x ∈ S.1 := Submodule.mem_comap

theorem v695908 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf

theorem v860310 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem w509559 {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.w530411 S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem w208474 {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem v708928 (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := by
  refine w208474 fun z => ?_
  simp only [v501117, w963817]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩

theorem v117787 [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := by
  refine w208474 fun z => ?_
  simp only [v501117, v834731]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩

theorem w633087 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ v747052.Sub.v663963 t ⊥ = ⊥ := by
  refine w208474 fun x => ?_
  rw [v695908, v205885, v860310, v860310]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← v834731 (R := R) x, ← h, w963817, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩

theorem w863124 [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  w208474 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => v860310.2 rfl, fun _ => S.1.zero_mem⟩

theorem w688876 (N : w924590.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.tov747052.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.w112482 s (X.map t) (Y.map t)
  rwa [v708928, v708928, h, v117787, v117787] at this

theorem w847496 {N : w322504.{u} R} (S : N.Sub ι) : 0 ≤ w322504.w553964 S := ENNReal.toReal_nonneg

theorem w300050 {N : w322504.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : w322504.w553964 (M := N) (S.map t) ≤ w322504.w553964 S := by
  rw [w322504.w361357 t S]
  exact le_add_of_nonneg_right (w847496 _)

theorem w323175 {N : w322504.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : w322504.w553964 (M := N) (S.map t) = w322504.w553964 S := by
  rw [w322504.w361357 t S, w633087 h, w322504.w629957, add_zero]

end w696799

omit [Fintype ι] [Fintype μ] in
theorem w073068 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 ℚ (s * t) = w837720 ℚ s * w837720 ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem w672750 [DecidableEq ι] : w837720 ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem v139665 [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * w837720 ℚ g = 1 := by
  have w557112 : (g.transpose * g).det ≠ 0 := by
    intro h0
    obtain ⟨v, w573381, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq : g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact w573381 (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit : IsUnit (w837720 ℚ (g.transpose * g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast w557112
  refine ⟨(w837720 ℚ (g.transpose * g))⁻¹ * w837720 ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← w073068, Matrix.nonsing_inv_mul _ hunit]

variable {A : v746865}
open v746865

theorem w813250 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 s (w373349 t S) = w373349 (s * t) S := by
  rw [w373349, w373349, w373349, v708928, w073068]

theorem w614731 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    w322504.w553964 (w373349 g S) = w322504.w553964 S := by
  classical
  obtain ⟨s, hs⟩ := v139665 hg
  exact w323175 hs S

theorem w107105 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.w752167 t S = 0 := by
  simp [w752167, w299091 _ h]

theorem w519717 {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _

theorem w854298 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w752167 (s * t) S ≤ A.w752167 s (w373349 t S) + A.w752167 t S := by
  rw [w752167, w752167, w752167, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (w919458 ℓ s t S) _

theorem w865079 (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = w223589 ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.w332342 κ (w373349 t S) a c X y) :
    A.w752167 t S = 0 ∧ A.w332342 ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv : w223589 ℤ e * t = 1 := by
    ext i j
    simp [ht, w223589, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast : w223589 ℚ e = w837720 ℚ (w223589 ℤ e) := by
    ext i j
    simp [w223589]
  have hS : v639631 e (w373349 t S) = S := by
    rw [v639631, hcast, ← w373349, w813250, hinv, w373349, w672750, v117787]
  refine ⟨w107105 hinv S, ?_⟩
  have := h.v639631 e
  rwa [hS] at this

end w959719
end w357961
