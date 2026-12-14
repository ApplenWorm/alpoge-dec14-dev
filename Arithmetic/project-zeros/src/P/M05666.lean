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
    (x : ι → W) : v089970 W (s * t) x = v089970 W s (v089970 W t x) := w357961.w963817 s t x

theorem v834731 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    v089970 W (1 : Matrix ι ι R) x = x := w357961.v834731 x

variable {M : v747052.{u} R}

theorem v501117 {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, v089970 M.W t x = y := Iff.rfl

theorem v205885 {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.v663963 t).1 ↔ v089970 M.W t x ∈ S.1 := Iff.rfl

theorem v695908 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

theorem v860310 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem w509559 {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.w530411 S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem w208474 {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := v747052.Sub.ext h

theorem v708928 (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := v747052.Sub.v708928 s t S

theorem v117787 [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := v747052.Sub.v117787 S

theorem w633087 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ v747052.Sub.v663963 t ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 ?_
  have h0 : v089970 M.W t x = 0 := (Submodule.mem_bot R).1 hx.2
  calc x = v089970 M.W (s * t) x := by rw [h, w357961.v834731]
    _ = 0 := by rw [w357961.w963817, h0, map_zero]

theorem w863124 [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  v747052.Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)

theorem w688876 (N : w924590.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.tov747052.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  classical
  have hk : (⊥ : N.tov747052.Sub κ).v663963 t = ⊥ := by
    simpa using w633087 (M := N.tov747052) h (⊤ : N.tov747052.Sub ι)
  have hY : (Y.map t).v663963 t = Y := by rw [v747052.Sub.v466605, hk, sup_bot_eq]
  have h1 := N.rel_map t X (Y.map t)
  have h2 := N.rel_map (1 : Matrix κ κ R) (X.map t) (Y.map t)
  rw [v747052.Sub.v117787, v747052.Sub.w814341] at h2
  rw [← h2, h1, hY]

theorem w847496 {N : w322504.{u} R} (S : N.Sub ι) : 0 ≤ w322504.w553964 S := ENNReal.toReal_nonneg

theorem w300050 {N : w322504.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : w322504.w553964 (M := N) (S.map t) ≤ w322504.w553964 S := w322504.w300050 t S

theorem w323175 {N : w322504.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : w322504.w553964 (M := N) (S.map t) = w322504.w553964 S := by
  have e := w322504.w361357 t S
  rw [w633087 (M := N.tov747052) h S, w322504.w629957, add_zero] at e
  exact e.symm

end w696799

omit [Fintype ι] [Fintype μ] in
theorem w073068 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 ℚ (s * t) = w837720 ℚ s * w837720 ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem w672750 [DecidableEq ι] : w837720 ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem v139665 [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * w837720 ℚ g = 1 := by
  classical
  have w512847 : LinearIndependent ℤ (w837720 ℚ g).col := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : g.mulVec c = g.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, w837720, zsmul_eq_mul, Pi.zero_apply] at hk
      exact_mod_cast
        (by simpa [Matrix.mulVec, dotProduct, mul_comm] using hk : ((g.mulVec c k : ℤ) : ℚ) = 0)
    exact fun i => congrFun (hg h0) i
  have hQ : Function.Injective (w837720 ℚ g).mulVec :=
    Matrix.mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 w512847)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (w837720 ℚ g))
    (LinearMap.ker_eq_bot.2 fun x y hxy => hQ (by simpa [Matrix.toLin'_apply] using hxy))
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' (w837720 ℚ g), ← LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_id]

variable {A : v746865}
open v746865

theorem w813250 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 s (w373349 t S) = w373349 (s * t) S := by
  simp only [v746865.w373349, v747052.Sub.v708928, w073068]

theorem w614731 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    w322504.w553964 (w373349 g S) = w322504.w553964 S := by
  classical exact (v139665 hg).elim fun _ hs => w323175 hs S

theorem w107105 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.w752167 t S = 0 := by simp [v746865.w752167, v746865.w299091 _ h S]

theorem w519717 {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h ℓ) zero_le

theorem w854298 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w752167 (s * t) S ≤ A.w752167 s (w373349 t S) + A.w752167 t S := by
  unfold v746865.w752167
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (v746865.w919458 ℓ s t S) zero_le

private theorem w464003 (R : Type) [CommRing R] {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : κ ≃ ι) :
    w223589 R e * w223589 R e.symm = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i')]
  · simp [w223589, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [w223589, Ne.symm hk]
  · simp

theorem w865079 (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = w223589 ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.w332342 κ (w373349 t S) a c X y) :
    A.w752167 t S = 0 ∧ A.w332342 ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  subst ht
  refine ⟨w107105 (w464003 ℤ e) S, ?_⟩
  have hc : w837720 ℚ (w223589 ℤ e.symm) = w223589 ℚ e.symm := by
    ext k i; simp only [w837720, w223589, Matrix.map_apply]; split_ifs <;> simp
  have hS : v746865.v639631 e (w373349 (w223589 ℤ e.symm) S) = S := by
    show v747052.Sub.map (w223589 ℚ e) (v747052.Sub.map (w837720 ℚ (w223589 ℤ e.symm)) S) = S
    rw [v747052.Sub.v708928, hc, w464003, v747052.Sub.v117787]
  exact hS ▸ h.v639631 e

end w959719
end w357961
