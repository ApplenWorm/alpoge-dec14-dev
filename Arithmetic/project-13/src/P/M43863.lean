import P.M33068

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 Matrix

namespace w593573

theorem v652981 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem w166443 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • w837720 F s) * w837720 F g = 1 := by
  have hmul : w837720 F s * w837720 F g = (c : F) • 1 := by
    calc w837720 F s * w837720 F g = w837720 F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end w593573

theorem w301862 (zero : w719639) : w593573 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have w102701 := A.dg.w373349 g S hS (w593573.v652981 hc hs)
  have w463900 := mul_le_mul_of_nonneg_left (w748890.w722260 hq) (w322504.w847496 S)
  rw [v542752, v747052.Sub.v751309 (w593573.w166443 hc hs), inf_bot_eq, (zero A).1]
  linarith

end w439130.w906888.v602443.w514021.v262492

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w869063

theorem w267904 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : v089970 W (w837720 R (w179921 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [w830422, w837720, w179921]

theorem w870893 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : v089970 W (w837720 R (w788089 ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [w830422, w837720, w788089]

theorem w643653 (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ v747052.Sub.v663963 (w837720 A.F (w179921 ι κ)) (⊥ : A.M.Sub ι) =
      v747052.Sub.w530411 (⊥ : A.M.Sub ι) (X.v663963 (w837720 A.F (w788089 ι κ))) := by
  ext x
  simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.v205885, v747052.Sub.w509559, v747052.Sub.v254729,
    Submodule.mem_bot, w267904, w870893]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end w869063

open w869063 in
theorem w667585 : ∀ (_ : w719639), w869063 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have w441061 := A.dg.w530411 (⊥ : A.M.Sub ι) (X.v663963 (w837720 A.F (w788089 ι κ))) (v747052.v968609.bot ι)
      (v747052.v968609.comap _ hX)
  rw [(zero A).1] at w441061
  rw [v542752, w643653, w441061]
  linarith

end w439130.w906888.v602443.w514021.v262492

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

variable {A : v166225} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem w830084 (x : ι → A.M.W) :
    v089970 A.M.W (w837720 A.F (w788089 κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [w830422, w788089]

private theorem w056809 (K : A.M.Sub ι) : K.map (w837720 A.F (w788089 κ ι)) =
    (⊥ : A.M.Sub κ).w530411 K :=
  v747052.Sub.w998530 fun y => by
    simp only [v747052.Sub.v501117, v747052.Sub.w509559, v747052.Sub.v860310, w830084]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem w654727 (q : ℤ) (t : Matrix κ ι ℤ) : w837720 A.F (q • t) =
    (q : A.F) • w837720 A.F t := by
  ext
  simp

private theorem w816644 [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * w788089 κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, w788089, Matrix.one_apply]

private theorem w983848 {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ v747052.Sub.v663963 (w837720 A.F (q • w788089 κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => v747052.Sub.v860310.2 ?_
  have h := v747052.Sub.v860310.1 (v747052.Sub.v205885.1 hx.2)
  rw [w654727, w744018, w830084] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem w983335 (smul : w163343) (split : w807862) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.v918804 (q • w788089 κ ι) K = w322504.w553964 K * Real.log |(q : ℝ)| := by
  classical
  have hlg : w322504.w553964 (K.map (w837720 A.F (w788089 κ ι))) = w322504.w553964 K := by
    rw [w056809, w322504.w008455, w322504.w629957, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.w546686 ℓ (q • w788089 κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * w322504.w553964 K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K w816644, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 _)), mul_assoc]
  rw [w585747.v918804, funext term, ((w000981 q).mul_right (w322504.w553964 K)).tsum_eq,
      mul_comm]

theorem w741100 (smul : w163343) (split : w807862) (zero : w719639) : w483957 := by
  intro A ι κ _ _ K q hK hq
  rw [v542752, w983848 hq, w654727,
      v747052.Sub.w583701 (Int.cast_ne_zero.2 hq).isUnit,
    w983335 smul split hq, w056809, A.dg.w530411 _ _ (v747052.v968609.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end w439130.w906888.v602443.w514021.v262492

end

end
