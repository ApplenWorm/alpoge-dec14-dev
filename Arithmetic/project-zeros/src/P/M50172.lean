module
public import P.M17457

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492

variable {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w772089 (R : Type) [CommRing R] {μ κ' ι' : Type} [Fintype κ'] (s : Matrix μ κ' ℤ)
    (t : Matrix κ' ι' ℤ) : w837720 R (s * t) = w837720 R s * w837720 R t := by
  ext i j
  simp [w837720, Matrix.mul_apply]

theorem w643197 (R : Type) [CommRing R] {ι' : Type} [DecidableEq ι'] :
    w837720 R (1 : Matrix ι' ι' ℤ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [w837720, Matrix.one_apply, hij]

theorem w861399 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ' ι' ℤ) (U : T.Sub Unit) :
    (U.pow ι').map t ≤ U.pow κ' := by
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.mp hy
  rw [v747052.Sub.v998217] at hx ⊢
  intro k
  have hmem := Submodule.sum_mem U.1 (t := (Finset.univ : Finset ι'))
    (fun i _ => Submodule.smul_mem U.1 (t k i) (hx i))
  convert hmem using 1
  funext u
  simp [w830422, Finset.sum_apply]

theorem w738068 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (v036057 b n E S).map t ≤ v036057 b n E (S.map (w837720 𝔽 t)) := by
  have hB := (b.pure S).1.1
  have hB' := (b.pure (S.map (w837720 𝔽 t))).1.1
  refine (le_inf (v747052.Sub.v146988 t inf_le_left) (v747052.Sub.v146988 t inf_le_right)).trans
    (inf_le_inf (w861399 t n) ?_)
  rw [← v556251.w956639 (-E) t hB, v556251.w369498 (-E) (T.w944867 t _ hB) hB']
  exact b.map t S

theorem w129976 [DecidableEq ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (w425667 : n ≤ T.w857491 (-E) T.o) (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (S : M.Sub ι) :
    (v036057 b n E S).map t = v036057 b n E (S.map (w837720 𝔽 t)) := by
  classical
  have hst : w837720 𝔽 s * w837720 𝔽 t = 1 := by rw [← w772089, h, w643197]
  have w266882 : (S.map (w837720 𝔽 t)).map (w837720 𝔽 s) = S := by
    rw [v747052.Sub.v708928, hst, v747052.Sub.v117787]
  have hz : (1 - t * s) * t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have w267520 : S.map (w837720 𝔽 t) ≤ (⊥ : M.Sub κ).v663963 (w837720 𝔽 (1 - t * s)) := by
    rw [← v747052.Sub.w122697, v747052.Sub.v708928, ← w772089, hz]
    simp [w837720]
  have w640775 : b.w199037 (S.map (w837720 𝔽 t)) ≤ (⊥ : T.Sub κ).v663963 (1 - t * s) := by
    have e := b.comap (1 - t * s) (S.map (w837720 𝔽 t)) (⊥ : M.Sub κ)
    rw [inf_eq_left.mpr w267520, b.bot] at e
    rw [e]
    exact inf_le_right
  have hB' := (b.pure (S.map (w837720 𝔽 t))).1.1
  have w683248 : T.w857491 (-E) (b.w199037 (S.map (w837720 𝔽 t))) ≤ (⊥ : T.Sub κ).v663963 (1 - t * s) := by
    have e := v556251.w333525 (-E) (1 - t * s) hB' (T.bot_mem' κ)
    rw [inf_eq_left.mpr w640775, v556251.w831405] at e
    rw [e]
    exact inf_le_right
  apply le_antisymm (w738068 b hE hn t S)
  have hY : v036057 b n E (S.map (w837720 𝔽 t)) ≤ (⊤ : T.Sub ι).map t := by
    rw [v747052.Sub.v186788]
    intro y hy
    let _ : Module ℤ T.W := T.mod
    have h0 := v747052.Sub.v186788.mp (inf_le_right.trans w683248) hy
    rw [v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot, w234840, v834731, w963817,
      sub_eq_zero] at h0
    exact v747052.Sub.v501117.mpr ⟨_, by simp, h0.symm⟩
  calc v036057 b n E (S.map (w837720 𝔽 t))
      = ((v036057 b n E (S.map (w837720 𝔽 t))).v663963 t).map t := by
        rw [v747052.Sub.v116500, inf_eq_right.mpr hY]
    _ ≤ (v036057 b n E S).map t := by
        apply v747052.Sub.v146988 t
        calc (v036057 b n E (S.map (w837720 𝔽 t))).v663963 t
            = (((v036057 b n E (S.map (w837720 𝔽 t))).v663963 t).map t).map s := by
              rw [v747052.Sub.v708928, h, v747052.Sub.v117787]
          _ ≤ (v036057 b n E (S.map (w837720 𝔽 t))).map s :=
              v747052.Sub.v146988 s (v747052.Sub.w122697.mpr le_rfl)
          _ ≤ v036057 b n E ((S.map (w837720 𝔽 t)).map (w837720 𝔽 s)) := w738068 b hE hn s _
          _ = v036057 b n E S := by rw [w266882]

theorem w535348 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    v036057 b n E S ⊓ (⊥ : T.Sub κ).v663963 t = v036057 b n E (S ⊓ (⊥ : M.Sub κ).v663963 (w837720 𝔽 t)) := by
  have hB := (b.pure S).1.1
  unfold v036057
  rw [b.comap, b.bot, v556251.w333525 (-E) t hB (T.bot_mem' κ), v556251.w831405, inf_assoc]

end w883580.Field.w682013
