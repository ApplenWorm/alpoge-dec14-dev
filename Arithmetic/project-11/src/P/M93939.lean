import P.M18426
import P.M55885
import P.M94539
import P.M68437
import P.M40564

noncomputable section

namespace w403962.w466854

open w357961 w357961.w075803 w903466 w403962.w982958

variable {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ]

structure w954849 (Z : σ → w226370) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  translation : Fin k → w354531
  w087157 : ∀ v, N v = 0 → translation v = 1
  w731602 : ∀ v, w587580 (w982874 (translation v) Z) (w626543 Z α γ 1 (N v)) π'
  w220366 : v746865.w494126 A k
  w255162 : ∀ v, w220366.w858857 v = w353126.v272779 (N v)
  w529160 : ∀ v, w220366.z v = translation v • y
  w282092 : ∀ v, w220366.R v = ρ
  w634693 : w220366.H = H
  injective : Function.Injective N
  abs_le : ∀ v, |N v| ≤ H

namespace w954849

variable {Z : σ → w226370} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : w954849 Z α γ y ρ k N H π')

def v368323 (s : ℤ × ℤ) : A.M.F := F.w220366.v892529 (v385319 s)

def v732368 (_F : w954849 Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2

def w247197 (_F : w954849 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w361980 d n) :
    ℝ :=
  k * d.D y + S.w888671 * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))

end w954849

omit [Fintype σ] in
private lemma w772976 (Z : σ → w226370) (α γ : σ) : w626543 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [w626543]
  · simp [w626543, Function.update_of_ne h]

def w407303 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    w265253 Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.w152852 y →
        w904492.w327685 y ρ →
    Nonempty (w954849 Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

theorem w765887 : w407303 := by
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle _ hfin hint
  classical
  have key : ∀ v, ∃ g : w354531, (N v = 0 → g = 1) ∧
      w587580 (w982874 g Z) (w626543 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z
          α)) := by
    intro v
    obtain ⟨g, hg⟩ := w421510 Z _ z π _ hC
        (w893123 Z z π hC α γ hαγ (N v))
    have w606045 : |(N v : ℝ)| ≤ H := by exact_mod_cast hle v
    have hoff : w587580 (w982874 g Z) (w626543 Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ
        - z α)) :=
      le_trans hg (by nlinarith [mul_le_mul_of_nonneg_right w606045 (Real.exp_pos (z γ - z α)).le])
    by_cases h : N v = 0
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [h, w772976]
      change v780494 (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
      simpa [v780494] using le_trans MeasureTheory.measureReal_nonneg hoff
    · exact ⟨g, fun h' => absurd h' h, hoff⟩
  choose g hg1 hg using key
  let E : v746865.w494126 A k :=
    { g := fun v => w837720 ℚ (w353126.v272779 (N v))
      det := fun v => by simp [w837720, Matrix.det_fin_two]
      w560302 := fun v w hvw e => hvw (hinj (by simpa [w837720] using e.symm))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => w352097.w028290 (A := A.tow058570) hint (g v)
      w858857 := fun v => w353126.v272779 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.v481252 (g v)
      H := H
      bound := fun v => by
        unfold v232916
        refine Finset.sup_le fun p _ => ?_
        have h1 := abs_le.1 (hle v)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [w353126.v272779] <;> omega }
  exact ⟨⟨g, hg1, hg, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩

def w833431 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π') (s : ℤ × ℤ), F.v732368 s →
        F.w220366.w932892 (v385319 s)

theorem w047624 : w833431 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F s ⟨-, h2, hN⟩
  refine ⟨fun e => h2 (by simpa [v385319] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.w220366.g v = w837720 ℚ (w353126.v272779 (N v)) := by
    rw [F.w220366.cast v, F.w255162 v]
  change F.w220366.v957874 v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [w353126.w994430 F.w220366.tov999155 hg s.1 s.2]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

end w403962.w466854
