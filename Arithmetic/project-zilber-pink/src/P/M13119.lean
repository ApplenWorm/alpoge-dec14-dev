module
public import P.M26089

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w733444 (g : ℕ) (p : w574215 g) : ℝ := if p.1.1 = p.1.2 then 1 / 2 else 0

def w544374 (v : ℝ × (w574215 g → ℝ)) : w594081 g → ℂ :=
  fun t => t.elim (exp (v.1 * I)) fun p => v.2 p + w733444 g p * I

theorem w518813 (v : ℝ × (w574215 g → ℝ)) : w544374 v ∈ w144373 g := by
  change w137641 (w708874 fun p => w544374 v (some p))
  refine ⟨w047290 _, ?_⟩
  have h1 : (w708874 fun p => w544374 v (some p)).map Complex.im = 1 := by
    ext i j
    rw [Matrix.map_apply, w412351]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [w544374, w733444, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne]
    · simp only [le_refl, dite_true, w544374, w733444, Option.elim, ite_true, Matrix.one_apply_eq]
      simp
      norm_num
    · simp [w544374, w733444, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne']
  rw [h1]
  exact PosDef.one

def w321496 (M d : ℕ) (m : w574215 g → ℤ) (F : w034115 g) (v : ℝ × (w574215 g → ℝ)) : ℂ :=
  w999892.v973109 F (w544374 v) * exp (-(d * v.1 * I)) *
    exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + w733444 g p * I) / (M : ℂ) ^ 2))

private theorem w747586 (M d : ℕ) (m : w574215 g → ℤ) (F : w034115 g) :
    Continuous (w321496 M d m F) := by
  have hP : Continuous (w544374 (g := g)) := by
    refine continuous_pi fun t => ?_
    cases t with
    | none => exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    | some p => exact (Complex.continuous_ofReal.comp ((continuous_apply p).comp continuous_snd)).add continuous_const
  have hE : Continuous fun v => w999892.v973109 F (w544374 v) :=
    (w999892.w124842 F).continuousOn.comp_continuous hP w518813
  unfold w321496
  fun_prop

private theorem w518030 (M d : ℕ) (m : w574215 g → ℤ) (F G : w034115 g) (v) :
    w321496 M d m (F + G) v = w321496 M d m F v + w321496 M d m G v := by
  have h := w999892.w748008 (F + G) ⟨w544374 v, w518813 v⟩
  simp only [w321496, h, w999892.w748008 F ⟨w544374 v, w518813 v⟩,
    w999892.w748008 G ⟨w544374 v, w518813 v⟩]
  change ((F : w144373 g → ℂ) _ + (G : w144373 g → ℂ) _) * _ * _ = _
  ring

private theorem w608617 (M d : ℕ) (m : w574215 g → ℤ) (c : ℂ) (F : w034115 g) (v) :
    w321496 M d m (c • F) v = c * w321496 M d m F v := by
  have h := w999892.w748008 (c • F) ⟨w544374 v, w518813 v⟩
  simp only [w321496, h, w999892.w748008 F ⟨w544374 v, w518813 v⟩]
  change (c * (F : w144373 g → ℂ) _) * _ * _ = _
  ring

def w852991 (M d : ℕ) (m : w574215 g → ℤ) : w034115 g →ₗ[ℂ] ℂ where
  toFun F := ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (w574215 g)) : ℝ) : ℂ)⁻¹ *
    ∫ v in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : w574215 g → ℝ) (fun _ => (M : ℝ) ^ 2),
      w321496 M d m F v
  map_add' F G := by
    have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : w574215 g → ℝ) (fun _ => (M : ℝ) ^ 2)) :=
      isCompact_Icc.prod isCompact_Icc
    simp only [w518030]
    rw [MeasureTheory.integral_add ((w747586 M d m F).continuousOn.integrableOn_compact hK)
      ((w747586 M d m G).continuousOn.integrableOn_compact hK), mul_add]
  map_smul' c F := by
    simp only [w608617, MeasureTheory.integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end w439130.w611278
