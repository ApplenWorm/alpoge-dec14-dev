module
public import P.M76276

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem w956822 (c : F) :
    w078076 x w (algebraMap F (MvPowerSeries T F) c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem w907635 (i : ι) : w078076 x w (w i) :=
  ⟨X i, 1, by simp, by simp⟩

theorem w078076.add {f f' : MvPowerSeries T F} (hf : w078076 x w f)
    (hf' : w078076 x w f') : w078076 x w (f + f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', w837062, h'⟩ := hf'
  refine ⟨G * H' + G' * H, H * H', by simp [hH, w837062], ?_⟩
  simp only [map_add, map_mul, ← h, ← h']
  ring

theorem w078076.mul {f f' : MvPowerSeries T F} (hf : w078076 x w f)
    (hf' : w078076 x w f') : w078076 x w (f * f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', w837062, h'⟩ := hf'
  refine ⟨G * G', H * H', by simp [hH, w837062], ?_⟩
  simp only [map_mul, ← h, ← h']
  ring

theorem w078076.v480196 {f : MvPowerSeries T F} (hf : w078076 x w f) :
    w078076 x w (-f) := by
  obtain ⟨G, H, hH, h⟩ := hf
  exact ⟨-G, H, hH, by rw [map_neg, ← h, neg_mul]⟩

private theorem w248803 (hw : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι F) : MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw]

theorem w917511 (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} {G H : MvPolynomial ι F} (h : f * aeval w H = aeval w G) :
    MvPowerSeries.constantCoeff f * eval x H = eval x G := by
  have := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, w248803 hw0, w248803 hw0] at this

theorem w078076.v308409 (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} (hf : w078076 x w f) (h : MvPowerSeries.constantCoeff f ≠ 0) :
    w078076 x w f⁻¹ := by
  obtain ⟨G, H, hH, hGH⟩ := hf
  refine ⟨H, G, ?_, ?_⟩
  · rw [← w917511 hw0 hGH]
    exact mul_ne_zero h hH
  · rw [← hGH, ← mul_assoc, MvPowerSeries.inv_mul_cancel f h, one_mul]

variable (x w) in
def w787058 : Subalgebra F (MvPowerSeries T F) where
  carrier := {f | w078076 x w f}
  mul_mem' := fun hf hf' => w078076.mul hf hf'
  add_mem' := fun hf hf' => w078076.add hf hf'
  algebraMap_mem' := w956822

theorem w531138 {f : MvPowerSeries T F} :
    f ∈ w787058 x w ↔ w078076 x w f :=
  Iff.rfl

end w387988.w607049
