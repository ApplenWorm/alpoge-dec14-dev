module

public import P.M50626
import P.M48801
import P.M37705
import P.M50149

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex w960567

variable {g : ℕ}

private lemma w098994 {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (w242663 : τ₀.IsSymm) : w730529 τ₀ (w503927 (τ - τ₀)) = τ := by
  change τ₀ + w708874 (w503927 (τ - τ₀)) = τ
  rw [w475054 (hτ.sub w242663)]
  abel

private lemma w725930 : Continuous (w503927 (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold w503927
  split_ifs <;> fun_prop

private theorem w793007 (M : ℕ) (c : w935068 g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => w304546 M x.1 x.2 c)
      {x | w137641 x.1} := by
  intro x₀ hx₀
  have w235412 : w137641 x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := w049857 g M x₀.1 w235412
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (w574215 g → ℂ) × (Fin g → ℂ) :=
    fun x => (w503927 (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (w725930.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : w503927 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [w503927]
  have hmem : φ x₀ ∈ Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : w137641 x.1 := hx
    simp only [Function.comp_apply, φ, w098994 hx'.1 w235412.1]
  · simp only [Function.comp_apply, φ, w098994 w235412.1 w235412.1]

private lemma w653903 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (w242663 : w137641 τ₀) :
    ContinuousAt (fun τ => (w072645 γ τ)⁻¹) τ₀ := by
  have hu := (w998996 g γ hγ τ₀ w242663).1
  have hd : Continuous (w072645 γ) := by
    unfold w072645
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma w475134
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (w242663 : w137641 τ₀) :
    ContinuousAt (fun τ => (w072645 γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (w653903 hγ w242663)

private lemma w947891 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (w242663 : w137641 τ₀) :
    ContinuousAt (w004090 γ) τ₀ := by
  have hn : Continuous (w067932 γ) := by
    unfold w067932
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (w653903 hγ w242663))

private theorem w384684 {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : w935068 g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, w137641 τ → ∀ z c,
      w304546 M (w004090 γ τ) ((w072645 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (w072645 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * w304546 M τ z c) :
    ContinuousOn S {τ | w137641 τ} := by
  intro τ₀ w242663
  have w952422 : w137641 τ₀ := w242663
  let c₀ : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := w982218 g M τ₀ w952422 c₀
  have hθ := w793007 M c₀
  have hP := w475134 hγ w952422
  have hden : ContinuousWithinAt (fun τ => w304546 M τ z₀ c₀) {τ | w137641 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => w304546 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) w952422)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have w495259 : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have w428092 : ContinuousAt (fun τ => (w004090 γ τ, (w072645 γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (w947891 hγ w952422).prodMk (w495259.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => w304546 M (w004090 γ τ) ((w072645 γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | w137641 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => w304546 M x.1 x.2 c₀)
      (f := fun τ => (w004090 γ τ, (w072645 γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (w998996 g γ hγ τ₀ w952422).2.1) w428092.continuousWithinAt
      (fun τ (hτ : w137641 τ) => (w998996 g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have w354342 := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | w137641 τ})
  have w713276 : ∀ᶠ τ in nhdsWithin τ₀ {τ | w137641 τ}, w304546 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((w354342.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [w713276, self_mem_nhdsWithin] with τ hτ w438600
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ w438600 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ w952422 z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring


theorem w944971 :
    w177321 := by
  intro hT g N hN M hM hKM hNM γ hγ hcong
  obtain ⟨ε, hε0, hε, hτ⟩ := hT g N hN M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : w137641 τ then (hτ τ h).choose else 0
  have hS : ∀ τ, w137641 τ → S τ ≠ 0 ∧ ∀ z c,
      w304546 M (w004090 γ τ) ((w072645 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (w072645 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * w304546 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := w384684 hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (w072645 γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (w072645 γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (w475134 hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((w475134 hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end w439130.w611278
