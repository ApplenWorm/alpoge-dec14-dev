module
public import P.M82179

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

section w861718

variable {K : Type} [Field K] {k : ℕ}

private lemma w960294 (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    w759223 (γ * δ) n = w759223 γ n * w759223 δ n := by
  simp only [w759223, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private lemma w579770 (i : Fin k) (μ : Kˣ) (n : Fin k → ℤ) :
    w759223 (Pi.mulSingle i μ) n = μ ^ n i := by
  unfold w759223
  rw [Fintype.prod_eq_single i fun l hl => by simp [Pi.mulSingle_eq_of_ne hl]]
  simp

private lemma w787454 (n : Fin k → ℤ) : w759223 (1 : Fin k → Kˣ) n = 1 := by
  simp [w759223]

private lemma w851505 (c : K) : w606810 (fun _ : Fin k → ℤ => c) :=
  ⟨1, fun _ => c, fun _ => 1, fun n => by simp [w289890, w787454]⟩

private lemma w047939 (i : Fin k) (μ : Kˣ) :
    w606810 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K)) :=
  ⟨1, fun _ => 1, fun _ => Pi.mulSingle i μ, fun n => by simp [w289890, w579770]⟩

private lemma w060467 {f g : (Fin k → ℤ) → K} (hf : w606810 f)
    (hg : w606810 g) : w606810 (f + g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ + r₂, Fin.append a₁ a₂, Fin.append β₁ β₂, fun n => ?_⟩
  simp [w289890, Fin.sum_univ_add, h₁ n, h₂ n]

private lemma w008531 {f g : (Fin k → ℤ) → K} (hf : w606810 f)
    (hg : w606810 g) : w606810 (f * g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ * r₂, fun j => a₁ (finProdFinEquiv.symm j).1 * a₂ (finProdFinEquiv.symm j).2,
    fun j => β₁ (finProdFinEquiv.symm j).1 * β₂ (finProdFinEquiv.symm j).2, fun n => ?_⟩
  rw [Pi.mul_apply, h₁ n, h₂ n]
  unfold w289890
  rw [← finProdFinEquiv.sum_comp, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [Equiv.symm_apply_apply, w960294, Units.val_mul]
  ring

theorem w935472 : w787658 := fun _ _ _ =>
  ⟨w851505, w047939, fun _ _ => w060467,
    fun _ _ => w008531⟩

end w861718

end w439130.v447140.v804606
