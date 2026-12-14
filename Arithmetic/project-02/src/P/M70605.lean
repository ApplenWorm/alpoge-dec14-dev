import P.M69025

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A B : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ}

theorem w475692.w727006 (w733344 : w223670) (hA : w060579 A γ) (hB : w475692 A B) :
    A ≤ B ∧ IsIntegrallyClosed B ∧ ∃ γ', w060579 B γ' := by
  obtain ⟨B', γ', h₁, h₂, h₃, h₄, -⟩ := (w733344.2 A γ hA).2.2.2
  obtain rfl : B' = B := SetLike.ext fun y => (h₁ y).trans (hB y).symm
  exact ⟨h₂, h₄, γ', h₃⟩

theorem w042939.w643513 (dl : w042939) {γ' : ℕ} (hA : w060579 A γ) (hB : w060579 B γ') (i : A ≤ B)
    (hk : 0 < k)
    {φ f : A} (hφ : w371391 k φ.1) (hf : w371391 (k + 1) f.1) {D : ℂ[X]} (hD : D.Monic) (hd : w184541 k φ D) :
    ∃ D' η : ℂ[X], D'.Monic ∧ w184541 k (Subalgebra.inclusion i φ) D' ∧ η.Monic ∧ D = D' * η ^ 2 ∧
      γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨D', ⟨h₁, h₂⟩, -⟩ := (dl B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).1
  obtain ⟨η, h⟩ := (dl A γ k φ f hA hk hφ hf).2.2.2 B γ' i D D' hB hD h₁ hd h₂
  exact ⟨D', η, h₁, h₂, h⟩

theorem w558210 (w733344 : w223670) (fl : w443776) (dl : w042939) (hA : w060579 A γ) (hB : w475692 A B) :
    (w531101 A B).Finite := by
  obtain ⟨i, -, γ', hB'⟩ := hB.w727006 w733344 hA
  obtain ⟨φ, hφA, hφ⟩ := (w733344.2 A γ hA).1 (2 * γ + 1) (by omega)
  obtain ⟨f, hfA, hf⟩ := (w733344.2 A γ hA).1 (2 * γ + 1 + 1) (by omega)
  have hk : 0 < 2 * γ + 1 := by omega
  obtain ⟨D, ⟨hD, hd⟩, -⟩ := (dl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).1
  obtain ⟨-, η, -, -, hη, -, -, h⟩ := dl.w643513 hA hB' i hk (φ := ⟨φ, hφA⟩) (f := ⟨f, hfA⟩) hφ hf hD hd
  refine ((η.finite_setOfPred_isRoot hη.ne_zero).biUnion fun T _ =>
    (fl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).2.2.1 T).subset fun x hx => ?_
  refine mem_biUnion (x := x ⟨φ, hφA⟩) ?_ rfl
  have h0 := hx (aeval (⟨φ, hφA⟩ : A) η) fun z hz => by rw [w219833]; exact h z hz
  rwa [w801214] at h0

end w439130.w705092.w742786
