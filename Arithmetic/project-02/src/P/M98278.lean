import P.M70605

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {k d g : ℕ}

theorem w553794 {u : w209440 k d} {β : ℂ} {n n' : ℕ} (h : u.w744116 β n) (h' : u.w744116 β n') :
    n = n' :=
  let ⟨_, h₁, h₂⟩ := (h.and h').exists
  h₁.symm.trans h₂

theorem w120058 {A B : Subalgebra ℂ ℂ⸨X⸩} (i : A ≤ B) {c : v167553 k → ℂ} {φ f : A} (h : v294300 c φ f = 0) :
    v294300 c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 := by
  have := congrArg (Subalgebra.inclusion i) h
  simpa only [v294300, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero] using this

theorem w967060 (w733344 : w223670) (dl : w042939) (w059037 : w735304) {A B : Subalgebra ℂ ℂ⸨X⸩}
    (hA : w060579 A g) (hB : w475692 A B) (hk : 0 < k) (hd : d + 1 = 2 * g + k) {φ f : A} {u : w209440 k d}
    (hu : w486150 φ f u) {β : ℂ} {n : ℕ} (h₂ : u.w744116 β n)
    (h₃ : (v730958 u.2).rootMultiplicity β + n = d + 1) :
    w060579 B 0 ∧ ∀ y ∈ B, ((φ - algebraMap ℂ A β) ^ g : A).1 * y ∈ A := by
  obtain ⟨i, hn, γ', hγ⟩ := hB.w727006 w733344 hA
  obtain ⟨hφ, hf, he, hD⟩ := hu
  obtain ⟨D', η, hD', hd', hη, hmul, w795580, hmem⟩ := dl.w643513 hA hγ i hk hφ hf (w714236 _) hD
  obtain ⟨hb, hm, -⟩ := w059037 B γ' k d _ _ u D' β hγ hk hφ hf (w120058 i he) hn hd'
  have w713276 : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
  rw [hmul, pow_two, rootMultiplicity_mul w713276, rootMultiplicity_mul (right_ne_zero_of_mul w713276),
    w553794 h₂ hb] at h₃
  have hdvd : (X - C β) ^ g ∣ η := by
    rw [show g = η.rootMultiplicity β by omega]
    exact pow_rootMultiplicity_dvd η β
  have hg : ((X - C β) ^ g).natDegree = g := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hle := natDegree_le_of_dvd hdvd hη.ne_zero
  obtain rfl : γ' = 0 := by omega
  obtain rfl := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C β).pow g) hη hdvd (by omega)
  refine ⟨hγ, fun y hy => ?_⟩
  simpa using hmem y hy

end w439130.w705092.w742786
