module
public import Q.M63779
public import Q.M28486
public import Q.M85062
public import Q.M77866
public import Q.M63624

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace w683905

theorem w890324 {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : w821299 (w765952 p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hinj : Function.Injective (fun i : Fin n => ((i, 0) : V n)) := fun a b h => by simpa using h
  obtain ⟨H₀, rfl⟩ := exists_rename_eq_of_vars_subset_range H _ hinj (by
    intro v w573381
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 w573381
    have h1 := (Finsupp.le_weight_of_ne_zero' (w765952 p) (Finsupp.mem_support_iff.1 hva)).trans (hH a ha)
    refine ⟨v.1, Prod.ext rfl ?_⟩
    by_contra h
    have : p ≤ p ^ v.2 := Nat.le_self_pow (fun h' => h h'.symm) p
    simp only [w765952] at h1
    omega)
  refine ⟨H₀, rfl, Finset.sup_le fun a ha => ?_⟩
  have := hH (a.mapDomain fun i => ((i, 0) : V n))
    (by rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.1 ha)
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj] at this
  simpa [w765952] using this

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end w683905
open w683905

end w548559
