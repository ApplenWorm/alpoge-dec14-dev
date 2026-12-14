module
public import P.M39432

@[expose] public section

noncomputable section

namespace w439130.v861911.w418408

open MvPolynomial

namespace w347256

theorem w368780 {σ K : Type} [Field K] {f : MvPolynomial σ K} (hf : f.IsHomogeneous 0) :
    f = C (f.coeff 0) :=
  (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp (hf.totalDegree_le))

end w347256

theorem w562347 : w347256 := by
  intro q N ι K _ _ _ f hf hz g _
  have hc : ∀ a, f a = C ((f a).coeff 0) := fun a => w347256.w368780 (hf a)
  obtain ⟨a, ha⟩ : ∃ a, (f a).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hz (fun _ => 1) (fun a => by rw [hc a, h a]; simp)
    exact one_ne_zero (congrFun h1 0)
  have hu : IsUnit (f a) := by
    rw [hc a]
    exact ha.isUnit.map C
  have hmem : f a ∈ Ideal.span (Set.range f) := Ideal.subset_span (Set.mem_range_self a)
  rw [Ideal.eq_top_of_isUnit_mem _ hmem hu]
  exact Submodule.mem_top

end w439130.v861911.w418408
