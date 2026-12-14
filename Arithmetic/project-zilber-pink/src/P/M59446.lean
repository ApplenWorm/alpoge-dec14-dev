module
public import P.M14500

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w711854
open MvPolynomial w548559

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def v746011 (u : v973332 dep) : Set (v973332 dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def v978183 (u : v973332 dep) : v129527 (v129527 K dep) dep := w073250 p dep K (X u) - C (X u) - X u

theorem w146260 {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin (Set.mem_image_of_mem X ht)

theorem w419313 (u : v973332 dep) (A : Subring (v129527 (v129527 K dep) dep))
    (hw : ∀ t ∈ v746011 u, C (X t) ∈ A) (he : ∀ t ∈ v746011 u, X t ∈ A) : v978183 p K u ∈ A := by
  have key := w625388 A u.1.2 (b := w317477 p dep (v129527 K dep) u.1.1)
    (a := WittVector.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K u.1.1))
    (fun i hi => by rw [WittVector.map_coeff, w181528 (hi.trans u.2)]; exact hw _ ⟨rfl, hi⟩)
    (fun i hi => by rw [w181528 (hi.trans u.2)]; exact he _ ⟨rfl, hi⟩)
  simpa only [v978183, w252844, WittVector.map_coeff, w995281] using key

theorem w242675 {u v : v973332 dep} (w573381 : v ∉ v746011 u) :
    (v978183 p K u).coeff (Finsupp.single v 1) = 0 := by
  have hs := w419313 (p := p) u (supported (v129527 K dep) (v746011 u)).toSubring
    (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => w146260 ht
  rw [Subalgebra.mem_toSubring, mem_supported] at hs
  by_contra h0
  exact w573381 (hs ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem w161630 (u : v973332 dep) (I : v174850 dep) :
    (v978183 p K u).coeff I ∈ supported K (v746011 u) := by
  obtain ⟨Q, hQ⟩ : v978183 p K u ∈ (MvPolynomial.map (σ := v973332 dep)
      (supported K (v746011 u)).val.toRingHom).range :=
    w419313 u _ (fun t ht => ⟨C ⟨X t, w146260 ht⟩, by simp⟩) fun t _ =>
      ⟨X t, by simp⟩
  rw [← hQ, coeff_map]; exact (Q.coeff I).2

theorem w582067 [DecidableEq ι] (u v : v973332 dep) :
    (w073250 p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (v978183 p K u).coeff (Finsupp.single v 1) := by
  rw [v978183, coeff_sub, coeff_sub, coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, coeff_X]
  by_cases h : u = v <;> simp [h, Finsupp.single_left_inj one_ne_zero]

end w357961.w560388.w846893.w711854
