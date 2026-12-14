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
  Algebra.subset_adjoin ⟨t, ht, rfl⟩

theorem w419313 (u : v973332 dep) (A : Subring (v129527 (v129527 K dep) dep))
    (hw : ∀ t ∈ v746011 u, C (X t) ∈ A) (he : ∀ t ∈ v746011 u, X t ∈ A) : v978183 p K u ∈ A := by
  have h := w625388 (a := WittVector.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K u.1.1))
    (b := w317477 p dep (v129527 K dep) u.1.1) A u.1.2 (fun i hi => ?_) (fun i hi => ?_)
  · rwa [WittVector.map_coeff, w995281, w995281, ← w252844] at h
  · rw [WittVector.map_coeff, w181528 (hi.trans u.2)]
    exact hw _ ⟨rfl, hi⟩
  · rw [w181528 (hi.trans u.2)]
    exact he _ ⟨rfl, hi⟩

theorem w242675 {u v : v973332 dep} (w573381 : v ∉ v746011 u) :
    (v978183 p K u).coeff (Finsupp.single v 1) = 0 := by
  have h : v978183 p K u ∈ supported (v129527 K dep) (v746011 u) :=
    w419313 u (supported (v129527 K dep) (v746011 u)).toSubring
      (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => w146260 ht
  by_contra h0
  exact w573381 (mem_supported.1 h ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem w161630 (u : v973332 dep) (I : v174850 dep) : (v978183 p K u).coeff I ∈ supported K (v746011 u) := by
  obtain ⟨G, hG⟩ := w419313 (p := p) u
    (MvPolynomial.map (σ := v973332 dep) (supported K (v746011 u)).toSubring.subtype).range
    (fun t ht => ⟨C ⟨X t, w146260 ht⟩, map_C _ _⟩) fun t _ => ⟨X t, map_X _ _⟩
  rw [← hG, coeff_map]
  exact (G.coeff I).2

theorem w582067 [DecidableEq ι] (u v : v973332 dep) :
    (w073250 p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (v978183 p K u).coeff (Finsupp.single v 1) := by
  have h0 : (0 : v174850 dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [v978183, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C, ite_eq_right h0, coeff_X]
  simp only [Finsupp.single_left_inj one_ne_zero]
  ring

end w357961.w560388.w846893.w711854
