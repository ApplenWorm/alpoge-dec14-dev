module
public import P.M52789
public import Mathlib.Algebra.MonoidAlgebra.Grading

@[expose] public section

noncomputable section

namespace w439130.w611278.v100749.w002521

open MvPolynomial

variable {ι B : Type*} [CommRing B]

section Laurent

theorem w140979 : Function.Injective (w277173 ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [w277173] using congrFun h i

theorem w489234 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (w663971 ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

theorem w318976 [Finite ι] (f : w529999 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, w663971 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ w140979 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [w277173, hf a ha i]

theorem w136230 {b a : ι → ℤ} {f : w529999 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem w106257 (d : ι →₀ ℕ) (r : B) :
    w663971 ι B (monomial d r) = AddMonoidAlgebra.single (w277173 ι d) r := by
  simp only [w663971, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

def w721017 (J : Finset ι) : Submodule B (w529999 ι B) :=
  AddMonoidAlgebra.supported B B {a | ∀ i ∉ J, 0 ≤ a i}

theorem w343144 {J : Finset ι} {f : w529999 ι B} :
    f ∈ w721017 J ↔ w964890 J f := by
  simp [w721017, AddMonoidAlgebra.mem_supported, Set.subset_def, w964890]

theorem w656454 (J : Finset ι) (p : MvPolynomial ι B) :
    w964890 J (w663971 ι B p) :=
  fun _ ha i _ => w489234 ha i

theorem w692854 {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i) (r : B) :
    w964890 J (AddMonoidAlgebra.single b r) := fun a ha i hi => by
  rw [AddMonoidAlgebra.coeff_single] at ha
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
  exact hb i hi

theorem w796436 {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i)
    {f : w529999 ι B} (hf : w964890 J f) : w964890 J (AddMonoidAlgebra.single b 1 * f) :=
  fun a ha i hi => by
    have h1 := hf _ (w136230 ha) i hi
    have h2 := hb i hi
    simp only [Pi.add_apply, Pi.neg_apply] at h1
    omega

variable [DecidableEq ι]

def w139058 (J : Finset ι) (N : ℤ) : ι → ℤ := fun i => if i ∈ J then N else 0

theorem w126569 {J : Finset ι} (N : ℤ) : ∀ i ∉ J, 0 ≤ (-w139058 J N) i :=
  fun i hi => by simp [w139058, hi]

omit [DecidableEq ι] in
theorem w172109 [Finite ι] (f : w529999 ι B) :
    ∃ N : ℕ, ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N := by
  have := Fintype.ofFinite ι
  exact ⟨f.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat, fun a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha
    omega⟩

theorem w794223 [Finite ι] {J : Finset ι} {f : w529999 ι B}
    (hf : w964890 J f) {N : ℕ} (hN : ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N) :
    ∃ p, f = AddMonoidAlgebra.single (-w139058 J N) 1 * w663971 ι B p := by
  have w201631 : ∀ a ∈ (AddMonoidAlgebra.single (w139058 J N) 1 * f).coeff.support, ∀ i,
      0 ≤ a i := by
    intro a ha i
    have ha' := w136230 ha
    by_cases hi : i ∈ J
    · have := hN _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, w139058, hi, ite_true] at this
      omega
    · have := hf _ ha' i hi
      simpa [w139058, hi] using this
  obtain ⟨p, hp⟩ := w318976 _ w201631
  refine ⟨p, ?_⟩
  rw [hp, ← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, one_mul]

theorem w862481 [Finite ι] {n : ℕ} {J : Finset ι} (v : Fin n → w529999 ι B)
    (w573381 : ∀ l, w964890 J (v l)) : ∃ (N : ℕ) (p : Fin n → MvPolynomial ι B),
      v = AddMonoidAlgebra.single (-w139058 J N) (1 : B) • (w663971 ι B ∘ p) := by
  choose N hN using fun l => w172109 (v l)
  have hle : ∀ l, ∀ a ∈ (v l).coeff.support, ∀ i, -a i ≤ ((∑ l, N l : ℕ) : ℤ) :=
    fun l a ha i => (hN l a ha i).trans (by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  choose p hp using fun l => w794223 (w573381 l) (hle l)
  exact ⟨_, p, funext hp⟩

end Laurent

section Grading

variable [Fintype ι]

def v495627 : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

abbrev w642401 (m : ℤ) : Submodule B (w529999 ι B) :=
  AddMonoidAlgebra.gradeBy B (v495627 (ι := ι)) m

theorem w584672 {m : ℤ} {f : w529999 ι B} :
    w257541 m f ↔ f ∈ w642401 m := by
  simp [w257541, AddMonoidAlgebra.mem_gradeBy_iff, Set.subset_def, v495627]

def w717651 (m : ℤ) : w529999 ι B →ₗ[B] w529999 ι B :=
  (w642401 m).subtype ∘ₗ DirectSum.component B ℤ (fun i => w642401 (B := B) i) m ∘ₗ
    (DirectSum.decomposeLinearEquiv (w642401 (ι := ι) (B := B))).toLinearMap

theorem w925449 (m : ℤ) (f : w529999 ι B) :
    w717651 m f =
      (DirectSum.decompose (w642401 (ι := ι) (B := B)) f m : w529999 ι B) :=
  rfl

theorem w289990 (m : ℤ) (f : w529999 ι B) : w717651 m f ∈ w642401 m := by
  rw [w925449]
  exact SetLike.coe_mem _

theorem w637954 {m : ℤ} {f : w529999 ι B} (h : f ∈ w642401 m) :
    w717651 m f = f := by
  rw [w925449, DirectSum.decompose_of_mem_same _ h]

theorem w786915 {n m : ℤ} {a : w529999 ι B} (f : w529999 ι B)
    (ha : a ∈ w642401 n) : w717651 (n + m) (a * f) = a * w717651 m f := by
  rw [w925449, w925449,
    DirectSum.coe_decompose_mul_add_of_left_mem _ ha]

theorem w733329 {J : Finset ι} (m : ℤ) {f : w529999 ι B} (hf : w964890 J f) :
    w964890 J (w717651 m f) := by
  have key : w721017 J ≤ (w721017 J).comap (w717651 (B := B) m) := by
    conv_lhs => rw [w721017, AddMonoidAlgebra.supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hs : AddMonoidAlgebra.single a (1 : B) ∈ w642401 (v495627 a) :=
      AddMonoidAlgebra.single_mem_gradeBy _ _ _
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases h : v495627 a = m
    · subst h
      rw [w637954 hs]
      exact w343144.2 (w692854 ha 1)
    · rw [w925449, DirectSum.decompose_of_mem_ne _ hs h]
      exact zero_mem _
  exact w343144.1 (key (w343144.2 hf))

theorem w969036 {p : MvPolynomial ι B} {n : ℕ}
    (h : p.IsHomogeneous n) : w663971 ι B p ∈ w642401 n := by
  classical
  rw [← w584672]
  intro a ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hw : Finsupp.degree d = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (Finsupp.mem_support_iff.1 hd)
  rw [← hw, Finsupp.degree_eq_sum]
  simp [w277173]

end Grading

end w439130.w611278.v100749.w002521
