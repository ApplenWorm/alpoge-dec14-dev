module
public import P.M15964

@[expose] public section

namespace w439130.w611278.v100749

open MvPolynomial w768258

variable {ι B : Type*} [CommRing B]

private theorem w140979 : Function.Injective (w277173 ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [w277173] using congrFun h i

private theorem w646340 : Function.Injective (w663971 ι B) :=
  AddMonoidAlgebra.mapDomain_injective w140979

private theorem w457740 (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (w663971 ι B p).coeff (w277173 ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective w140979 _ _

private theorem w489234 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (w663971 ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

private theorem w318976 [Finite ι] (f : w529999 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, w663971 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ w140979 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [w277173, hf a ha i]

private theorem w738355 [Fintype ι] {p : MvPolynomial ι B} {k : ℤ}
    (h : w257541 k (w663971 ι B p)) :
    p ∈ (if 0 ≤ k then homogeneousSubmodule ι B k.toNat else ⊥) := by
  have hsum : ∀ d : ι →₀ ℕ, p.coeff d ≠ 0 → ((Finsupp.degree d : ℕ) : ℤ) = k := fun d hd => by
    rw [← h _ (by rwa [Finsupp.mem_support_iff, w457740]), Finsupp.degree_eq_sum]
    simp [w277173]
  split_ifs with hk
  · rw [mem_homogeneousSubmodule]
    intro d hd
    change Finsupp.weight (fun _ => 1) d = _
    rw [← Finsupp.degree_eq_weight_one]
    have := hsum d hd
    omega
  · rw [Submodule.mem_bot]
    ext d
    by_contra hd
    have := hsum d hd
    omega

private theorem w136230 {b a : ι → ℤ} {f : w529999 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem w080504 : w044124 := by
  classical
  intro ι B _ _ C j d₀ hex J w513829 m w w372514 hhom hw
  set N₁ : ℕ := (Finset.univ.biUnion fun l => (w l).coeff.support).sup fun a =>
    Finset.univ.sup fun i => (-a i).toNat
  have hN₁ : ∀ l, ∀ a ∈ (w l).coeff.support, ∀ i, -a i ≤ N₁ := fun l a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun i => (-a i).toNat) ≤ N₁ :=
      Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat)
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, ha⟩)
    omega
  set N : ℕ := N₁ + (d₀ - m).toNat
  set b : ι → ℤ := fun i => if i ∈ J then (N : ℤ) else 0
  set x : w529999 ι B := AddMonoidAlgebra.single b 1
  have w025124 : ∑ i, b i = N * J.card := by
    simp [b, Finset.sum_ite_mem, mul_comm]
  set d : ℤ := m + N * J.card
  have w201631 : ∀ l, ∀ a ∈ (x * w l).coeff.support, ∀ i, 0 ≤ a i := fun l a ha i => by
    have ha' := w136230 ha
    by_cases hi : i ∈ J
    · have := hN₁ l _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, b, hi, ite_true] at this
      omega
    · have := w372514 l _ ha' i hi
      simpa [b, hi] using this
  have w291552 : ∀ l, w257541 (d - C.twist (j + 1) l) (x * w l) := fun l a ha => by
    have := hhom l _ (w136230 ha)
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      w025124, w768258.v387757] at this
    omega
  choose p hp using fun l => w318976 (x * w l) (w201631 l)
  have hpx : w663971 ι B ∘ p = x • w := funext fun l => hp l
  have hpd : d₀ ≤ d := by
    have : 1 ≤ J.card := Finset.card_pos.2 w513829
    have : (N : ℤ) ≤ N * J.card := le_mul_of_one_le_right (by positivity) (by exact_mod_cast this)
    omega
  have w179330 : p ∈ C.w189907 (j + 1) d := Submodule.mem_pi.2 fun l _ => by
    exact w738355 (by rw [hp l]; exact w291552 l)
  have w509340 : (C.diff j).mulVec p = 0 := funext fun k => w646340 <| by
    rw [RingHom.map_mulVec, hpx, Matrix.mulVec_smul, hw, smul_zero]
    simp
  obtain ⟨u₀, w407711⟩ := hex d hpd p w179330 w509340
  refine ⟨AddMonoidAlgebra.single (-b) (1 : B) • (w663971 ι B ∘ u₀), fun l a ha i hi => ?_, ?_⟩
  · have := w489234 (w136230 ha) i
    simpa [b, hi] using this
  · have w428092 : ((C.diff (j + 1)).map (w663971 ι B)).mulVec (w663971 ι B ∘ u₀) =
        w663971 ι B ∘ p := funext fun k => by rw [← RingHom.map_mulVec, w407711]; rfl
    rw [Matrix.mulVec_smul, w428092, hpx, smul_smul, AddMonoidAlgebra.single_mul_single,
      neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def, one_smul]

end w439130.w611278.v100749
