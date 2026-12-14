module
public import Q.M18194

@[expose] public section

noncomputable section
namespace w548559
namespace w711835
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def w679729 (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def w456816 (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (w679729 y).toRingEquiv.toRingHom

theorem w601609 (y : σ) (P : MvPolynomial σ k) :
    w456816 y P = (w679729 y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl

theorem w509853 (y : σ) : w456816 y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [w601609, w679729]

theorem w385059 {y u : σ} (h : u ≠ y) : w456816 y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [w601609, w679729, Equiv.optionSubtypeNe_symm_of_ne h]

theorem w465130 (y : σ) (a : k) : w456816 y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [w601609, w679729]

theorem w488382 (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((w456816 y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [w601609, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with w579870
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [w679729, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [w579870, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem w953891 {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((w456816 y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, w488382] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem w910399 (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w590293 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : w821299 w N P) (i : ℕ) :
    w821299 w (N - i * w y) ((w456816 y P).coeff i) := by
  intro b hb
  have h1 := h _ (w953891 hb).2
  rw [w910399] at h1
  omega

theorem w393009 {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : w423888 w s P) (i : ℕ) :
    w423888 w (s - i * w y) ((w456816 y P).coeff i) := by
  intro b hb
  have h1 := h _ (w953891 hb).2
  rw [w910399] at h1
  omega

theorem w873809 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : w821299 w N P) :
    (w456816 y P).natDegree * w y ≤ N := by
  by_cases h0 : w456816 y P = 0
  · simp [h0]
  have hl : (w456816 y P).coeff (w456816 y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (w953891 hb).2
  rw [w910399] at h1
  omega

theorem w283897 {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (w456816 y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, w108786⟩ := hu
  obtain ⟨hby, hb2⟩ := w953891 hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp w108786) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at w108786 ⊢
    simp [Ne.symm huy, w108786]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem w751960 {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : w456816 y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (w456816 y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [w465130]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [w385059 hu]
  exact congrArg (fun f => f c') this

theorem w144387 (y : σ) (P : MvPolynomial σ k) :
    (w456816 y P).natDegree = (w679729 y P).natDegree := by
  rw [w601609]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end w711835
end w548559
