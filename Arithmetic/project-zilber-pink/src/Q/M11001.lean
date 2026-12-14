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
  simp [w601609, w679729, optionEquivLeft_X_none]
theorem w385059 {y u : σ} (h : u ≠ y) : w456816 y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [w601609, w679729, h, optionEquivLeft_X_some]
theorem w465130 (y : σ) (a : k) : w456816 y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [w601609, w679729, optionEquivLeft_C]
theorem w488382 (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((w456816 y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  rw [w601609, Polynomial.coeff_map]
  change (rename Subtype.val ((optionEquivLeft k _
    (rename (Equiv.optionSubtypeNe y).symm P)).coeff i)).coeff b = _
  have hr : y ∉ Set.range (Subtype.val : {u // u ≠ y} → σ) := by simp
  split_ifs with hb
  · let b' : {u // u ≠ y} →₀ ℕ := b.subtypeDomain (· ≠ y)
    have e1 : b = b'.mapDomain Subtype.val := by
      ext v
      by_cases w573381 : v = y
      · rw [w573381, hb, Finsupp.mapDomain_notin_range _ _ hr]
      · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective b' ⟨v, w573381⟩).symm
    have e2 : b'.optionElim i =
        (b + Finsupp.single y i).mapDomain (Equiv.optionSubtypeNe y).symm := by
      ext (_ | u) <;> rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      · simp [hb]
      · simp [b', Finsupp.single_apply, Ne.symm u.2]
    conv_lhs => rw [e1]
    rw [coeff_rename_mapDomain _ Subtype.val_injective, optionEquivLeft_coeff_coeff, e2,
      coeff_rename_mapDomain _ (Equiv.injective _)]
  · refine coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ hb
    rw [← hu, Finsupp.mapDomain_notin_range _ _ hr]
theorem w953891 {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((w456816 y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, w488382] at hb
  split_ifs at hb with h
  · exact ⟨h, MvPolynomial.mem_support_iff.2 hb⟩
  · exact absurd rfl hb
omit [DecidableEq σ] in
theorem w910399 (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [Finsupp.weight_apply, Finsupp.sum_add_index', add_mul, Finsupp.sum_single_index]
theorem w590293 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : w821299 w N P) (i : ℕ) :
    w821299 w (N - i * w y) ((w456816 y P).coeff i) := by
  intro b hb
  have := h _ (w953891 hb).2
  rw [w910399] at this
  omega
theorem w393009 {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : w423888 w s P) (i : ℕ) :
    w423888 w (s - i * w y) ((w456816 y P).coeff i) := by
  intro b hb
  have := h _ (w953891 hb).2
  rw [w910399] at this
  omega
theorem w873809 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : w821299 w N P) :
    (w456816 y P).natDegree * w y ≤ N := by
  by_cases h0 : w456816 y P = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 h0)
  have := h _ (w953891 (i := (w456816 y P).natDegree) (MvPolynomial.mem_support_iff.2 hb)).2
  rw [w910399] at this
  omega
theorem w283897 {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (w456816 y P).coeff i ∈ supported k {v | rk v < l} := by
  rw [mem_supported] at hP ⊢
  intro v w573381
  obtain ⟨b, hb, hvb⟩ := (mem_vars_iff_mem_support v).1 w573381
  obtain ⟨hby, hbs⟩ := w953891 hb
  have hbv : b v ≠ 0 := Finsupp.mem_support_iff.1 hvb
  have w013595 : rk v < l + 1 := hP ((mem_vars_iff_mem_support v).2
    ⟨_, hbs, Finsupp.mem_support_iff.2 (by simp [hbv])⟩)
  have : rk v ≠ l := fun e => hbv (hrk (e.trans hy.symm) ▸ hby)
  show rk v < l
  omega
theorem w751960 {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : w456816 y c = Polynomial.C c := by
  have hz : ∀ d : σ →₀ ℕ, d y ≠ 0 → c.coeff d = 0 := fun d hd => by
    by_contra w713276
    exact hy (mem_supported.1 hc ((mem_vars_iff_mem_support y).2
      ⟨d, MvPolynomial.mem_support_iff.2 w713276, Finsupp.mem_support_iff.2 hd⟩))
  ext n b : 2
  rw [w488382, Polynomial.coeff_C]
  by_cases h : b y = 0 <;> by_cases hn : n = 0 <;> simp [h, hn, hz]
theorem w144387 (y : σ) (P : MvPolynomial σ k) :
    (w456816 y P).natDegree = (w679729 y P).natDegree := by
  rw [w601609]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _
end w711835
end w548559
