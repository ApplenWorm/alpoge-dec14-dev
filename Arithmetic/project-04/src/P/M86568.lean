import Mathlib
import P.M20694
import P.M08580
import P.M94823

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial Height

namespace C.w137641

variable {L : Type} [Field L]

open Classical in
noncomputable def w585816 {κ : Type} (S : Finset κ) (c : S → L) : κ → L :=
  fun j => if h : j ∈ S then c ⟨j, h⟩ else 0

theorem w557689 {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) (r : κ → L) :
    r ⬝ᵥ w585816 S c = (fun j : S => r j) ⬝ᵥ c := by
  classical
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [w585816, hj]),
    ← Finset.sum_attach S, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [w585816, j.2]

theorem w665266 [NumberField L] {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) :
    logHeight (w585816 S c) = logHeight c := by
  classical
  have h : w585816 S c ∘ Equiv.sumCompl (fun j => j ∈ S) = Sum.elim c (0 : {j // ¬ j ∈ S} → L) := by
    funext x
    cases x with
    | inl j => simp [w585816, j.2]
    | inr j => simp [w585816, j.2]
  rw [← logHeight_comp_equiv (Equiv.sumCompl (fun j => j ∈ S)) (w585816 S c), h,
    logHeight_sumElim_zero_eq]

theorem w185670 [NumberField L] {ι : Type} [Finite ι] (x : ι → L)
    (hx : ∀ i, x i = 0 ∨ x i = -1 ∨ x i = 1) : logHeight x ≤ 0 := by
  classical
  let y : Fin 3 → L := ![0, -1, 1]
  let g : ι → Fin 3 := fun i => if x i = 0 then 0 else if x i = -1 then 1 else 2
  have hxy : x = y ∘ g := by
    funext i
    simp only [Function.comp_apply, g, y]
    rcases hx i with h | h | h <;> split_ifs <;> simp_all
  rw [hxy]
  refine (logHeight_comp_le g y).trans (le_of_eq ?_)
  show logHeight (Matrix.vecCons 0 ![-1, 1]) = 0
  rw [logHeight_cons_zero, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]

end C.w137641

theorem w790561 {L : Type} [Field L] [NumberField L] {ι κ : Type} [Fintype κ]
    (R : ι → κ → L) (J : ℝ) (w513829 : 0 ≤ J) (hR : ∀ i, logHeight (R i) ≤ J)
    (w441061 : ∃ v : κ → L, v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v : κ → L, v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧
      logHeight v ≤ (Fintype.card κ : ℝ) * J +
        (Module.finrank ℚ L : ℝ) * Real.log ((Fintype.card κ).factorial : ℝ) := by
  classical
  let supp : (κ → L) → Finset κ := fun w => Finset.univ.filter (fun j => w j ≠ 0)
  have hP : ∃ n, ∃ w : κ → L, w ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ (supp w).card = n := by
    obtain ⟨w, hw, hwk⟩ := w441061
    exact ⟨_, w, hw, hwk, rfl⟩
  obtain ⟨v, w573381, w182117, hvs⟩ := Nat.find_spec hP
  have w159613 : ∀ w : κ → L, w ≠ 0 → (∀ i, R i ⬝ᵥ w = 0) → (supp v).card ≤ (supp w).card := by
    intro w hw hwk
    rw [hvs]
    exact Nat.find_min' hP ⟨w, hw, hwk, rfl⟩
  set S := supp v with hS
  have w903681 : ∀ j, j ∈ S ↔ v j ≠ 0 := fun j => by simp [hS, supp]
  obtain ⟨w271445, hj0⟩ : ∃ w271445, v w271445 ≠ 0 := by
    by_contra h
    push Not at h
    exact w573381 (funext h)
  have w810763 : w271445 ∈ S := (w903681 w271445).mpr hj0
  have w706694 : ∀ w : κ → L, (∀ i, R i ⬝ᵥ w = 0) → (∀ j, j ∉ S → w j = 0) →
      w = (w w271445 / v w271445) • v := by
    intro w hwk w945463
    by_contra w713276
    have hu : w - (w w271445 / v w271445) • v ≠ 0 := sub_ne_zero.mpr w713276
    have w483340 : ∀ i, R i ⬝ᵥ (w - (w w271445 / v w271445) • v) = 0 := by
      intro i
      rw [dotProduct_sub, dotProduct_smul, hwk i, w182117 i, smul_zero, sub_zero]
    have h1 := w159613 _ hu w483340
    have h2 : supp (w - (w w271445 / v w271445) • v) ⊆ S.erase w271445 := by
      intro j hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl
        apply hj
        rw [div_mul_cancel₀ _ hj0, sub_self]
      · by_contra w839087
        apply hj
        have w361038 : v j = 0 := by
          by_contra h'
          exact w839087 ((w903681 j).mpr h')
        rw [w945463 j w839087, w361038, mul_zero, sub_zero]
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem w810763] at h3
    have h4 := Finset.card_pos.mpr ⟨w271445, w810763⟩
    omega
  let B : ι → (S → L) := fun i j => R i j
  let vS : S → L := fun j => v j
  have w943743 : C.w137641.w585816 S vS = v := by
    funext j
    by_cases h : j ∈ S
    · simp [C.w137641.w585816, h, vS]
    · have w361038 : v j = 0 := by
        by_contra h'
        exact h ((w903681 j).mpr h')
      simp [C.w137641.w585816, h, w361038]
  have w452163 : ∀ i (u : S → L), R i ⬝ᵥ C.w137641.w585816 S u = B i ⬝ᵥ u :=
    fun i u => C.w137641.w557689 S u (R i)
  let w121621 : (S → L) → ((S → L) →ₗ[L] L) := fun c =>
    { toFun := fun u => u ⬝ᵥ c
      map_add' := fun u w => add_dotProduct u w c
      map_smul' := fun a u => by simp [smul_dotProduct] }
  obtain ⟨b, w814434, w847326, w148642⟩ := exists_linearIndependent L (Set.range B)
  have w213324 : b.Finite := w148642.setFinite
  have : Fintype b := w213324.fintype
  set t := Fintype.card b with ht
  let e := Fintype.equivFin b
  let A : Fin t → (S → L) := fun k => ((e.symm k : b) : S → L)
  have hA : LinearIndependent L A := w148642.comp _ e.symm.injective
  have w172281 : Set.range A = b := by
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hu
      exact ⟨e ⟨u, hu⟩, by simp [A]⟩
  have w477261 : Submodule.span L (Set.range A) = Submodule.span L (Set.range B) := by
    rw [w172281, w847326]
  have hAB : ∀ k, ∃ i, B i = A k := fun k => w814434 (e.symm k).2
  have w628815 : ∀ c : S → L, (∀ k, A k ⬝ᵥ c = 0) →
      ∀ u ∈ Submodule.span L (Set.range B), u ⬝ᵥ c = 0 := by
    intro c hc u hu
    rw [← w477261] at hu
    have hle : Submodule.span L (Set.range A) ≤ LinearMap.ker (w121621 c) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (LinearMap.mem_ker.mpr (hc k) : A k ∈ LinearMap.ker (w121621 c))
    exact LinearMap.mem_ker.mp (hle hu)
  have w560680 : Fintype.card S = S.card := Fintype.card_coe S
  have w686135 : Module.finrank L (S → L) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, w560680]
  have hne_top : Submodule.span L (Set.range A) ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single ⟨w271445, w810763⟩ 1 : S → L) ∈ Submodule.span L (Set.range B) := by
      rw [← w477261, htop]
      exact Submodule.mem_top
    have hz := w628815 vS (fun k => ?_) _ hmem
    · rw [single_dotProduct, one_mul] at hz
      exact hj0 hz
    · obtain ⟨i, hi⟩ := hAB k
      rw [← hi, ← w452163, w943743, w182117 i]
  have htS : t < S.card := by
    have h1 := Submodule.finrank_lt hne_top
    rw [finrank_span_eq_card hA, Fintype.card_fin, w686135] at h1
    exact h1
  let φ : (S → L) →ₗ[L] (Fin t → L) := Matrix.mulVecLin (Matrix.of A)
  have hφ : ∀ u k, φ u k = A k ⬝ᵥ u := fun u k => rfl
  have w170787 : LinearMap.ker φ ≤ Submodule.span L {vS} := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have w020695 : ∀ k, A k ⬝ᵥ u = 0 := fun k => by rw [← hφ]; exact congrFun hu k
    have w955620 : ∀ i, B i ⬝ᵥ u = 0 :=
      fun i => w628815 u w020695 (B i) (Submodule.subset_span ⟨i, rfl⟩)
    have hl := w706694 (C.w137641.w585816 S u) (fun i => by rw [w452163]; exact w955620 i)
      (fun j hj => by simp [C.w137641.w585816, hj])
    rw [Submodule.mem_span_singleton]
    refine ⟨C.w137641.w585816 S u w271445 / v w271445, ?_⟩
    funext j
    have h1 := congrFun hl j.1
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have hj : C.w137641.w585816 S u j.1 = u j := by simp [C.w137641.w585816, j.2]
    rw [hj] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    exact h1.symm
  have w651042 : vS ≠ 0 := by
    intro h
    apply hj0
    exact congrFun h ⟨w271445, w810763⟩
  have w886785 : S.card ≤ t + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank L (LinearMap.range φ) ≤ t :=
      (Submodule.finrank_le _).trans (by simp)
    have h3 : Module.finrank L (LinearMap.ker φ) ≤ 1 :=
      (Submodule.finrank_mono w170787).trans (finrank_span_singleton w651042).le
    rw [w686135] at h1
    omega
  have hst : S.card = t + 1 := by omega
  have w234599 : Fintype.card S = t + 1 := by rw [w560680, hst]
  let σ : Fin (t + 1) ≃ S := (Fintype.equivFinOfCardEq w234599).symm
  let w418446 : Fin (t + 1) × Equiv.Perm (Fin t) → L :=
    fun x => ∏ k, A k (σ (x.1.succAbove (x.2 k)))
  let w751243 : S × (Fin (t + 1) × Equiv.Perm (Fin t)) → L := fun p =>
    if σ p.2.1 = p.1 then (-1 : L) ^ (p.2.1 : ℕ) * ((Equiv.Perm.sign p.2.2 : ℤ) : L) else 0
  let c : S → L := fun j => ∑ x, w751243 (j, x) * w418446 x
  let w892880 : (S → L) → Matrix (Fin (t + 1)) (Fin (t + 1)) L := fun u =>
    Matrix.of fun k l => (Fin.cons u A : Fin (t + 1) → S → L) k (σ l)
  have w557112 : ∀ u : S → L, u ⬝ᵥ c = (w892880 u).det := by
    intro u
    rw [Matrix.det_succ_row_zero]
    simp only [dotProduct, c, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Finset.sum_eq_single (σ l)]
    · simp [w751243, w418446, w892880, Matrix.submatrix_apply, Units.smul_def]
      ring
    · intro j _ hj
      have w713276 : ¬ σ l = j := fun h => hj h.symm
      simp [w751243, w713276]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have w539986 : ∀ k, A k ⬝ᵥ c = 0 := by
    intro k
    rw [w557112]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm
    funext l
    simp [w892880]
  have hc : c ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u : S → L, u ∉ Submodule.span L (Set.range A) := by
      by_contra h
      push Not at h
      exact hne_top (eq_top_iff.mpr (fun u _ => h u))
    have hli : LinearIndependent L (Fin.cons u A : Fin (t + 1) → S → L) :=
      linearIndependent_finCons.mpr ⟨hA, hu⟩
    let f := LinearEquiv.funCongrLeft L L σ
    have w991175 : LinearIndependent L (fun k => w892880 u k) := by
      have heq : (fun k => w892880 u k) = f.toLinearMap ∘ Fin.cons u A := by
        funext k l
        rfl
      rw [heq]
      exact hli.map' f.toLinearMap f.ker
    have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp w991175
    have hd : (w892880 u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    intro h0
    apply hd
    rw [← w557112, h0, dotProduct_zero]
  refine ⟨C.w137641.w585816 S c, ?_, ?_, ?_⟩
  · intro h0
    apply hc
    funext j
    have := congrFun h0 j.1
    simpa [C.w137641.w585816, j.2] using this
  · intro i
    rw [w452163]
    exact w628815 c w539986 (B i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [C.w137641.w665266]
    have h1 : logHeight c ≤ (totalWeight L : ℝ) *
        Real.log (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t))) + logHeight w751243 + logHeight w418446 :=
      logHeight_linearMap_apply_le w751243 w418446
    have h2 : logHeight w751243 ≤ 0 := by
      refine C.w137641.w185670 w751243 (fun p => ?_)
      simp only [w751243]
      split_ifs
      · right
        rcases neg_one_pow_eq_or L (p.2.1 : ℕ) with h | h <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign p.2.2) with h' | h' <;> simp [h, h']
      · left
        rfl
    have h3 : logHeight w418446 ≤ logHeight (fun f : Fin t → S => ∏ k, A k (f k)) := by
      have := logHeight_comp_le (fun x : Fin (t + 1) × Equiv.Perm (Fin t) =>
        fun k => σ (x.1.succAbove (x.2 k))) (fun f : Fin t → S => ∏ k, A k (f k))
      exact this
    rw [logHeight_fun_prod_eq (x := A) (ι := fun _ => S) (fun k => hA.ne_zero k)] at h3
    have h4 : ∀ k, logHeight (A k) ≤ J := by
      intro k
      obtain ⟨i, hi⟩ := hAB k
      rw [← hi]
      exact (logHeight_comp_le Subtype.val (R i)).trans (hR i)
    have h5 : ∑ k, logHeight (A k) ≤ t * J := by
      calc ∑ k, logHeight (A k) ≤ ∑ _k : Fin t, J := Finset.sum_le_sum (fun k _ => h4 k)
        _ = t * J := by simp
    have w988464 : S.card ≤ Fintype.card κ := Finset.card_le_univ S
    have w911673 : (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) : ℝ) ≤
        ((Fintype.card κ).factorial : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm,
        Fintype.card_fin, ← Nat.factorial_succ]
      exact_mod_cast Nat.factorial_le (by omega)
    have h7 : (t : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : t ≤ Fintype.card κ)
    have hpos : (0 : ℝ) < Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) := by
      exact_mod_cast Nat.card_pos
    have w376869 := Real.log_le_log hpos w911673
    rw [NumberField.totalWeight_eq_finrank] at h1
    have w004267 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hA1 := mul_le_mul_of_nonneg_left w376869 w004267
    have hA2 := mul_le_mul_of_nonneg_right h7 w513829
    linarith

namespace C.w137641

variable {L : Type} [Field L]

noncomputable def v185148 (k w128421 : ℕ) (c : Fin (k + 1) × Fin (w128421 + 1) → L) : L[X][X] :=
  ∑ w842588, monomial (w842588.2 : ℕ) (monomial (w842588.1 : ℕ) (c w842588))

theorem w126084 (k w128421 : ℕ) (c : Fin (k + 1) × Fin (w128421 + 1) → L) : v185148 k w128421 c ∈ box k w128421 := by
  rw [← w018216.C.w908613]
  refine Submodule.sum_mem _ (fun w842588 _ => ?_)
  rw [w018216.C.w908613]
  exact w018216.C.w455262 (Nat.lt_succ_iff.mp w842588.1.2) (Nat.lt_succ_iff.mp w842588.2.2) _

theorem w074949 (k w128421 : ℕ) (c : Fin (k + 1) × Fin (w128421 + 1) → L) (x y : L) :
    evalEval x y (v185148 k w128421 c) = ∑ w842588, c w842588 * (x ^ (w842588.1 : ℕ) * y ^ (w842588.2 : ℕ)) := by
  unfold v185148
  rw [evalEval_finsetSum]
  refine Finset.sum_congr rfl (fun w842588 _ => ?_)
  simp [evalEval, eval_monomial]
  ring

theorem w241109 (k w128421 : ℕ) (c : Fin (k + 1) × Fin (w128421 + 1) → L) (i0 : Fin (k + 1))
    (w271445 : Fin (w128421 + 1)) : ((v185148 k w128421 c).coeff w271445).coeff i0 = c (i0, w271445) := by
  simp only [v185148, finsetSum_coeff]
  rw [Finset.sum_eq_single (i0, w271445)]
  · simp
  · rintro ⟨i, j⟩ _ hij
    by_cases hj : (j : ℕ) = w271445
    · have hi : (i : ℕ) ≠ i0 := fun hi => hij (Prod.ext (Fin.ext hi) (Fin.ext hj))
      simp [coeff_monomial, hj, hi]
    · simp [coeff_monomial, hj]
  · simp

theorem w036867 {k w128421 : ℕ} {c : Fin (k + 1) × Fin (w128421 + 1) → L}
    (h : v185148 k w128421 c = 0) : c = 0 := by
  funext w842588
  rw [← w241109 k w128421 c w842588.1 w842588.2, h]
  simp

theorem w522995 (k w128421 : ℕ) (f g : Fin (k + 1) × Fin (w128421 + 1) → L) :
    v185148 k w128421 (fun w842588 => f w842588 + g w842588) = v185148 k w128421 f + v185148 k w128421 g := by
  simp only [v185148, map_add, Finset.sum_add_distrib]

theorem w122077 (k w128421 : ℕ) (a : L) (f : Fin (k + 1) × Fin (w128421 + 1) → L) :
    v185148 k w128421 (fun w842588 => a • f w842588) = a • v185148 k w128421 f := by
  simp only [v185148, Finset.smul_sum, smul_monomial]

noncomputable def w007454 (k w128421 n : ℕ) : (Fin 2 × (Fin (k + 1) × Fin (w128421 + 1)) → L) →ₗ[L] L[X][X] where
  toFun c := v185148 k w128421 (fun w842588 => c (1, w842588)) * (X : L[X][X]) ^ n - v185148 k w128421 (fun w842588 => c (0, w842588))
  map_add' c d := by
    simp only [Pi.add_apply, w522995]
    ring
  map_smul' a c := by
    simp only [Pi.smul_apply, w122077, RingHom.id_apply]
    rw [smul_sub, smul_mul_assoc]

theorem w653638 (k w128421 n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (w128421 + 1)) → L) :
    w007454 k w128421 n c = v185148 k w128421 (fun w842588 => c (1, w842588)) * (X : L[X][X]) ^ n -
      v185148 k w128421 (fun w842588 => c (0, w842588)) := rfl

theorem w576521 (n : ℕ) : (X : L[X][X]) ^ n ∈ box 0 n := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap ((X : L[X][X]) ^ n)).natDegree ≤ 0
    rw [map_pow, Bivariate.swap_Y, ← C_pow, natDegree_C]
  · show ((X : L[X][X]) ^ n).natDegree ≤ n
    rw [natDegree_X_pow]

theorem w612248 (k w128421 n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (w128421 + 1)) → L) :
    w007454 k w128421 n c ∈ box k (n + w128421) := by
  rw [w653638, ← w018216.C.w908613]
  refine Submodule.sub_mem _ ?_ ?_
  · have := w018216.C.w580702 (w126084 k w128421 (fun w842588 => c (1, w842588))) (w576521 (L := L) n)
    exact w018216.C.w570544 (by omega) (by omega) this
  · exact w018216.C.w570544 le_rfl (by omega) (w126084 k w128421 _)

def w796114 (x y : L) (k w128421 n : ℕ) : Fin 2 × (Fin (k + 1) × Fin (w128421 + 1)) → L := fun p =>
  if p.1 = 0 then -(x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ)) else x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ) * y ^ n

theorem w204944 (x y : L) (k w128421 n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (w128421 + 1)) → L) :
    w796114 x y k w128421 n ⬝ᵥ c = evalEval x y (w007454 k w128421 n c) := by
  rw [w653638, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, w074949, w074949]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_mul, sub_eq_neg_add,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl (fun w842588 _ => ?_) <;> simp [w796114] <;> ring

theorem w741844 (x : L) (p i : ℕ) (hi : i ≤ p) :
    ∏ a : Fin p, (if (a : ℕ) < i then x else 1) = x ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun a => if a < i then x else 1) p, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.range p).filter (fun a => a < i) = Finset.range i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem w780356 [NumberField L] (x y : L) (p q : ℕ) :
    logHeight (fun w842588 : Fin (p + 1) × Fin (q + 1) => x ^ (w842588.1 : ℕ) * y ^ (w842588.2 : ℕ)) ≤
      p * logHeight₁ x + q * logHeight₁ y := by
  classical
  let W : Fin p ⊕ Fin q → Fin 2 → L := fun a => Sum.elim (fun _ => ![x, 1]) (fun _ => ![y, 1]) a
  let g : Fin (p + 1) × Fin (q + 1) → (Fin p ⊕ Fin q → Fin 2) := fun w842588 a =>
    Sum.elim (fun a : Fin p => if (a : ℕ) < w842588.1 then (0 : Fin 2) else 1)
      (fun b : Fin q => if (b : ℕ) < w842588.2 then (0 : Fin 2) else 1) a
  have hW : ∀ a, W a ≠ 0 := by
    intro a h
    have := congrFun h 1
    cases a <;> simp [W] at this
  have hcomp : (fun w842588 : Fin (p + 1) × Fin (q + 1) => x ^ (w842588.1 : ℕ) * y ^ (w842588.2 : ℕ)) =
      (fun I : Fin p ⊕ Fin q → Fin 2 => ∏ a, W a (I a)) ∘ g := by
    funext w842588
    simp only [Function.comp_apply, Fintype.prod_sum_type, W, g, Sum.elim_inl, Sum.elim_inr]
    rw [← w741844 x p w842588.1 (Nat.lt_succ_iff.mp w842588.1.2),
      ← w741844 y q w842588.2 (Nat.lt_succ_iff.mp w842588.2.2)]
    congr 1 <;> refine Finset.prod_congr rfl (fun a _ => ?_) <;> split_ifs <;> simp
  rw [hcomp]
  refine (logHeight_comp_le g _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := W) (ι := fun _ => Fin 2) hW, Fintype.sum_sum_type]
  simp [W, ← logHeight₁_eq_logHeight]

theorem w454452 [NumberField L] (x y : L) (k w128421 n : ℕ) :
    logHeight (w796114 x y k w128421 n) ≤ k * logHeight₁ x + ((n + w128421 : ℕ) : ℝ) * logHeight₁ y := by
  classical
  let g : Fin 2 × (Fin (k + 1) × Fin (w128421 + 1)) → Fin (k + 1) × Fin (n + w128421 + 1) := fun p =>
    (p.2.1, if p.1 = 0 then ⟨p.2.2, by have := p.2.2.isLt; omega⟩
      else ⟨p.2.2 + n, by have := p.2.2.isLt; omega⟩)
  let sg : Fin 2 × (Fin (k + 1) × Fin (w128421 + 1)) → L := fun p => if p.1 = 0 then -1 else 1
  have heq : w796114 x y k w128421 n =
      sg * ((fun w842588 : Fin (k + 1) × Fin (n + w128421 + 1) => x ^ (w842588.1 : ℕ) * y ^ (w842588.2 : ℕ)) ∘ g) := by
    funext p
    by_cases h : p.1 = 0
    · simp [w796114, sg, g, h]
    · simp [w796114, sg, g, h, pow_add, mul_assoc]
  rw [heq]
  refine (logHeight_mul_le _ _).trans ?_
  have h1 : logHeight sg ≤ 0 := w185670 sg (fun p => by
    by_cases h : p.1 = 0 <;> simp [sg, h])
  have h2 := (logHeight_comp_le g _).trans (w780356 x y k (n + w128421))
  linarith

theorem w671172 (N : ℕ) : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log (N : ℝ) ≤ N := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  nlinarith

end C.w137641

theorem w998768 {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {w131897 : L[X][X]}
    (w186381 : w030724 m w131897) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (w381933 : Finset (L × L)) (w512847 : ∀ z ∈ w381933, z ∈ w195482 w131897)
    (hh : ∀ z ∈ w381933, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < w381933.card) :
    ∃ w213904 : Finset (L × L), w213904.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ w195482 w131897, z ∉ w213904 →
      (w901615 w131897 : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.2 ≤
        (w166291 w131897 : ℝ) * M * logHeight₁ z.1 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨hirr, w350689, ham, hb1, w367314⟩ := w186381
  have w118346 : w030724 m w131897 := ⟨hirr, w350689, ham, hb1, w367314⟩
  have w501312 : w131897 ≠ 0 := hirr.ne_zero
  have w143865 : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w416294 : 0 < U := lt_of_lt_of_le w143865 hU
  by_cases hM : M ≤ 1
  · refine ⟨∅, by simp, fun z _ _ => ?_⟩
    have hx := zero_le_logHeight₁ z.1
    have hy := zero_le_logHeight₁ z.2
    have hMr : (M : ℝ) ≤ 1 := by exact_mod_cast hM
    have hb : (0 : ℝ) ≤ w901615 w131897 := Nat.cast_nonneg _
    have h2 : 0 ≤ (w166291 w131897 : ℝ) * M * logHeight₁ z.1 := by positivity
    have h3 : (0 : ℝ) ≤ 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
    nlinarith [mul_nonneg hb hy]
  have hM2 : 2 ≤ M := by omega
  obtain ⟨a, ha⟩ : ∃ a, w166291 w131897 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, w901615 w131897 = b := ⟨_, rfl⟩
  rw [ha] at w350689 ham
  rw [hb] at hb1 w367314
  obtain ⟨w128421, rfl⟩ : ∃ w128421, b = w128421 + 1 := ⟨b - 1, by omega⟩
  rw [ha, hb]
  obtain ⟨k, hk⟩ : ∃ k, k = a * M := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (w128421 + 1) * M := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans w350689 ham
  have w815056 : k ≤ m * M := by rw [hk]; exact Nat.mul_le_mul_right M ham
  have hnm : n ≤ m * M := by rw [hn]; exact Nat.mul_le_mul_right M w367314
  have hak : a ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_right a (by omega)
  have w872332 : w128421 + 1 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hmM : m ≤ m * M := Nat.le_mul_of_pos_right m (by omega)
  let w603763 := C.w137641.w007454 (L := L) k w128421 n
  have w307406 : ∀ c, w131897 ∣ w603763 c → ∀ z ∈ w195482 w131897, evalEval z.1 z.2 (w603763 c) = 0 := by
    intro c hd z hz
    obtain ⟨r, hr⟩ := hd
    rw [hr, evalEval_mul, show evalEval z.1 z.2 w131897 = 0 from hz, zero_mul]
  have hW : (k + 1) * (n + w128421 + 1) - (k + 1 - w166291 w131897) * (n + w128421 + 1 - w901615 w131897) <
      Module.finrank L (Fin 2 × (Fin (k + 1) × Fin (w128421 + 1)) → L) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ha, hb]
    have e1 : n + w128421 + 1 - (w128421 + 1) = n := by omega
    rw [e1]
    obtain ⟨d, hd⟩ : ∃ d, k + 1 = d + a := ⟨k + 1 - a, by omega⟩
    rw [hd, Nat.add_sub_cancel]
    have e2 : (d + a) * (n + w128421 + 1) = d * n + (a * n + (d + a) * (w128421 + 1)) := by ring
    rw [e2, Nat.add_sub_cancel_left]
    have w694113 : a * n = k * (w128421 + 1) := by rw [hn, hk]; ring
    have w033666 : (d + a) * (w128421 + 1) = k * (w128421 + 1) + (w128421 + 1) := by rw [← hd]; ring
    rw [w694113, w033666]
    generalize k * (w128421 + 1) = P
    omega
  obtain ⟨c0, hc0, w003220⟩ := v739701 w501312 (p := k) (q := n + w128421) (by rw [ha]; exact hak)
    (by rw [hb]; omega) w603763 (C.w137641.w612248 k w128421 n) hW
  let R : w381933 → (Fin 2 × (Fin (k + 1) × Fin (w128421 + 1)) → L) :=
    fun z => C.w137641.w796114 z.1.1 z.1.2 k w128421 n
  let J : ℝ := 2 * U * ((k : ℝ) + ((n + w128421 : ℕ) : ℝ))
  have w094489 : J = 2 * U * ((k : ℝ) + ((n + w128421 : ℕ) : ℝ)) := rfl
  have w513829 : 0 ≤ J := by positivity
  have hR : ∀ z, logHeight (R z) ≤ J := by
    intro z
    obtain ⟨h1, h2⟩ := hh z.1 z.2
    have h0 := C.w137641.w454452 z.1.1 z.1.2 k w128421 n
    have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have w160907 : (0 : ℝ) ≤ ((n + w128421 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left h1 w532320
    have e2 := mul_le_mul_of_nonneg_left h2 w160907
    show logHeight (C.w137641.w796114 z.1.1 z.1.2 k w128421 n) ≤ 2 * U * ((k : ℝ) + ((n + w128421 : ℕ) : ℝ))
    nlinarith
  obtain ⟨c, hc, w960916, hch⟩ := w790561 R J w513829 hR ⟨c0, hc0, fun z => by
    show C.w137641.w796114 z.1.1 z.1.2 k w128421 n ⬝ᵥ c0 = 0
    rw [C.w137641.w204944]
    exact w307406 c0 w003220 z.1 (w512847 z.1 z.2)⟩
  have w725415 : m ^ 2 * (k + (n + w128421)) ≤ 3 * m ^ 3 * M := by
    have h1 : k + (n + w128421) ≤ 3 * (m * M) := by linarith
    calc m ^ 2 * (k + (n + w128421)) ≤ m ^ 2 * (3 * (m * M)) := Nat.mul_le_mul_left _ h1
      _ = 3 * m ^ 3 * M := by ring
  have hdvd : w131897 ∣ w603763 c := by
    by_contra hnd
    have h1 := w171972 w118346 (C.w137641.w612248 k w128421 n c) hnd w381933 (fun z hz => ⟨w512847 z hz, by
      show evalEval z.1 z.2 (w603763 c) = 0
      rw [← C.w137641.w204944]
      exact w960916 ⟨z, hz⟩⟩)
    exact absurd (h1.trans w725415) (not_le.mpr hcard)
  have w740289 : ∀ G ∈ box k w128421, w131897 ∣ G → G = 0 := by
    intro G hG hd
    by_contra w736210
    obtain ⟨r, rfl⟩ := hd
    have hr : r ≠ 0 := right_ne_zero_of_mul w736210
    have h1 := hG.2
    rw [w018216.C.w573631 w501312 hr, hb] at h1
    omega
  set w047994 := C.w137641.v185148 k w128421 (fun w842588 => c (1, w842588)) with w749890
  set P0 := C.w137641.v185148 k w128421 (fun w842588 => c (0, w842588)) with w759443
  have w732748 : w603763 c = w047994 * (X : L[X][X]) ^ n - P0 := C.w137641.w653638 k w128421 n c
  have hP1 : w047994 ≠ 0 := by
    intro h0
    have w579870 : w131897 ∣ P0 := by
      have h1 : w603763 c = -P0 := by rw [w732748, h0, zero_mul, zero_sub]
      rw [h1] at hdvd
      exact dvd_neg.mp hdvd
    have w333658 := C.w137641.w036867 (w740289 P0 (C.w137641.w126084 k w128421 _) w579870)
    have w922698 := C.w137641.w036867 h0
    apply hc
    funext p
    obtain ⟨r, w842588⟩ := p
    fin_cases r
    · exact congrFun w333658 w842588
    · exact congrFun w922698 w842588
  have w392499 : ¬ w131897 ∣ w047994 := fun hd => hP1 (w740289 w047994 (C.w137641.w126084 k w128421 _) hd)
  have w895568 : m ^ 2 * (k + w128421) ≤ 3 * m ^ 3 * M :=
    (Nat.mul_le_mul_left _ (by omega)).trans w725415
  have hfin : {z : L × L | z ∈ w195482 w131897 ∧ z ∈ w195482 w047994}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (k + w128421) + 1)
    have h1 := w171972 w118346 (C.w137641.w126084 k w128421 _) w392499 t
      (fun z hz => ht (Finset.mem_coe.mpr hz))
    rw [htc] at h1
    exact Nat.not_succ_le_self _ h1
  refine ⟨hfin.toFinset, ?_, fun z hz w332046 => ?_⟩
  · exact (w171972 w118346 (C.w137641.w126084 k w128421 _) w392499 hfin.toFinset
      (fun z hz => (Set.Finite.mem_toFinset hfin).mp hz)).trans w895568
  have w587717 : evalEval z.1 z.2 w047994 ≠ 0 := by
    intro h0
    exact w332046 ((Set.Finite.mem_toFinset hfin).mpr ⟨hz, h0⟩)
  have w002072 := w307406 c hdvd z hz
  rw [w732748, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, sub_eq_zero] at w002072
  have w286368 : z.2 ^ n = evalEval z.1 z.2 P0 / evalEval z.1 z.2 w047994 := by
    rw [eq_div_iff w587717, mul_comm, w002072]
  have w137697 : (n : ℝ) * logHeight₁ z.2 ≤ (Module.finrank ℚ L : ℝ) *
      Real.log (((k + 1) * (w128421 + 1) : ℕ) : ℝ) + logHeight c +
        ((k : ℝ) * logHeight₁ z.1 + (w128421 : ℝ) * logHeight₁ z.2) := by
    rw [← logHeight₁_pow, w286368, logHeight₁_div_eq_logHeight]
    have w619250 : ![evalEval z.1 z.2 P0, evalEval z.1 z.2 w047994] = fun r : Fin 2 =>
        ∑ w842588 : Fin (k + 1) × Fin (w128421 + 1), c (r, w842588) * (z.1 ^ (w842588.1 : ℕ) * z.2 ^ (w842588.2 : ℕ)) := by
      funext r
      fin_cases r
      · simp [P0, C.w137641.w074949]
      · simp [w047994, C.w137641.w074949]
    rw [w619250]
    have h1 := logHeight_linearMap_apply_le c
      (fun w842588 : Fin (k + 1) × Fin (w128421 + 1) => z.1 ^ (w842588.1 : ℕ) * z.2 ^ (w842588.2 : ℕ))
    have h2 := C.w137641.w780356 z.1 z.2 k w128421
    rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h1
    linarith
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hch
  have w912956 := zero_le_logHeight₁ z.1
  have w258441 := zero_le_logHeight₁ z.2
  have w228033 : 2 * ((k + 1) * (w128421 + 1)) ≤ 3 * m ^ 2 * M := by
    have h1 : (k + 1) * (w128421 + 1) ≤ (m * M + 1) * m := Nat.mul_le_mul (by omega) w367314
    nlinarith [Nat.mul_le_mul_left (m ^ 2) hM2, Nat.mul_le_mul_left m hm1]
  have w910413 : m ^ 2 * M ≤ m ^ 4 * M ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hm1 (by norm_num)) (Nat.le_self_pow (by norm_num) M)
  have w707338 : 2 * ((k + 1) * (w128421 + 1)) ≤ 3 * m ^ 4 * M ^ 2 := by nlinarith
  have w385010 : (2 * ((k + 1) * (w128421 + 1))) ^ 2 ≤ 9 * m ^ 4 * M ^ 2 := by
    calc (2 * ((k + 1) * (w128421 + 1))) ^ 2 ≤ (3 * m ^ 2 * M) ^ 2 := Nat.pow_le_pow_left w228033 2
      _ = 9 * m ^ 4 * M ^ 2 := by ring
  have w815150 : 2 * ((k + 1) * (w128421 + 1)) * (k + (n + w128421)) ≤ 9 * m ^ 4 * M ^ 2 := by
    have h1 : k + (n + w128421) ≤ 3 * (m * M) := by linarith
    have w341115 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc 2 * ((k + 1) * (w128421 + 1)) * (k + (n + w128421)) ≤ (3 * m ^ 2 * M) * (3 * (m * M)) :=
          Nat.mul_le_mul w228033 h1
      _ = 9 * m ^ 3 * M ^ 2 := by ring
      _ ≤ 9 * m ^ 4 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 w341115)
  have w007755 : ((2 * ((k + 1) * (w128421 + 1)) : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast w707338
  have w403052 : ((2 * ((k + 1) * (w128421 + 1)) : ℕ) : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast w385010
  have w656042 : ((2 * ((k + 1) * (w128421 + 1)) : ℕ) : ℝ) * ((k : ℝ) + ((n + w128421 : ℕ) : ℝ)) ≤
      9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast w815150
  have w502370 : Real.log (((k + 1) * (w128421 + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (w128421 + 1)) : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (((k + 1) * (w128421 + 1) : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hp
    have h2 : (((k + 1) * (w128421 + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (w128421 + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k + 1) * (w128421 + 1) ≤ 2 * ((k + 1) * (w128421 + 1)))
    linarith
  have w803151 : 0 ≤ Real.log (((k + 1) * (w128421 + 1) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  have w203211 := C.w137641.w671172 (2 * ((k + 1) * (w128421 + 1)))
  have w588376 : 0 ≤ Real.log (((2 * ((k + 1) * (w128421 + 1))).factorial : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have p1 : (Module.finrank ℚ L : ℝ) * Real.log (((k + 1) * (w128421 + 1) : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (w128421 + 1)) : ℕ) : ℝ) := mul_le_mul hU w502370 w803151 w416294.le
  have p2 : (Module.finrank ℚ L : ℝ) * Real.log (((2 * ((k + 1) * (w128421 + 1))).factorial : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (w128421 + 1)) : ℕ) : ℝ) ^ 2 := mul_le_mul hU w203211 w588376 w416294.le
  have w042049 : ((2 * ((k + 1) * (w128421 + 1)) : ℕ) : ℝ) * J ≤ 18 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
    rw [w094489]
    have := mul_le_mul_of_nonneg_left w656042 w416294.le
    linarith
  have w182631 := mul_le_mul_of_nonneg_left w007755 w416294.le
  have w682313 := mul_le_mul_of_nonneg_left w403052 w416294.le
  have hpos : (0 : ℝ) ≤ (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
  have w057762 : (n : ℝ) = ((w128421 : ℝ) + 1) * M := by rw [hn]; push_cast; ring
  have rk : (k : ℝ) = (a : ℝ) * M := by rw [hk]; push_cast; ring
  rw [w057762, rk] at w137697
  push_cast
  linarith

theorem w998768.swap {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {w131897 : L[X][X]}
    (w186381 : w030724 m w131897) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (w381933 : Finset (L × L)) (w512847 : ∀ z ∈ w381933, z ∈ w195482 w131897)
    (hh : ∀ z ∈ w381933, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < w381933.card) :
    ∃ w213904 : Finset (L × L), w213904.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ w195482 w131897, z ∉ w213904 →
      (w166291 w131897 : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.1 ≤
        (w901615 w131897 : ℝ) * M * logHeight₁ z.2 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨w213904, w169809, w983608⟩ := w998768 (w018216.C.w568666.mpr w186381) hU (w381933.image Prod.swap)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rw [w018216.C.w457261, Prod.swap_swap]
      exact w512847 w hw)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(hh w hw).2, (hh w hw).1⟩)
    (by rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact hcard)
  refine ⟨w213904.image Prod.swap, Finset.card_image_le.trans w169809, fun z hz w332046 => ?_⟩
  have h1 := w983608 z.swap (by rw [w018216.C.w457261, Prod.swap_swap]; exact hz)
    (fun h => w332046 (Finset.mem_image.mpr ⟨z.swap, h, Prod.swap_swap z⟩))
  rw [w018216.C.w027406, w018216.C.w899125] at h1
  simpa using h1

end w018216
