import P.M05099
import P.M09462
import P.M06449
import P.M63766
import P.M02019
import P.M76228

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w399838.w788649
open MvPolynomial Matrix w693945 K K.w891315
open w060607 (w758391 w511838 w031921 w430289 w924825 w722621 w172116 w791833 w919638)
open scoped Classical
variable {σ κ : Type} [Fintype σ] [Fintype κ] {R j k : ℕ}

theorem w191004 (b : w524132 R) (h : k ≤ 16384 := by omega) : w060607.w857491^[k] (A j R) ≤ A (j + 1) R := (w060607.w461592 (w641148 b) h).trans_eq w160126.symm
omit [Fintype σ] in
theorem w809888 (b : w524132 R) {P : MvPolynomial σ ℤ} : w117227 R P ↔ v071449 R P := and_congr_right' (forall_congr' fun m =>
  ⟨fun h => w511838 (K := ℤ) h (le_trans (by norm_num) b), fun h =>
    ((w085240 R _ (w174985 (Int.castRingHom ℂ) h)).2.2.2.2.2.2 (P.coeff m) (Rat.cast_intCast _).symm).2⟩)
theorem w361913 (b : w524132 R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, w117227 R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (w220534 b (a := 1) (by norm_num))
  exact w857491 b (.trans (by omega) (ad b o (v381367 le_rfl))) (w857491 b o (v381367 n))
omit [Fintype σ] in
theorem v957874 (w652651 : w047011) (b : w524132 R) (n : Fintype.card κ ≤ R) {v : κ → MvPolynomial σ ℚ} (h : ∀ t m, w123946 R ((v t).coeff m)) {x : κ → ℚ}
    (e : ∑ t, x t • v t = 0) {t₀ : κ} (z : x t₀ ≠ 0) : ∃ y : κ → ℤ, (∀ t, |y t| ≤ A 1 R) ∧ y t₀ < 0 ∧ ∑ t, (y t : ℚ) • v t = 0 := by
  have i : ∀ x : κ → ℚ, (∀ l ∈ Set.range fun m t => ((v t).coeff m : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ ∑ t, x t • v t = 0 := fun x => by
    rw [Set.forall_mem_range, MvPolynomial.ext_iff]
    refine forall_congr' fun m => ?_
    simp only [dotProduct, coeff_sum, coeff_smul, smul_eq_mul, show (0 : MvPolynomial σ ℚ).coeff m = 0 from rfl, mul_comm (x _)]
    norm_cast
  obtain ⟨y, ⟨w223984, y2⟩, w501625⟩ := (w652651 κ R _ b n (by rintro _ ⟨m, rfl⟩ j; exact w174985 (Rat.castHom ℂ) (h j.1 m))).2 (X t₀)
    ((totalDegree_X t₀).trans_le (le_trans (by norm_num) b)) ⟨x, (i x).2 e, by simpa using z⟩
  obtain ⟨y, rfl⟩ : ∃ w : κ → ℤ, y = fun t => (w t : ℚ) := ⟨_, funext fun t => (Rat.coe_int_num_of_den_eq_one (y2 t).1).symm⟩
  replace y2 : ∀ t, |y t| ≤ A 1 R := fun t => by exact_mod_cast (show |(y t : ℚ)| ≤ A 1 R from (y2 t).2)
  obtain c | c := lt_or_gt_of_ne (show y t₀ ≠ 0 by simpa using w501625)
  exacts [⟨y, y2, c, (i _).1 w223984⟩, ⟨-y, by simpa using y2, neg_neg_of_pos c, by simpa using (i _).1 w223984⟩]
theorem w202739 (w652651 : w047011) (B : w524132 R) (n : Fintype.card σ ≤ R) (n' : Fintype.card κ ≤ R) {f : κ → MvPolynomial σ ℤ} {b : MvPolynomial σ ℤ}
    (h : ∀ i, w117227 R (f i)) (h' : w117227 R b) (v : ∀ x : σ → ℂ, (∀ i, aeval x (f i) = 0) → aeval x b = 0) : ∃ N e : ℕ, 0 < N ∧ N ≤ A 8 R ∧ e ≤ A 8 R ∧
      ∃ c : κ → MvPolynomial σ ℤ, (∀ i, w117227 (A 8 R) (c i)) ∧ N * b ^ e = ∑ i, c i * f i := by
  have o : ∀ {j}, 1 ≤ A j R := w220534 B (by norm_num)
  let q : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := map (algebraMap ℤ ℚ)
  have w168633 : Function.Injective q := map_injective _ Int.cast_injective
  have qs : ∀ P, w117227 R P → v071449 R (q P) := fun P s => ⟨(Finset.sup_mono (support_map_subset _ _)).trans s.1, fun m =>
    (congrArg (w123946 R) (coeff_map (algebraMap ℤ ℚ) P m)).mpr (w174985 (algebraMap ℤ ℚ) (((w809888 B).1 s).2 m))⟩
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨1, 1, one_pos, o, o, 0, fun _ => ⟨by simp, by simp⟩, by simp⟩
  have r : R + 1 ≤ A 1 R := ad B (j := 0) le_rfl o
  obtain ⟨c, c1, c2⟩ := w317588 (k := A 2 R) (f := fun i => q (f i)) n ((map_ne_zero_iff q w168633).2 z) (fun i => (qs _ (h i)).1) (qs b h').1
    (fun x m => (aeval_map_algebraMap ℚ x b).trans (v x fun i => (aeval_map_algebraMap ℚ x _).symm.trans (m i))) fun M d x s =>
      ((w891873.w643954 (M := M) (b := A 2 R) (w220534 B (j := 1) (by norm_num)) (Fintype.card_option.trans_le ((Nat.succ_le_succ n).trans r))
        (w891873.w237065 (Fintype.card_unit.trans_le o) _) (fun i j => (d i j).trans r) ((ack_mono_left _ (by norm_num : 5 ≤ 6)).trans_eq w160126.symm)).2 x 0
          fun i => by rw [s]; simp).imp fun y a => ⟨a.1, fun j => (a.2 j).trans_eq (mul_one _)⟩
  have u : R * A 2 R ≤ A 3 R := v665522 B (v381367 le_rfl) le_rfl
  replace c1 : ∀ i, (c i).totalDegree ≤ A 4 R := fun i => (c1 i).trans (ad B u u)
  have w801816 : ∀ i, (c i).support.card ≤ A 5 R := fun i => (w919638 (v381367 n) (c1 i)).trans (w191004 (k := 1) B)
  have w287050 : ∑ i, (c i).support.card ≤ A 6 R := (Finset.sum_le_card_nsmul _ _ _ fun i _ => w801816 i).trans (v665522 B (v381367 n') le_rfl)
  have w991243 : v071449 (A 3 R) (q b ^ A 2 R) := by
    have := w791833 (R := A 2 R) (s := .range (A 2 R)) (f := fun _ => q b) (v381367 n) (Finset.card_range _).le fun _ _ => w172116 (qs b h') (v381367 le_rfl)
    rw [Finset.prod_const, Finset.card_range] at this
    exact w172116 this (w191004 B)
  obtain ⟨y, w223984, y2, w501625⟩ := v957874 (κ := Option (Σ i, (c i).support)) (R := A 7 R) w652651 (w641148 B) (by
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]; exact ad B w287050 o)
    (v := fun t => t.elim (q b ^ A 2 R) fun t => monomial t.2.1 1 * q (f t.1)) (x := fun t => t.elim (-1) fun t => (c t.1).coeff t.2) (t₀ := none) (by
      rintro (_ | t) m
      · exact w758391 (w991243.2 m) (up le_rfl)
      · rw [Option.elim_some, coeff_monomial_mul', one_mul]
        split_ifs; exacts [w758391 ((qs _ (h _)).2 _) (v381367 le_rfl), w031921 o]) ((w075181 _ (fun i => q (f i)) _ _).trans (by
      rw [c2, Option.elim_none, neg_one_smul, neg_add_eq_zero]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) ((c i).as_sum.trans (Finset.sum_coe_sort _ _).symm))) (neg_ne_zero.2 one_ne_zero)
  replace w223984 : ∀ t, |y t| ≤ A 8 R := fun t => (w223984 t).trans_eq (congrArg _ w400815)
  replace w501625 := (w075181 _ (fun i => q (f i)) _ fun t => (y t : ℚ)).symm.trans w501625
  refine ⟨(y none).natAbs, A 2 R, Int.natAbs_pos.2 y2.ne, Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (w223984 none)), up le_rfl,
    fun i => ∑ m : (c i).support, monomial m.1 (y (some ⟨i, m⟩)), fun i => ⟨totalDegree_finsetSum_le fun m _ =>
      (totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans (up (c1 i))), w064912 fun _ => w223984 _⟩, w168633 ?_⟩
  rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos y2.le, map_mul, map_intCast, map_pow, ← zsmul_eq_mul, neg_smul, ← Int.cast_smul_eq_zsmul ℚ,
    neg_eq_of_add_eq_zero_right w501625]
  simp only [q, map_sum, map_mul, map_monomial, eq_intCast]
theorem w059513 (b : w524132 R) (n : Fintype.card σ ≤ R) {P : MvPolynomial σ ℤ} (h : w117227 R P) :
    w117227 (A 5 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ w117227 (A 5 R) (w285140 P) := by
  have o : ∀ {j}, 2 ≤ A j R := w220534 b (by norm_num)
  have n' : Fintype.card (σ ⊕ σ) ≤ A 3 R := up (Fintype.card_sum.trans_le (ad b (j := 0) n n))
  have : ∀ i, v071449 (A 3 R) (pderiv i P) := fun i => by
    rw [P.as_sum, map_sum]
    refine w172116 (w060607.w530893 (R := A 2 R) (up ((w919638 n h.1).trans (w191004 (j := 0) (k := 1) b))) fun m q => (w809888 (w641148 b)).1 ?_) (w191004 b)
    have l := (le_totalDegree q).trans h.1
    rw [pderiv_monomial]
    refine ⟨(totalDegree_monomial_le _ _).trans (v381367 ((Finsupp.degree_mono tsub_le_self).trans l)), fun a => ?_⟩
    rw [coeff_monomial]
    split_ifs
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (h.2 m) (Int.ofNat_le.2 ((Finsupp.le_degree i m).trans l)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
        ((Nat.cast_mul R R).ge.trans (Int.ofNat_le.2 (v665522 b (j := 1) (v381367 le_rfl) (v381367 le_rfl))))
    · simp
  exact ⟨(w809888 (w641148 b)).2 (w172116 (w060607.w100780 Sum.inl_injective ((w809888 b).1 h)) (v381367 le_rfl)), (w809888 (w641148 b)).2 (w172116
    (w060607.w530893 (R := A 4 R) (v381367 n) fun i _ => w172116 (w060607.w234773 n' (w060607.w100780 Sum.inl_injective (this i)) (w060607.w913296 (one_le_two.trans o) _) o)
      (w191004 b)) (w191004 b))⟩

end w399838.w788649
