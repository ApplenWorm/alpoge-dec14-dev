import Mathlib
import P.M24674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.E.w044723

open MvPolynomial MonomialOrder

noncomputable section

abbrev w097175 (n : ℕ) : MonomialOrder (Fin n) := MonomialOrder.degLex (σ := (Fin n)ᵒᵈ)

theorem w519248 {F : Type} [CommSemiring F] {n : ℕ} (f : MvPolynomial (Fin n) F) :
    ((w097175 n).degree f).degree = f.totalDegree :=
  MvPolynomial.degree_degLexDegree (σ := (Fin n)ᵒᵈ) (f := f)

theorem w616597 {F : Type} [CommSemiring F] {n : ℕ} {f g : MvPolynomial (Fin n) F}
    (h : (w097175 n).degree f ≼[w097175 n] (w097175 n).degree g) : f.totalDegree ≤ g.totalDegree :=
  MvPolynomial.degLex_totalDegree_monotone (σ := (Fin n)ᵒᵈ) h

theorem w002602 {n : ℕ} (c : Fin n →₀ ℕ) (k : Fin n) : c k ≤ c.degree := by
  classical
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (f := fun i => c i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem w490466 {R : Type} [CommSemiring R] {n : ℕ} {p : MvPolynomial (Fin n) R}
    {c : Fin n →₀ ℕ} (hc : c ∈ p.support) (k : Fin n) : c k ≤ p.totalDegree :=
  le_trans (w002602 c k) (le_totalDegree hc)

theorem w507588 {n : ℕ} (c : Fin n →₀ ℕ) {j k : Fin n} (hjk : k ≠ j) :
    c k + c j ≤ c.degree := by
  classical
  rw [Finsupp.degree_eq_sum, ← Finset.sum_pair hjk]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem w049469 {F : Type} [Field F] {n : ℕ} (j : Fin n) (f : MvPolynomial (Fin n) F)
    (hf : w796539 j f) : (w097175 n).degree f = Finsupp.single j f.totalDegree := by
  classical
  obtain ⟨w573381, hc⟩ := hf
  have hmem : Finsupp.single j f.totalDegree ∈ f.support := mem_support_iff.mpr hc
  have hle : ∀ c ∈ f.support, c ≼[w097175 n] Finsupp.single j f.totalDegree := by
    intro c hcs
    by_cases hce : c = Finsupp.single j f.totalDegree
    · rw [hce]
    · apply le_of_lt
      have w795580 : c.degree ≤ f.totalDegree := le_totalDegree hcs
      have w579418 : ∀ k : Fin n, j < k → c k = 0 := by
        intro k hk
        by_contra w713276
        have hkv : k ∈ f.vars := (mem_vars_iff_mem_support k).mpr ⟨c, hcs, Finsupp.mem_support_iff.mpr w713276⟩
        have := w573381 hkv
        simp only [v746011, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact absurd hk (not_lt.mpr this)
      have hj : c j < f.totalDegree := by
        rcases lt_or_eq_of_le (le_trans (w002602 c j) w795580) with h | h
        · exact h
        · exfalso; apply hce
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [h]
          · have := w507588 c hkj
            rw [Finsupp.single_apply, if_neg (Ne.symm hkj)]
            have h2 : c.degree = c j := by
              have := w002602 c j
              omega
            omega
      have key : toDegLex (α := (Fin n)ᵒᵈ →₀ ℕ) c <
          toDegLex (α := (Fin n)ᵒᵈ →₀ ℕ) (Finsupp.single j f.totalDegree) := by
        rw [Finsupp.DegLex.lt_iff]
        simp only [ofDegLex_toDegLex]
        rcases lt_or_eq_of_le w795580 with h | h
        · left; exact lt_of_lt_of_eq h (Finsupp.degree_single j f.totalDegree).symm
        · right
          refine ⟨h.trans (Finsupp.degree_single j f.totalDegree).symm, ?_⟩
          rw [Finsupp.Lex.lt_iff]
          refine ⟨OrderDual.toDual j, ?_, ?_⟩
          · intro k hk
            have hk' : j < OrderDual.ofDual k := hk
            have h1 : c (OrderDual.ofDual k) = 0 := w579418 _ hk'
            have h2 : (Finsupp.single j f.totalDegree) (OrderDual.ofDual k) = 0 := by
              rw [Finsupp.single_apply, if_neg (ne_of_lt hk')]
            exact h1.trans h2.symm
          · show c j < (Finsupp.single j f.totalDegree) j
            rw [Finsupp.single_eq_same]; exact hj
      exact (MonomialOrder.degLex_lt_iff (σ := (Fin n)ᵒᵈ)).mpr key
  apply (w097175 n).toSyn.injective
  apply le_antisymm
  · exact (MonomialOrder.degree_le_iff).mpr hle
  · exact MonomialOrder.le_degree hmem

def v035323 {F : Type} [CommSemiring F] {n : ℕ} (z0 : ℕ) (e : Fin n → ℕ)
    (r : MvPolynomial (Fin n) F) : Prop :=
  ∀ c ∈ r.support, ∀ j : Fin n, z0 ≤ j.val → c j < e j

theorem w273491 {n : ℕ} (z0 : ℕ) (j : Fin n) : j ∈ w534134 (n := n) z0 ↔ z0 ≤ j.val := by
  simp [w534134]

theorem w258714 {F : Type} [Field F] {n : ℕ} (z0 : ℕ) (b : Fin n → MvPolynomial (Fin n) F)
    (hb : ∀ j : Fin n, z0 ≤ j.val → w813283 j (b j)) (f : MvPolynomial (Fin n) F) :
    ∃ (g : Fin n → MvPolynomial (Fin n) F) (r : MvPolynomial (Fin n) F),
      f = ∑ j ∈ w534134 z0, g j * b j + r ∧
      (∀ j, g j = 0 ∨ (g j).totalDegree + (b j).totalDegree ≤ f.totalDegree) ∧
      r.totalDegree ≤ f.totalDegree ∧ v035323 z0 (fun j => (b j).totalDegree) r := by
  classical
  let w128421 : {j : Fin n // z0 ≤ j.val} → MvPolynomial (Fin n) F := fun j => b j.1
  have w795580 : ∀ j : {j : Fin n // z0 ≤ j.val},
      (w097175 n).degree (w128421 j) = Finsupp.single j.1 (b j.1).totalDegree :=
    fun j => w049469 j.1 (b j.1) (hb j.1 j.2).1
  have hunit : ∀ j, IsUnit ((w097175 n).leadingCoeff (w128421 j)) := by
    intro j
    rw [isUnit_iff_ne_zero, MonomialOrder.leadingCoeff, w795580 j]
    exact (hb j.1 j.2).1.2
  obtain ⟨g, r, hf, hgd, hr⟩ := (w097175 n).div hunit f
  let G : Fin n → MvPolynomial (Fin n) F := fun j => if h : z0 ≤ j.val then g ⟨j, h⟩ else 0
  have hsum : Finsupp.linearCombination (MvPolynomial (Fin n) F) w128421 g =
      ∑ j ∈ w534134 z0, G j * b j := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i => by simp)]
    rw [Finset.sum_subtype (w534134 z0) (fun x => w273491 z0 x)]
    apply Finset.sum_congr rfl
    intro x _
    simp [G, x.2, w128421, smul_eq_mul, mul_comm]
  have w055743 : ∀ j : Fin n, z0 ≤ j.val → b j ≠ 0 := by
    intro j hj h0
    have := (hb j hj).1.2
    rw [h0] at this
    simp at this
  have w688451 : ∀ j, G j = 0 ∨ (G j).totalDegree + (b j).totalDegree ≤ f.totalDegree := by
    intro j
    by_cases hj : z0 ≤ j.val
    · by_cases hg : g ⟨j, hj⟩ = 0
      · left; simp [G, hj, hg]
      · right
        have h1 := w616597 (hgd ⟨j, hj⟩)
        have h2 : (w128421 ⟨j, hj⟩ * g ⟨j, hj⟩).totalDegree = (b j).totalDegree + (g ⟨j, hj⟩).totalDegree :=
          totalDegree_mul_of_isDomain (w055743 j hj) hg
        have h3 : G j = g ⟨j, hj⟩ := by simp [G, hj]
        rw [h3]
        omega
    · left; simp [G, hj]
  have hr' : r = f - ∑ j ∈ w534134 z0, G j * b j := by
    rw [← hsum]; exact eq_sub_of_add_eq' hf.symm
  refine ⟨G, r, ?_, w688451, ?_, ?_⟩
  · rw [← hsum]; exact hf
  · rw [hr']
    refine le_trans (totalDegree_sub _ _) (max_le le_rfl ?_)
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    rcases w688451 j with h | h
    · simp [h]
    · exact le_trans (totalDegree_mul _ _) (by omega)
  · intro c hc j hj
    have := hr c hc ⟨j, hj⟩
    rw [w795580 ⟨j, hj⟩, Finsupp.single_le_iff] at this
    exact not_le.mp this

theorem w333593 {F : Type} [Field F] {n : ℕ} (z0 ω w109557 : ℕ)
    (Rel A : Fin n → Polynomial (MvPolynomial (Fin n) F))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hA : ∀ j a, (A j).coeff a = 0 ∨
      ((A j).coeff a).totalDegree + ((Rel j).coeff 0).totalDegree ≤ w109557 + ω * a)
    (i : ℕ) : ((∑ j ∈ w534134 z0, A j * Rel j).coeff i).totalDegree ≤ w109557 + ω * i := by
  rw [Polynomial.finsetSum_coeff]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun j hj => ?_)
  rw [Polynomial.coeff_mul]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun x hx => ?_)
  have hj' := (w273491 z0 j).mp hj
  rcases x with ⟨a, b⟩
  dsimp only at hx ⊢
  have hx' : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  subst hx'
  rcases hA j a with h | h
  · simp [h]
  · refine le_trans (totalDegree_mul _ _) ?_
    by_cases h2 : b = 0
    · subst h2; simp only [Nat.add_zero]; exact le_trans (by omega) h
    · have := hω j hj' b (by omega)
      rw [mul_add]
      nlinarith

theorem w041933 {S : Type} [CommSemiring S] (i' i : ℕ) (m : S) (P : Polynomial S) :
    (Polynomial.monomial i' m * P).coeff i = if i' ≤ i then m * P.coeff (i - i') else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

theorem reduce {F : Type} [Field F] {n : ℕ} (z0 ω w109557 : ℕ)
    (Rel : Fin n → Polynomial (MvPolynomial (Fin n) F))
    (hL : ∀ j : Fin n, z0 ≤ j.val → w813283 j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (P : Polynomial (MvPolynomial (Fin n) F)) (hP : ∀ i, (P.coeff i).totalDegree ≤ w109557 + ω * i) :
    ∀ T : ℕ, ∃ (A : Fin n → Polynomial (MvPolynomial (Fin n) F))
      (R : Polynomial (MvPolynomial (Fin n) F)),
      (∀ j a, (A j).coeff a = 0 ∨
        ((A j).coeff a).totalDegree + ((Rel j).coeff 0).totalDegree ≤ w109557 + ω * a) ∧
      (∀ a, (R.coeff a).totalDegree ≤ w109557 + ω * a ∧
        v035323 z0 (fun j => ((Rel j).coeff 0).totalDegree) (R.coeff a)) ∧
      (∀ j a, T ≤ a → (A j).coeff a = 0) ∧ (∀ a, T ≤ a → R.coeff a = 0) ∧
      ∀ i < T, (P - ∑ j ∈ w534134 z0, A j * Rel j - R).coeff i = 0 := by
  intro T
  induction T with
  | zero =>
    refine ⟨0, 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro j a; left; simp
    · intro a; simp [v035323]
    · intro j a _; simp
    · intro a _; simp
    · intro i hi; omega
  | succ T ih =>
    obtain ⟨A, R, hA, hR, w671926, w221876, heq⟩ := ih
    set Q := P - ∑ j ∈ w534134 z0, A j * Rel j - R with hQ
    have w308868 : ∀ i, (Q.coeff i).totalDegree ≤ w109557 + ω * i := by
      intro i
      rw [hQ, Polynomial.coeff_sub, Polynomial.coeff_sub]
      exact le_trans (totalDegree_sub _ _) (max_le (le_trans (totalDegree_sub _ _)
        (max_le (hP i) (w333593 z0 ω w109557 Rel A hω hA i))) (hR i).1)
    obtain ⟨g, r, hgr, hg, hr, w418967⟩ := w258714 z0 (fun j => (Rel j).coeff 0) hL (Q.coeff T)
    let g' : Fin n → MvPolynomial (Fin n) F := fun j => if z0 ≤ j.val then g j else 0
    refine ⟨fun j => A j + Polynomial.monomial T (g' j), R + Polynomial.monomial T r,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j a
      simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
      by_cases ha : T = a
      · subst ha
        rw [w671926 j T le_rfl, zero_add, if_pos rfl]
        by_cases hj : z0 ≤ j.val
        · rcases hg j with h | h
          · left; simp [g', hj, h]
          · right; simp only [g', hj, if_true]; exact le_trans h (w308868 T)
        · left; simp [g', hj]
      · rw [if_neg ha, add_zero]; exact hA j a
    · intro a
      simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
      by_cases ha : T = a
      · subst ha
        rw [w221876 T le_rfl, zero_add, if_pos rfl]
        exact ⟨le_trans hr (w308868 T), w418967⟩
      · rw [if_neg ha, add_zero]; exact hR a
    · intro j a ha
      simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
      rw [w671926 j a (by omega), if_neg (by omega), add_zero]
    · intro a ha
      simp only [Polynomial.coeff_add, Polynomial.coeff_monomial]
      rw [w221876 a (by omega), if_neg (by omega), add_zero]
    · intro i hi
      have w354342 : P - ∑ j ∈ w534134 z0, (A j + Polynomial.monomial T (g' j)) * Rel j -
          (R + Polynomial.monomial T r) =
          Q - ∑ j ∈ w534134 z0, Polynomial.monomial T (g' j) * Rel j - Polynomial.monomial T r := by
        rw [hQ]; simp only [add_mul, Finset.sum_add_distrib]; ring
      rw [w354342, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      simp only [w041933, Polynomial.coeff_monomial]
      by_cases w941877 : i < T
      · rw [heq i w941877]
        simp [not_le.mpr w941877, (ne_of_lt w941877).symm]
      · have w012664 : i = T := by omega
        subst w012664
        have hs : ∑ j ∈ w534134 z0, (if i ≤ i then g' j * (Rel j).coeff (i - i) else 0) =
            ∑ j ∈ w534134 z0, g j * (Rel j).coeff 0 := by
          apply Finset.sum_congr rfl; intro j hj; simp [g', (w273491 z0 j).mp hj]
        rw [hs, if_pos rfl, hgr]; ring

theorem w409920 (F : Type) [Field F] (n z0 T' ω w109557 : ℕ)
    (Rel : Fin n → Polynomial (MvPolynomial (Fin n) F))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) F)
    (hL : ∀ j : Fin n, z0 ≤ j.val → w813283 j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ w109557)
    (hcard : T' * (∏ j ∈ w534134 (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (w109557 + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → F, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) F),
      (∀ j i, ((A j).coeff i).totalDegree ≤ w109557 + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ w534134 (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  have hP : ∀ ι i, ((Polynomial.C (Ψ ι)).coeff i).totalDegree ≤ w109557 + ω * i := by
    intro ι i
    rw [Polynomial.coeff_C]
    split_ifs
    · exact le_trans (hΨ ι) (Nat.le_add_right _ _)
    · simp
  choose A R hA hR w671926 w221876 heq using
    fun ι => reduce z0 ω w109557 Rel hL hω (Polynomial.C (Ψ ι)) (hP ι) T'
  let w236842 : Fin n → ℕ := fun j => if z0 ≤ j.val then ((Rel j).coeff 0).totalDegree else w109557 + ω * T' + 1
  let toMon : ((j : Fin n) → Fin (w236842 j)) → (Fin n →₀ ℕ) :=
    fun β => Finsupp.equivFunOnFinite.symm (fun j => (β j : ℕ))
  let w : I → (Fin T' × ((j : Fin n) → Fin (w236842 j))) → F :=
    fun ι x => ((R ι).coeff x.1).coeff (toMon x.2)
  have w382820 : Fintype.card (Fin T' × ((j : Fin n) → Fin (w236842 j))) < Fintype.card I := by
    refine lt_of_le_of_lt ?_ hcard
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have hp : ∏ j, w236842 j = (∏ j ∈ w534134 (n := n) z0, ((Rel j).coeff 0).totalDegree) *
        (w109557 + ω * T' + 1) ^ (Finset.univ.filter fun j : Fin n => ¬ z0 ≤ j.val).card := by
      simp only [w236842]
      rw [Finset.prod_ite, Finset.prod_const]
      rfl
    rw [hp]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (Nat.succ_pos _)
    calc (Finset.univ.filter fun j : Fin n => ¬ z0 ≤ j.val).card ≤ (Finset.range z0).card := by
          apply Finset.card_le_card_of_injOn (fun j => j.val)
          · intro j hj
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj
            simp only [Finset.coe_range, Set.mem_Iio]; omega
          · intro a _ b _ h; exact Fin.ext h
      _ = z0 := Finset.card_range z0
  have w804191 : ¬ LinearIndependent F w := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨g, hg, ι₀, w990036⟩ := Fintype.not_linearIndependent_iff.mp w804191
  have hC : ∀ (a : F) (p : MvPolynomial (Fin n) F), Polynomial.C (a • p) = a • Polynomial.C p := by
    intro a p; ext k : 1; simp only [Polynomial.coeff_C, Polynomial.coeff_smul]; split_ifs <;> simp
  refine ⟨g, fun h => w990036 (by simp [h]), fun j => ∑ ι, g ι • A ι j, ?_, ?_⟩
  · intro j i
    rw [Polynomial.finsetSum_coeff]
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun ι _ => ?_)
    rw [Polynomial.coeff_smul]
    refine le_trans (totalDegree_smul_le _ _) ?_
    rcases hA ι j i with h | h
    · simp [h]
    · omega
  · intro i hi
    have w354342 : Polynomial.C (∑ ι, g ι • Ψ ι) - ∑ j ∈ w534134 (n := n) z0, (∑ ι, g ι • A ι j) * Rel j
        = ∑ ι, g ι • (Polynomial.C (Ψ ι) - ∑ j ∈ w534134 (n := n) z0, A ι j * Rel j - R ι) +
          ∑ ι, g ι • R ι := by
      rw [← Finset.sum_add_distrib]
      simp only [smul_sub, sub_add_cancel, map_sum, hC, Finset.sum_mul, smul_mul_assoc,
        Finset.smul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    rw [w354342, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_smul, heq _ i hi, smul_zero, Finset.sum_const_zero, zero_add]
    ext c
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases w046396 : ∀ j, c j < w236842 j
    · have h1 := congrFun hg ⟨⟨i, hi⟩, fun j => ⟨c j, w046396 j⟩⟩
      have h2 : toMon (fun j => ⟨c j, w046396 j⟩) = c := by
        ext j; simp [toMon]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, h2] at h1
      exact h1
    · push Not at w046396
      obtain ⟨j, hj⟩ := w046396
      apply Finset.sum_eq_zero
      intro ι _
      by_cases hc : c ∈ ((R ι).coeff i).support
      · exfalso
        by_cases w261566 : z0 ≤ j.val
        · have := (hR ι i).2 c hc j w261566
          dsimp only at this
          simp only [w236842, w261566, if_true] at hj
          omega
        · have h1 := w490466 hc j
          have h2 := (hR ι i).1
          have h3 : ω * i ≤ ω * T' := Nat.mul_le_mul_left _ (le_of_lt hi)
          simp only [w236842, w261566, if_false] at hj
          omega
      · rw [MvPolynomial.notMem_support_iff.mp hc, mul_zero]

end

end w733392.E.w044723

namespace w733392.E

theorem w658531 : w733392.E.w711892 := by
  intro n z0 T' ω w109557 Rel I _ Ψ hL hω hΨ hcard
  exact w733392.E.w044723.w409920 ℚ n z0 T' ω w109557 Rel I Ψ hL hω hΨ hcard

end w733392.E
