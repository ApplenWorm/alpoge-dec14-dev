import Mathlib
import P.M88791
import P.M72770
import P.M10597

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.E.w044723

open MvPolynomial w733392.G

noncomputable section

theorem w141150 {ι J : Type} [Fintype J] (h : ℕ) (Ψ : J → ι →₀ ℤ) (k₀ : J)
    (hn : ∀ k, w316691 (Ψ k) ≤ 2 ^ h)
    (hex : ∃ v : J → ℚ, v k₀ ≠ 0 ∧ ∀ x : ι, ∑ k, v k * (Ψ k x : ℚ) = 0) :
    ∃ w : J → ℤ, w k₀ ≠ 0 ∧ (∀ k, |w k| ≤ 2 ^ (Fintype.card J * (2 * h + Fintype.card J))) ∧
      ∀ x : ι, ∑ k, w k * Ψ k x = 0 := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨v, w961853, w573381⟩ := hex
  obtain ⟨w, hw0, hwb, hw⟩ := w733392.G.w381672 ι (Fintype.card J) h (fun i => Ψ (e.symm i)) (e k₀)
    (fun i => hn _) ⟨fun i => v (e.symm i), by simpa using w961853, fun x => by
      show ∑ i, v (e.symm i) * (Ψ (e.symm i) x : ℚ) = 0
      rw [Equiv.sum_comp e.symm (fun k => v k * (Ψ k x : ℚ))]; exact w573381 x⟩
  refine ⟨fun k => w (e k), hw0, fun k => hwb _, fun x => ?_⟩
  have h2 := Equiv.sum_comp e (fun i => w i * Ψ (e.symm i) x)
  simp only [Equiv.symm_apply_apply] at h2
  rw [h2]; exact hw x

def w053897 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
  Finsupp.onFinset ((Finset.range T).sigma fun i => (P.coeff i).support)
    (fun x => if x.1 < T then (P.coeff x.1).coeff x.2 else 0) (by
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_range]
      split_ifs at hx with h
      · exact ⟨h, mem_support_iff.mpr hx⟩
      · exact absurd rfl hx)

theorem w961186 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ))
    (x : (_ : ℕ) × (Fin n →₀ ℕ)) :
    w053897 T P x = if x.1 < T then (P.coeff x.1).coeff x.2 else 0 := by
  unfold w053897; rw [Finsupp.onFinset_apply]

theorem w120143 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    w316691 (w053897 T P) ≤ ∑ i ∈ Finset.range T, w061632 (P.coeff i) := by
  classical
  unfold w316691 w061632
  calc ∑ x ∈ (w053897 T P).support, ((w053897 T P) x).natAbs
      ≤ ∑ x ∈ (Finset.range T).sigma (fun i => (P.coeff i).support), ((w053897 T P) x).natAbs :=
        Finset.sum_le_sum_of_subset (by unfold w053897; exact Finsupp.support_onFinset_subset)
    _ = ∑ i ∈ Finset.range T, ∑ c ∈ (P.coeff i).support, ((P.coeff i).coeff c).natAbs := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro c _
        rw [w961186, if_pos (Finset.mem_range.mp hi)]

theorem w098108 {n : ℕ} : w061632 (0 : MvPolynomial (Fin n) ℤ) = 0 := by simp [w061632]

theorem w100930 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∑ i ∈ Finset.range T, w061632 (P.coeff i) ≤ ∑ i ∈ P.support, w061632 (P.coeff i) := by
  classical
  calc ∑ i ∈ Finset.range T, w061632 (P.coeff i)
      ≤ ∑ i ∈ Finset.range T ∪ P.support, w061632 (P.coeff i) :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ i ∈ P.support, w061632 (P.coeff i) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        rw [Polynomial.notMem_support_iff.mp hx, w098108]

theorem w956699 {n : ℕ} (T : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    w316691 (w053897 T (Polynomial.C p)) ≤ w061632 p := by
  refine le_trans (w120143 T _) (le_trans (w100930 T _) ?_)
  refine le_trans (Finset.sum_le_sum_of_subset (Polynomial.support_C_subset p)) ?_
  simp

theorem w782610 {n : ℕ} (T i' : ℕ) (s : Fin n →₀ ℕ)
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    w316691 (w053897 T (Polynomial.monomial i' (monomial s 1) * P)) ≤
      ∑ k ∈ P.support, w061632 (P.coeff k) := by
  refine le_trans (w120143 T _) ?_
  have w220495 : ∀ i, w061632 ((Polynomial.monomial i' (monomial s 1) * P).coeff i) ≤
      if i' ≤ i then w061632 (P.coeff (i - i')) else 0 := by
    intro i
    rw [w041933]
    split_ifs
    · refine le_trans (w688363.w311333 _ _) ?_
      rw [w688363.w594352]; simp
    · simp [w098108]
  refine le_trans (Finset.sum_le_sum fun i _ => w220495 i) ?_
  calc ∑ i ∈ Finset.range T, (if i' ≤ i then w061632 (P.coeff (i - i')) else 0)
      ≤ ∑ i ∈ Finset.range (i' + T), (if i' ≤ i then w061632 (P.coeff (i - i')) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
    _ = ∑ k ∈ Finset.range T, w061632 (P.coeff k) := by
        rw [Finset.sum_range_add]
        rw [Finset.sum_eq_zero (fun i hi => if_neg (by simp at hi; omega)), zero_add]
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    _ ≤ _ := w100930 T P

def w611102 {n : ℕ} (z0 T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) :
    Finset ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) :=
  (w534134 (n := n) z0 ×ˢ Finset.range T).sigma supp

def w468289 {R : Type} [CommRing R] {n : ℕ} (T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ))
    (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R) (j : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
  ∑ i ∈ Finset.range T, Polynomial.monomial i (∑ s ∈ supp (j, i), monomial s (a ⟨(j, i), s⟩))

theorem w147768 {R : Type} [CommRing R] {n : ℕ} (i' i : ℕ) (s c : Fin n →₀ ℕ) (r : R)
    (P : Polynomial (MvPolynomial (Fin n) R)) :
    ((Polynomial.monomial i' (monomial s r) * P).coeff i).coeff c =
      r * ((Polynomial.monomial i' (monomial s 1) * P).coeff i).coeff c := by
  rw [w041933, w041933]
  split_ifs
  · rw [coeff_monomial_mul', coeff_monomial_mul']; split_ifs <;> simp
  · simp

theorem w134895 {R : Type} [CommRing R] {n : ℕ} (z0 T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) R)) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((∑ j ∈ w534134 (n := n) z0, w468289 T supp a j * Q j).coeff i).coeff c =
      ∑ t ∈ w611102 z0 T supp,
        a t * ((Polynomial.monomial t.1.2 (monomial t.2 1) * Q t.1.1).coeff i).coeff c := by
  rw [w611102, Finset.sum_sigma, Finset.sum_product]
  simp only [w468289, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro s _
  exact w147768 _ _ _ _ _ _

theorem w928224 {R : Type} [CommRing R] {n : ℕ} (T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (j : Fin n) (k : ℕ) :
    (w468289 T supp a j).coeff k =
      if k < T then ∑ s ∈ supp (j, k), monomial s (a ⟨(j, k), s⟩) else 0 := by
  simp [w468289, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem w176238 {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (m : Fin n →₀ ℕ) :
    (∑ s ∈ S, monomial s (b s)).coeff m = if m ∈ S then b m else 0 := by
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

theorem w812604 {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (B : ℕ) (hS : ∀ s ∈ S, s.degree ≤ B) :
    (∑ s ∈ S, monomial s (b s)).totalDegree ≤ B := by
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  exact le_trans (totalDegree_monomial_le _ _) (hS s hs)

theorem w797177 {R : Type} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : p.totalDegree ≤ B) : p.support.card ≤ (B + 1) ^ n := by
  classical
  have : (Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).card = (B + 1) ^ n := by simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun s : Fin n →₀ ℕ => (fun k => s k : Fin n → ℕ))
  · intro s hs
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro k; have := w490466 hs k; omega
  · intro s _ t _ hst
    exact Finsupp.ext (fun k => congrFun hst k)

theorem w676826 {S : Type} [CommSemiring S] (P Q R : Polynomial S) (i : ℕ)
    (h : ∀ k ≤ i, P.coeff k = Q.coeff k) : (P * R).coeff i = (Q * R).coeff i := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

theorem w687273 {R : Type} [CommRing R] {n : ℕ} {I : Type} [Fintype I] (v : I → R)
    (Ψ : I → MvPolynomial (Fin n) R) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((Polynomial.C (∑ ι, v ι • Ψ ι)).coeff i).coeff c =
      ∑ ι, v ι * ((Polynomial.C (Ψ ι)).coeff i).coeff c := by
  simp only [Polynomial.coeff_C]
  split_ifs
  · simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  · simp

theorem w814992 (n z0 T' ω w109557 h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) ℤ)
    (hL : ∀ j : Fin n, z0 ≤ j.val → w813283 j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ w109557)
    (w307015 : ∀ ι, w061632 (Ψ ι) ≤ 2 ^ h)
    (w201026 : ∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, w061632 ((Rel j).coeff i) ≤ 2 ^ h)
    (hcard : T' * (∏ j ∈ w534134 (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (w109557 + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ ((Fintype.card I + n * T' * (w109557 + ω * T' + 1) ^ n) *
        (2 * h + (Fintype.card I + n * T' * (w109557 + ω * T' + 1) ^ n)))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ w109557 + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤
          2 ^ ((Fintype.card I + n * T' * (w109557 + ω * T' + 1) ^ n) *
            (2 * h + (Fintype.card I + n * T' * (w109557 + ω * T' + 1) ^ n)))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ w534134 (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have w168630 : ∀ p : MvPolynomial (Fin n) ℤ, (φ p).totalDegree = p.totalDegree := by
    intro p; unfold MvPolynomial.totalDegree; rw [support_map_of_injective p hinj]
  let w307326 : Fin n → Polynomial (MvPolynomial (Fin n) ℚ) := fun j => (Rel j).map φ
  let w647884 : I → MvPolynomial (Fin n) ℚ := fun ι => φ (Ψ ι)
  have w549564 : ∀ j : Fin n, z0 ≤ j.val → w813283 j ((w307326 j).coeff 0) := by
    intro j hj
    obtain ⟨⟨w573381, hc⟩, hd⟩ := hL j hj
    simp only [w307326, Polynomial.coeff_map]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [vars_map_of_injective _ hinj]; exact w573381
    · rw [w168630, coeff_map]; simpa using hc
    · rw [w168630]; exact hd
  have w972332 : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((w307326 j).coeff i).totalDegree ≤ ω * i := by
    intro j hj i hi; simp only [w307326, Polynomial.coeff_map, w168630]; exact hω j hj i hi
  have w148388 : ∀ ι, (w647884 ι).totalDegree ≤ w109557 := by intro ι; simp only [w647884, w168630]; exact hΨ ι
  have w257701 : T' * (∏ j ∈ w534134 (n := n) z0, ((w307326 j).coeff 0).totalDegree) *
      (w109557 + ω * T' + 1) ^ z0 < Fintype.card I := by
    simp only [w307326, Polynomial.coeff_map, w168630]; exact hcard
  obtain ⟨w972854, w273086, w138673, w824778, w098205⟩ := w409920 ℚ n z0 T' ω w109557 w307326 I w647884 w549564 w972332 w148388 w257701
  obtain ⟨ι₀, w990036⟩ := Function.ne_iff.mp w273086
  let supp : Fin n × ℕ → Finset (Fin n →₀ ℕ) := fun p => ((w138673 p.1).coeff p.2).support
  let w591434 := w611102 z0 T' supp
  let col : I ⊕ w591434 → ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
    Sum.elim (fun ι => w053897 T' (Polynomial.C (Ψ ι)))
      (fun t => w053897 T' (Polynomial.monomial t.1.1.2 (monomial t.1.2 1) * Rel t.1.1.1))
  have w920028 : ∀ t ∈ w591434, z0 ≤ t.1.1.val ∧ t.1.2 < T' ∧ t.2 ∈ supp t.1 := by
    intro t ht
    simp only [w591434, w611102, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, w273491] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hn : ∀ k, w316691 (col k) ≤ 2 ^ h := by
    rintro (ι | t)
    · exact le_trans (w956699 T' _) (w307015 ι)
    · exact le_trans (w782610 T' _ _ _) (w201026 _ (w920028 t.1 t.2).1)
  let w564880 : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℚ := fun t => ((w138673 t.1.1).coeff t.1.2).coeff t.2
  let w039537 : I ⊕ w591434 → ℚ := Sum.elim w972854 (fun t => -w564880 t.1)
  have hcast : ∀ (P : Polynomial (MvPolynomial (Fin n) ℤ)) (i : ℕ) (c : Fin n →₀ ℕ),
      (((P.coeff i).coeff c : ℤ) : ℚ) = ((P.map φ).coeff i).coeff c := by
    intro P i c; simp [φ, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have w264356 : ∀ (i' : ℕ) (s : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)),
      (Polynomial.monomial i' (monomial s 1) * P).map φ = Polynomial.monomial i' (monomial s 1) * P.map φ := by
    intro i' s P; simp [φ, Polynomial.map_mul, Polynomial.map_monomial, MvPolynomial.map_monomial]
  have hrel : ∀ x, ∑ k, w039537 k * ((col k x : ℤ) : ℚ) = 0 := by
    rintro ⟨i, c⟩
    rw [Fintype.sum_sum_type]
    simp only [w039537, col, Sum.elim_inl, Sum.elim_inr, w961186]
    by_cases hi : i < T'
    · simp only [if_pos hi, hcast, w264356, Polynomial.map_C]
      rw [Finset.sum_coe_sort w591434 (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => -w564880 t *
        ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℚ)) * Polynomial.map φ (Rel t.1.1)).coeff i).coeff c)]
      have hA' : ((∑ j ∈ w534134 (n := n) z0, w468289 T' supp w564880 j * w307326 j).coeff i) =
          ((∑ j ∈ w534134 (n := n) z0, w138673 j * w307326 j).coeff i) := by
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl; intro j _
        apply w676826; intro k hk
        rw [w928224, if_pos (by omega)]
        exact support_sum_monomial_coeff _
      have hE := congrArg (fun p => p.coeff c) (w098205 i hi)
      simp only [Polynomial.coeff_sub, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hE
      rw [← hA', w134895, w687273] at hE
      simp only [neg_mul, Finset.sum_neg_distrib]
      simpa [w647884, w307326, w591434, sub_eq_add_neg] using hE
    · simp [if_neg hi]
  obtain ⟨w, hw0, hwb, hw⟩ := w141150 h col (Sum.inl ι₀) hn ⟨w039537, by simpa [w039537] using w990036, hrel⟩
  let w782877 : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℤ :=
    fun x => if hx : x ∈ w591434 then w (Sum.inr ⟨x, hx⟩) else 0
  have w345908 : ∀ t : w591434, w782877 t.1 = w (Sum.inr t) := fun t => by simp [w782877, t.2]
  have w513829 : Fintype.card (I ⊕ w591434) ≤ Fintype.card I + n * T' * (w109557 + ω * T' + 1) ^ n := by
    rw [Fintype.card_sum, Fintype.card_coe]
    apply Nat.add_le_add_left
    simp only [w591434, w611102]
    rw [Finset.card_sigma]
    calc ∑ p ∈ w534134 (n := n) z0 ×ˢ Finset.range T', (supp p).card
        ≤ ∑ p ∈ w534134 (n := n) z0 ×ˢ Finset.range T', (w109557 + ω * T' + 1) ^ n := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_product, Finset.mem_range] at hp
          apply w797177
          exact le_trans (w824778 p.1 p.2) (by have := Nat.mul_le_mul_left ω (le_of_lt hp.2); omega)
      _ = (w534134 (n := n) z0).card * T' * (w109557 + ω * T' + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ n * T' * (w109557 + ω * T' + 1) ^ n := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hbound : ∀ k, |w k| ≤ 2 ^ ((Fintype.card I + n * T' * (w109557 + ω * T' + 1) ^ n) *
      (2 * h + (Fintype.card I + n * T' * (w109557 + ω * T' + 1) ^ n))) := fun k =>
    le_trans (hwb k) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul w513829 (by omega)))
  refine ⟨fun ι => w (Sum.inl ι), ?_, fun ι => hbound _,
    w468289 T' supp (fun x => -w782877 x), ?_, ?_, ?_⟩
  · intro w573381; exact hw0 (by simpa using congrFun w573381 ι₀)
  · intro j i
    rw [w928224]
    split_ifs
    · exact w812604 _ _ _ (fun s hs => le_trans (le_totalDegree hs) (w824778 j i))
    · simp
  · intro j i mon
    rw [w928224]
    split_ifs
    · rw [w176238]
      split_ifs
      · rw [abs_neg]
        by_cases hx : (⟨(j, i), mon⟩ : (_ : Fin n × ℕ) × (Fin n →₀ ℕ)) ∈ w591434
        · simp only [w782877, dif_pos hx]; exact hbound _
        · simp only [w782877, dif_neg hx, abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]; positivity
  · intro i hi
    ext c
    have hG := hw ⟨i, c⟩
    rw [Fintype.sum_sum_type] at hG
    simp only [col, Sum.elim_inl, Sum.elim_inr, w961186, if_pos hi, ← w345908] at hG
    rw [Finset.sum_coe_sort w591434 (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => w782877 t *
      ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℤ)) * Rel t.1.1).coeff i).coeff c)] at hG
    rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub, w687273, w134895]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hG

end

end w733392.E.w044723

namespace w733392.E

theorem w709375 : w733392.E.w298552 := by
  intro n z0 T' ω w109557 h Rel I _ Ψ hL hω hΨ w307015 w201026 hcard
  exact w733392.E.w044723.w814992 n z0 T' ω w109557 h Rel I Ψ hL hω hΨ w307015 w201026 hcard

end w733392.E
