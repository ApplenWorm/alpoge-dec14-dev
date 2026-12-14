module
public import P.M81242

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial w439130.V.w618655
open w439130.V.w214750.v126221 (subst)
open w439130.w966260.w930355 (v721114 w526300)

namespace w712465

section Norm
variable {σ τ : Type}

theorem w567830 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    w526300 P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold w526300
  refine Finset.sum_subset h fun m _ hm => ?_
  simp [notMem_support_iff.mp hm]

theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  rw [w567830 (P + Q) (P.support ∪ Q.support) support_add,
    w567830 P (P.support ∪ Q.support) Finset.subset_union_left,
    w567830 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem w856059 {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    w526300 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w526300]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w187810 _ _).trans (Nat.add_le_add_left ih _)

theorem w289370 (m : σ →₀ ℕ) (c : ℤ) : w526300 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w526300]
  · simp [w526300, support_monomial, hc]

theorem w748342 (P Q : MvPolynomial σ ℤ) : w526300 (P * Q) ≤ w526300 P * w526300 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w856059 _ _).trans ?_
  unfold w526300
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (w856059 _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [monomial_mul_monomial, w289370, Int.natAbs_mul]

theorem w192587 {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    w526300 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, ← monomial_zero', w289370]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w748342 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w473754 (P : MvPolynomial σ ℤ) (n : ℕ) : w526300 (P ^ n) ≤ w526300 P ^ n := by
  simpa using w192587 (Finset.range n) fun _ => P

theorem w115417 {π : Type} (q : π → ℤ) {B d : ℕ} (hB : 1 ≤ B) (hq : ∀ k, (q k).natAbs ≤ B)
    (P : MvPolynomial (π ⊕ τ) ℤ) (hP : P.totalDegree ≤ d) :
    (aeval (Sum.elim (fun k => C (q k)) X) P).totalDegree ≤ d ∧
      w526300 (aeval (Sum.elim (fun k => C (q k)) X) P) ≤ w526300 P * B ^ d := by
  classical
  set f : π ⊕ τ → MvPolynomial τ ℤ := Sum.elim (fun k => C (q k)) X with hf
  have w547617 : ∀ v, (f v).totalDegree ≤ 1 := by
    rintro (k | t)
    · show (C (q k)).totalDegree ≤ 1
      rw [totalDegree_C]
      exact Nat.zero_le 1
    · show (X t : MvPolynomial τ ℤ).totalDegree ≤ 1
      rw [totalDegree_X]
  have w877000 : ∀ v, w526300 (f v) ≤ B := by
    rintro (k | t)
    · show w526300 (C (q k)) ≤ B
      rw [← monomial_zero', w289370]
      exact hq k
    · show w526300 (X t : MvPolynomial τ ℤ) ≤ B
      rw [X, w289370]
      exact hB
  have w220495 : ∀ m ∈ P.support, (aeval f (monomial m (P.coeff m))).totalDegree ≤ d ∧
      w526300 (aeval f (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs * B ^ d := by
    intro m hm
    have w795580 : ∑ v ∈ m.support, m v ≤ d := (le_totalDegree hm).trans hP
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans w795580)
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m v) (w547617 v)
    · refine (w748342 _ _).trans ?_
      rw [← monomial_zero', w289370]
      refine Nat.mul_le_mul_left _ ?_
      refine (w192587 _ _).trans ?_
      calc ∏ v ∈ m.support, w526300 (f v ^ m v) ≤ ∏ v ∈ m.support, B ^ m v :=
            Finset.prod_le_prod fun v _ => (w473754 _ _).trans (Nat.pow_le_pow_left (w877000 v) _)
        _ = B ^ ∑ v ∈ m.support, m v := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B ^ d := Nat.pow_le_pow_right hB w795580
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (w220495 m hm).1)
  · refine (w856059 _ _).trans ?_
    rw [w526300, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (w220495 m hm).2

end Norm

section w597018
variable {κ ι : Type} (φ : κ → MvPolynomial ι ℤ)

abbrev v919210 := Σ o : κ, (φ o).support

def w630204 (o : κ) : MvPolynomial (v919210 φ ⊕ ι) ℤ :=
  ∑ m ∈ (φ o).support.attach, X (Sum.inl ⟨o, m⟩) * rename Sum.inr (monomial (m : ι →₀ ℕ) 1)

def v716576 (k : v919210 φ) : ℤ := (φ k.1).coeff k.2

theorem w857879 (o : κ) :
    subst (fun k => (v716576 φ k : ℚ)) (w630204 φ o) = map (Int.castRingHom ℚ) (φ o) := by
  conv_rhs => rw [as_sum (φ o), map_sum, ← Finset.sum_attach (φ o).support]
  rw [w630204, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : ι →₀ ℕ))]
  simp [v716576, Finsupp.prod]

theorem w510315 (k : v919210 φ) (m : ι →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (v919210 φ ⊕ ι) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

theorem w836557 {α σ : Type} (t : Finset α) (e : α → σ →₀ ℕ) :
    w526300 (∑ j ∈ t, monomial (e j) (1 : ℤ)) ≤ t.card := by
  refine (w856059 _ _).trans ?_
  simp [w289370]

theorem w797177 [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases w573381 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) w573381
      · simp [Finsupp.notMem_support_iff.mp w573381]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

theorem w609706 (o : κ) {D : ℕ} (hD : (φ o).totalDegree ≤ D) :
    (w630204 φ o).totalDegree ≤ D + 1 ∧ w526300 (w630204 φ o) ≤ (φ o).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : w630204 φ o = ∑ m ∈ (φ o).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨o, m⟩) 1 + (m : ι →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => w510315 φ _ _
    rw [h]
    exact (w836557 _ _).trans (Finset.card_attach).le

theorem w341570 [Fintype ι] (a D : ℕ) (hι : Fintype.card ι ≤ 2 ^ (a + 2)) (o : κ)
    (hD : (φ o).totalDegree ≤ D) : v992012 ((D + 1) * 2 ^ (a + 2)) (w630204 φ o) := by
  obtain ⟨h1, h2⟩ := w609706 φ o hD
  have hpos : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow
  refine ⟨h1.trans (Nat.le_mul_of_pos_right _ hpos), ?_⟩
  change w526300 (w630204 φ o) ≤ _
  calc w526300 (w630204 φ o) ≤ (D + 1) ^ Fintype.card ι := h2.trans (w797177 _ hD)
    _ ≤ (D + 1) ^ 2 ^ (a + 2) := Nat.pow_le_pow_right (Nat.succ_pos D) hι
    _ ≤ (2 ^ (D + 1)) ^ 2 ^ (a + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((D + 1) * 2 ^ (a + 2)) := (pow_mul _ _ _).symm

theorem w104209 {π τ : Type} (q : π → ℤ) (P : MvPolynomial (π ⊕ τ) ℤ) :
    map (Int.castRingHom ℚ) (aeval (Sum.elim (fun k => C (q k)) X) P) = subst (fun k => (q k : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, subst, subst, subst, map_add]
  | mul_X P n hP =>
    rw [map_mul, map_mul, hP]
    simp only [subst, map_mul, aeval_X]
    cases n <;> simp

end w597018

section Growth

theorem w742445 (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

theorem w834081 {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem w584259 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

theorem w890159 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [w584259]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

theorem w003590 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [w584259]
  exact Nat.mul_le_mul hx hy

theorem w044034 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

theorem w127987 (w350180 : v817492.w575420) (a L : ℕ) :
    (size L + 1) * (v817492.w522146 (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) ≤ size (L + 900 * (a + 1)) := by
  have hD : size L + 1 ≤ 2 ^ 2 ^ (L + 1) := w890159 le_rfl Nat.one_le_two_pow
  have hD' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 2) := hD.trans (w834081 (by omega))
  have hA : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 2) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (w834081 (by omega))
  have hg : (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 3) := w003590 hD' hA
  have ha : 2 ^ (a + 1) ≤ 2 ^ 2 ^ (L + a + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (w834081 (by omega))
  have hsum : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 4) := w890159 ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + a + 4) := (w742445 2).trans (w834081 (by omega))
  have hbase : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) + 2 ≤ 2 ^ 2 ^ (L + a + 5) := w890159 hsum htwo
  have w354342 : (2 ^ (a + 1) + 11) ^ (2 * 81) ≤ 2 ^ ((a + 5) * 162) := by
    rw [pow_mul (2 : ℕ) (a + 5) 162]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have h : 2 ^ (a + 5) = 16 * 2 ^ (a + 1) := by rw [show a + 5 = (a + 1) + 4 by omega, pow_add]; ring
    omega
  have w571671 := ((w350180 _).2.1 81 ((size L + 1) * 2 ^ (a + 2))).trans (w044034 hbase w354342)
  have w431364 : size L + 1 ≤ 2 ^ 2 ^ (L + a + 5 + (a + 5) * 162) := hD.trans (w834081 (by omega))
  exact (w003590 w431364 w571671).trans (w834081 (by omega))

end Growth

end w712465

open w712465 in
theorem w634033 : w712465 := by
  classical
  intro w350180 w203611 a X L K ι _ _ _ T ρ h x hι w073567 hX hρ hh w553300
  have hcast : ∀ {σ : Type} (P : MvPolynomial σ ℤ) (y : σ → K), aeval y (map (Int.castRingHom ℚ) P) = aeval y P := by
    intro σ P y
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  let φ : Option ι → MvPolynomial ι ℤ := fun o => o.elim h ρ
  have w795580 : ∀ o, (φ o).totalDegree ≤ size L := by
    rintro (_ | i)
    · exact hh.1
    · exact (hρ i).1
  have hnorm : ∀ o, w526300 (φ o) ≤ X ^ size L := by
    rintro (_ | i)
    · exact hh.2
    · exact (hρ i).2
  have hb := fun o => w341570 φ a (size L) hι o (w795580 o)
  have w789220 : w991101 T (fun i => subst (fun k => (v716576 φ k : ℚ)) (w630204 φ (some i))) x := by
    simp only [w857879]
    refine ⟨fun i hi => ?_, fun v w573381 hrel => w553300.2 v w573381 fun i hi => ?_⟩
    · rw [hcast]
      exact w553300.1 i hi
    · have := hrel i hi
      simpa [φ, pderiv_map, hcast] using this
  have hcard : Fintype.card ι ≤ 2 * 2 ^ (a + 1) := by
    rw [← pow_succ']
    exact hι
  obtain ⟨P, hPb, hP0, hPz⟩ := w203611 (2 ^ (a + 1)) ((size L + 1) * 2 ^ (a + 2)) ℚ K (v919210 φ) ι
    (fun k => (v716576 φ k : ℚ)) T (fun i => w630204 φ (some i)) (w630204 φ none) x hcard (fun i => hb (some i))
    (hb none) w789220
  set N := (v817492.w522146 (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) with hN
  have w428092 := w104209 (v716576 φ) P
  have hB : ∀ k, (v716576 φ k).natAbs ≤ X ^ size L := fun k =>
    (Finset.single_le_sum (f := fun m => ((φ k.1).coeff m).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
      (hnorm k.1)
  have hX1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  obtain ⟨w308868, w398051⟩ := w115417 (v716576 φ) hX1 hB P hPb.1
  have w738607 := w127987 w350180 a L
  rw [← hN] at w738607
  refine ⟨aeval (Sum.elim (fun k => C (v716576 φ k)) MvPolynomial.X) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro w307765
    apply hP0
    rw [← w428092, w307765, map_zero]
  · exact w308868.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans w738607)
  · calc _ ≤ w526300 P * (X ^ size L) ^ N := w398051
      _ ≤ 2 ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ hPb.2
      _ ≤ X ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
      _ = X ^ ((size L + 1) * N) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ X ^ size (L + 900 * (a + 1)) := Nat.pow_le_pow_right (by omega) w738607
  · have hh' : aeval x (subst (fun k => (v716576 φ k : ℚ)) (w630204 φ none)) = aeval x h := by
      rw [w857879]
      exact hcast _ _
    rw [hh', ← w428092, hcast] at hPz
    exact hPz

end w439130.V.w121505
