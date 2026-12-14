module
public import P.M41613

@[expose] public section

noncomputable section
namespace w439130.w534333
open MvPolynomial w439130.V.w618655 w439130.v875870

namespace w726879

variable {σ : Type}

def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w027250 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem w174770 (d : σ →₀ ℕ) (i : σ) :
    ((d + Finsupp.single i 1).sum fun _ e => e) = (d.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem w464108 {P : MvPolynomial σ ℤ} {i : σ} {d : σ →₀ ℕ}
    (hd : d ∈ (pderiv i P).support) : d + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

theorem w861601 {P : MvPolynomial σ ℤ} {i : σ} (w713276 : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hs : (pderiv i P).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp w713276)
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ hs fun s : σ →₀ ℕ => s.sum fun _ e => e
  have h := le_totalDegree (w464108 hd)
  rw [w174770] at h
  have h2 : (pderiv i P).totalDegree = d.sum fun _ e => e := he
  omega

theorem w399204 (P : MvPolynomial σ ℤ) (i : σ) :
    w661807 (pderiv i P) ≤ w661807 P * P.totalDegree := by
  classical
  calc w661807 (pderiv i P)
      ≤ ∑ d ∈ (pderiv i P).support, (P.coeff (d + Finsupp.single i 1)).natAbs * P.totalDegree := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [coeff_pderiv, Int.natAbs_mul]
        refine Nat.mul_le_mul le_rfl ?_
        have h1 := w027250 (d + Finsupp.single i 1) i
        have h2 := le_totalDegree (w464108 hd)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
        rw [← Nat.cast_add_one, Int.natAbs_natCast]
        omega
    _ = (∑ m ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff m).natAbs) *
          P.totalDegree := by
        rw [Finset.sum_mul, Finset.sum_image fun a _ b _ h => add_right_cancel h]
    _ ≤ w661807 P * P.totalDegree := by
        refine Nat.mul_le_mul (Finset.sum_le_sum_of_subset fun m hm => ?_) le_rfl
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        exact w464108 hd

theorem w668066 {P : MvPolynomial σ ℤ} {i : σ} {m : σ →₀ ℕ} (hm : m ∈ P.support) (hi : m i ≠ 0) :
    pderiv i P ≠ 0 := by
  intro h
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have hc : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h]; rfl
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  rcases mul_eq_zero.mp hc with h' | h'
  · exact (mem_support_iff.mp hm) h'
  · omega

theorem w071110 [DecidableEq σ] (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).vars ⊆ P.vars := by
  intro j hj
  obtain ⟨d, hd, w080892⟩ := (mem_vars_iff_mem_support j).mp hj
  refine (mem_vars_iff_mem_support j).mpr ⟨_, w464108 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at w080892 ⊢
  simp only [Finsupp.add_apply]
  omega

theorem w046467 {P : MvPolynomial σ ℤ} (h : P.totalDegree ≠ 0) :
    ∃ m ∈ P.support, ∃ i, m i ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  apply h
  show P.support.sup (fun s : σ →₀ ℕ => s.sum fun _ e => e) = 0
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have hm0 : m = 0 := Finsupp.ext fun j => by simpa using hc m hm j
  simp [hm0]

theorem w611016 (h : ℕ) : h.factorial ≤ 2 ^ (h * h) := by
  refine (Nat.factorial_le_pow h).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le h

variable {K : Type} [Field K]

theorem w713358 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : w032380 O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem w583184 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem w058847 [CharZero K] {O : ValuationSubring K} (hO : ∀ q : ℚ, (q : K) ∈ O) {a : ℤ} (ha : a ≠ 0) :
    ¬ O.valuation (a : K) < 1 := by
  intro hlt
  have hinv : ((a : K))⁻¹ ∈ O := by simpa using hO (a⁻¹ : ℚ)
  have h := w583184 hlt hinv
  rw [mul_inv_cancel₀ (Int.cast_ne_zero.mpr ha), map_one] at h
  exact lt_irrefl _ h

theorem w760095 [CharZero K] {O : ValuationSubring K} {n : ℕ} {z : Fin n → K} (hz : w032380 O z) (N : ℕ)
    (S : Finset (Fin n)) (d : ℕ) :
    ∀ q : MvPolynomial (Fin n) ℤ, q.totalDegree = d → q ≠ 0 → w661807 q * q.totalDegree.factorial ≤ N →
      q.vars ⊆ S → O.valuation (aeval z q) < 1 → ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n),
        w661807 p * p.totalDegree.factorial ≤ N ∧ p.totalDegree ≤ q.totalDegree ∧ i ∈ S ∧
          O.valuation (aeval z p) < 1 ∧ O.valuation (aeval z (pderiv i p)) = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
  intro q hd hq hN hS w573381
  by_cases h0 : q.totalDegree = 0
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have ha : q.coeff 0 ≠ 0 := fun h => hq (by rw [h0, h, C_0])
    rw [h0, aeval_C, eq_intCast] at w573381
    exact w058847 hz.1 ha w573381
  obtain ⟨m, hm, i, hi⟩ := w046467 h0
  have hiS : i ∈ S := hS ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩)
  have w713276 := w668066 hm hi
  by_cases hu : O.valuation (aeval z (pderiv i q)) = 1
  · exact ⟨q, i, hN, le_rfl, hiS, w573381, hu⟩
  have hlt : O.valuation (aeval z (pderiv i q)) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (w713358 hz _)) hu
  have w795580 := w861601 w713276
  obtain ⟨k, hk⟩ : ∃ k, q.totalDegree = k + 1 := ⟨q.totalDegree - 1, by omega⟩
  have hN' : w661807 (pderiv i q) * (pderiv i q).totalDegree.factorial ≤ N := by
    refine le_trans ?_ hN
    calc w661807 (pderiv i q) * (pderiv i q).totalDegree.factorial
        ≤ (w661807 q * q.totalDegree) * k.factorial :=
          Nat.mul_le_mul (w399204 q i) (Nat.factorial_le (by omega))
      _ = w661807 q * q.totalDegree.factorial := by rw [hk, Nat.factorial_succ, Nat.mul_assoc]
  obtain ⟨p, j, hp1, hp2, hp3, w431311, w729210⟩ :=
    ih _ (by omega) (pderiv i q) rfl w713276 hN' ((w071110 q i).trans hS) hlt
  exact ⟨p, j, hp1, hp2.trans w795580.le, hp3, w431311, w729210⟩

end w726879

open w726879 in
theorem w601677 : w726879 := by
  intro K _ _ O n h z c hz hc hb w573381
  obtain ⟨p, i, hp1, hp2, hp3, w431311, w729210⟩ :=
    w760095 hz (2 ^ h * h.factorial) c.vars c.totalDegree c rfl hc
      (Nat.mul_le_mul hb.2 (Nat.factorial_le hb.1)) subset_rfl w573381
  refine ⟨p, i, ⟨(hp2.trans hb.1).trans (Nat.le_add_left h (h * h)), ?_⟩, hp3, w431311, w729210⟩
  calc ∑ a ∈ p.support, (p.coeff a).natAbs = w661807 p := rfl
    _ ≤ w661807 p * p.totalDegree.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ ≤ 2 ^ h * h.factorial := hp1
    _ ≤ 2 ^ h * 2 ^ (h * h) := Nat.mul_le_mul le_rfl (w611016 h)
    _ = 2 ^ (h * h + h) := by rw [← pow_add, add_comm]

end w439130.w534333
