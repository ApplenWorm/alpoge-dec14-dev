import P.M31745

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open Finset Matrix

open MvPolynomial in
theorem w029378 {σ : Type} {p : ℕ} [Fact p.Prime] (I : Ideal (MvPolynomial σ (ZMod p))) (hI : I.IsPrime)
    (h : ∀ i, ∀ P ∈ I, pderiv i P ∈ I) (P : MvPolynomial σ (ZMod p)) (hP : P ∈ I) : P = 0 := by
  classical
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ : ∃ n, ∀ m ∈ P.support, m.degree ≤ n := ⟨_, fun m a => le_sup (f := Finsupp.degree) a⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    obtain rfl | n0 := n.eq_zero_or_pos
    · have e : P = C (P.coeff 0) := MvPolynomial.ext _ _ fun m => by
        rw [coeff_C]
        split_ifs with a
        · rw [a]
        · exact notMem_support_iff.1 fun b => a ((Finsupp.degree_eq_zero_iff m).1 (Nat.le_zero.1 (hn m b))).symm
      by_contra z
      exact hI.ne_top (I.eq_top_of_isUnit_mem hP (e ▸ (Ne.isUnit fun a => z (by rw [e, a, map_zero])).map C))
    have d : ∀ m ∈ P.support, p • m.mapRange (· / p) (by simp) = m := fun m a => Finsupp.ext fun i =>
      Nat.mul_div_cancel' (by_contra fun b => by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single i 1 := ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
          (Nat.pos_of_ne_zero fun z : m i = 0 => b (z ▸ dvd_zero p)))).symm⟩
        have := MvPolynomial.ext_iff.1 (ih (n - 1) (by omega) _ (h i P hP) fun m a => by
          rw [mem_support_iff, coeff_pderiv] at a
          have := hn _ (mem_support_iff.2 (left_ne_zero_of_mul a))
          rw [map_add, Finsupp.degree_single] at this
          omega) m'
        replace this := this.trans (show _ = 0 by simp)
        rw [coeff_pderiv, mul_eq_zero_iff_left (mem_support_iff.1 a), ← Nat.cast_succ, ZMod.natCast_eq_zero_iff] at this
        exact b (by simpa using this))
    have e : (∑ m ∈ P.support, monomial (m.mapRange (· / p) (by simp)) (P.coeff m)) ^ p = P := by
      rw [sum_pow_char]
      exact (sum_congr rfl fun m a => by rw [monomial_pow, d m a, ZMod.pow_card]).trans P.as_sum.symm
    refine e.symm.trans ((pow_eq_zero_iff (by omega)).2 (ih (n - 1) (by omega) _ (hI.mem_of_pow_mem p (by rwa [e])) fun m a => ?_))
    obtain ⟨m', b, c⟩ := mem_biUnion.1 (support_sum a)
    have := hn m' b
    rw [← d m' b, ← mem_singleton.1 (support_monomial_subset c), map_nsmul, smul_eq_mul] at this
    have : 2 * m.degree ≤ n := (Nat.mul_le_mul_right _ p1).trans this
    omega

variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ} {π x y : Ω}
theorem w424625 (h : w.valuation x < 1) : x ∈ w := (w.valuation_le_one_iff x).1 h.le
theorem w891295 (h : x ∈ w) (n : w.valuation x ≠ 1) : w.valuation x < 1 := (w389279 h).lt_of_ne n
theorem small (h : w.valuation x < 1) (h' : y ∈ w) : w.valuation (x * y) < 1 :=
  (map_mul _ x y).trans_lt (mul_lt_one_of_lt_of_le h (w389279 h'))
theorem w269440 (h : w.valuation x ≤ w.valuation y) : x / y ∈ w :=
  (w.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
theorem w835024 {r : ℕ} {A : Matrix (Fin r) (Fin r) Ω} (h : ∀ i j, A i j ∈ w) : A.det ∈ w := by
  rw [det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)

theorem w620971 {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) : CharP (IsLocalRing.ResidueField w) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (IsLocalRing.residue w) p).symm.trans
    ((IsLocalRing.residue_eq_zero_iff _).2 ((w.valuation_lt_one_iff _).2 h)))
theorem w768150 (a : w) : IsLocalRing.residue w a = 0 ↔ w.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans (w.valuation_lt_one_iff a)

theorem v255836 {p r : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (D : Fin r → Derivation ℤ Ω Ω) (t : Fin r → Ω)
    (ht : ∀ i, t i ∈ L ∧ t i ∈ w) (h1 : ∀ i b, D i (t b) ∈ w) (h2 : ∀ i, ∀ y ∈ L, w.valuation y < 1 → w.valuation (D i y) < 1)
    (h3 : w.valuation (of fun i b => D i (t b)).det = 1) (P : MvPolynomial (Fin r) ℤ)
    (hP : w.valuation (MvPolynomial.aeval t P) < 1) (μ : Fin r →₀ ℕ) : (p : ℤ) ∣ P.coeff μ := by
  have := Fact.mk hp
  have := w620971 hp h
  let χ := MvPolynomial.eval₂Hom (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField w)) fun i => IsLocalRing.residue w ⟨t i, (ht i).2⟩
  have e : ∀ P : MvPolynomial (Fin r) ℤ, ∃ a : w, a.1 = MvPolynomial.aeval t P ∧ a.1 ∈ L ∧
      χ (P.map (Int.castRingHom _)) = IsLocalRing.residue w a := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨a, by simp, intCast_mem L a, by simp⟩
    | add P Q a b => exact a.elim fun a a' => b.elim fun b b' => ⟨a + b, by simp [a'.1, b'.1], add_mem a'.2.1 b'.2.1, by
        rw [map_add, map_add, map_add, a'.2.2, b'.2.2]⟩
    | mul_X P i a => exact a.elim fun a a' => ⟨a * ⟨t i, (ht i).2⟩, by simp [a'.1], mul_mem a'.2.1 (ht i).1, by
        rw [map_mul, map_mul, map_mul, a'.2.2, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']⟩
  choose a a1 a2 a3 using e
  have := MvPolynomial.ext_iff.1 (w029378 (RingHom.ker χ) (RingHom.ker_isPrime χ) (fun i Q hQ => by
    obtain ⟨Q, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q
    rw [RingHom.mem_ker, a3, w768150] at hQ
    rw [RingHom.mem_ker, MvPolynomial.pderiv_map, a3, w768150, a1, ← one_mul (w.valuation _), ← h3, ← map_mul, h3]
    have c : (of fun i b => D i (t b)) *ᵥ (fun b => MvPolynomial.aeval t (MvPolynomial.pderiv b Q)) = fun i => D i (a Q) :=
      funext fun i => by
        rw [a1]
        clear hQ
        induction Q using MvPolynomial.induction_on with
        | C a => simp [mulVec, dotProduct]
        | add P Q a b => simpa [mulVec, dotProduct, mul_add, sum_add_distrib] using congrArg₂ (· + ·) a b
        | mul_X P j a =>
          rw [map_mul, Derivation.leibniz, ← a]
          simp [mulVec, dotProduct, mul_add, sum_add_distrib, Pi.single_apply, apply_ite, mul_sum, mul_comm, mul_left_comm]
    have := congrFun (congrArg (adjugate (of fun i b => D i (t b)) *ᵥ ·) c) i
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mulVec, dotProduct]
    refine w.valuation.map_sum_lt one_ne_zero fun j _ => mul_comm (D j _) _ ▸ small (h2 j _ (a2 Q) hQ) ?_
    rw [adjugate_apply]
    refine w835024 fun k l => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, h1 k l]) (P.map (Int.castRingHom _)) (by rwa [RingHom.mem_ker, a3, w768150, a1])) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

theorem w581994 {r : ℕ} (D : Fin (r + 1) → Derivation ℤ Ω Ω) {q : Ω} (hq : q ∈ w) (hx : ∀ i, q * D i x ∈ w) :
    ∃ D' : Fin (r + 1) → Derivation ℤ Ω Ω, (∀ t : Fin (r + 1) → Ω, (of fun i b => D' i (t b)).det = q * (of fun i b => D i (t b)).det) ∧
      (∀ y, (∀ i, D i y = 0) → ∀ i, D' i y = 0) ∧ ∀ y, (∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w) → ∀ i, D' i y ∈ w := by
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun i => w.valuation (D i x)) ⟨0, mem_univ _⟩
  have z : ∀ i, D i x / D k x * D k x = D i x := fun i => div_mul_cancel_of_imp fun e => by simpa [e] using hk i (mem_univ _)
  refine ⟨fun i => if i = k then q • D k else D i - (D i x / D k x) • D k, fun t => ?_, fun y h i => ?_, fun y ⟨c, c1, c2⟩ i => ?_⟩
  · rw [det_eq_of_forall_row_eq_smul_add_const (A := of fun i b => D i (t b))
      (B := of fun i b => D i (t b) - (if i = k then 0 else D i x / D k x) * D k (t b)) (fun i => if i = k then 0 else D i x / D k x) k
      (if_pos rfl) fun i j => by simp, ← updateRow_eq_self (of fun i b => D i (t b) - _) k, ← det_updateRow_smul]
    refine congrArg det (Matrix.ext fun i j => ?_)
    by_cases e : i = k <;> simp [updateRow_apply, e]
  · simp only
    split_ifs <;> simp [h]
  · simp only
    split_ifs
    · convert add_mem (mul_mem hq (c2 k)) (mul_mem c1 (hx k)) using 1
      simp; ring
    · convert sub_mem (c2 i) (mul_mem (w269440 (hk i (mem_univ _))) (c2 k)) using 1
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      linear_combination (-c) * z i

theorem w187206 (D : Derivation ℤ Ω Ω) (c : ℕ → Ω) (n : ℕ) : D (∑ i ∈ range (n + 1), c i * x ^ i) =
    ∑ i ∈ range (n + 1), D (c i) * x ^ i + (∑ i ∈ range n, c (i + 1) * (i + 1 : ℕ) * x ^ i) * D x := by
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, sum_add_distrib, sum_mul]
  rw [add_comm, sum_range_succ' fun i => c i * _]
  simp [mul_comm, mul_assoc, mul_left_comm]

theorem w288535 (d : w943908 K L N) (w : ValuationSubring Ω) {n : ℕ} (x : ℕ → Ω) (hx : ∀ i, x i ∈ L) (h : N < n) :
    ∃ c : ℕ → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) ∧ (∃ i < n, w.valuation (c i) = 1) ∧ ∑ i ∈ range n, c i * x i = 0 := by
  obtain ⟨c, c1, ⟨i, c2⟩, w915672⟩ := rel d w (fun i : Fin n => x i) (fun i => hx i) (by simpa)
  refine ⟨fun i => if h : i < n then c ⟨i, h⟩ else 0, fun i => ?_, ⟨i, i.2, by simp [c2]⟩, by simpa [sum_range] using w915672⟩
  by_cases e : i < n <;> simp [e, c1]

theorem w405995 (d : w943908 K L N) (h : w322545 K w π) : ∃ ϖ ∈ L, w.valuation ϖ < 1 ∧
    (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation ϖ) ∧ ∃ e ≤ N, w.valuation π = w.valuation ϖ ^ e := by
  classical
  have p0 := w.valuation.pos_iff.2 h.2.1
  have key : ∀ y : ℕ → Ω, (∀ i, y i ∈ L) → (∀ i ≤ N, ∀ j ≤ N, w.valuation π * w.valuation (y i) < w.valuation (y j) ∧
      (w.valuation (y i) = w.valuation (y j) → i = j)) → False := fun y a b => by
    obtain ⟨c, c1, ⟨i, c2⟩, w915672⟩ := w288535 d w y a N.lt_succ_self
    obtain ⟨j, w630743, w367541⟩ := exists_max_image ((range (N + 1)).filter fun i => w.valuation (c i) = 1) (fun i => w.valuation (y i))
      ⟨i, mem_filter.2 ⟨mem_range.2 c2.1, c2.2⟩⟩
    obtain ⟨w271445, w630743⟩ := mem_filter.1 w630743
    have w030712 := mem_range_succ_iff.1 w271445
    have := w.valuation.map_sum_eq_of_lt (f := fun i => c i * y i) w271445 fun i hi => by
      obtain ⟨i0, w674330⟩ := mem_sdiff.1 hi
      rw [map_mul, map_mul, w630743, one_mul]
      by_cases e : w.valuation (c i) = 1
      · rw [e, one_mul]
        exact (w367541 i (mem_filter.2 ⟨i0, e⟩)).lt_of_ne fun e => w674330 (mem_singleton.2 ((b i (mem_range_succ_iff.1 i0) j w030712).2 e))
      · exact (mul_le_mul_left (h.2.2.2.1 _ (c1 i).1 (w891295 (c1 i).2 e)) _).trans_lt (b i (mem_range_succ_iff.1 i0) j w030712).1
    rw [w915672, map_zero, map_mul, w630743, one_mul] at this
    exact not_lt_zero ((b j w030712 j w030712).1.trans_eq this.symm)
  obtain ⟨ϖ, ⟨a1, a2⟩, a3⟩ : ∃ ϖ, (ϖ ∈ L ∧ w.valuation ϖ < 1) ∧ ∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation ϖ := by
    by_contra! H
    choose! f f1 f2 w207706 using H
    have m : ∀ i, f^[i] π ∈ L ∧ w.valuation (f^[i] π) < 1 := fun i =>
      Function.Iterate.rec (fun y => y ∈ L ∧ w.valuation y < 1) ⟨d.1 h.1, h.2.2.1⟩ (fun y a => ⟨f1 y a, f2 y a⟩) i
    have s : StrictMono fun i => w.valuation (f^[i] π) := strictMono_nat_of_lt_succ fun i => by
      rw [Function.iterate_succ_apply']; exact w207706 _ (m i)
    exact key (fun i => f^[i] π) (fun i => (m i).1) fun i _ j _ => ⟨(mul_lt_of_lt_one_right p0 (m i).2).trans_le
      (s.monotone j.zero_le), fun e => s.injective e⟩
  have q0 := p0.trans_le (a3 π (d.1 h.1) h.2.2.1)
  have ex : w.valuation ϖ ^ N ≤ w.valuation π := not_lt.1 fun H => key (ϖ ^ ·) (pow_mem a1) fun i _ j b => by
    simp only [map_pow]
    exact ⟨(mul_le_of_le_one_right' (pow_le_one' a2.le i)).trans_lt (H.trans_le (pow_le_pow_of_le_one zero_le a2.le b)),
      fun e => pow_right_injective₀ q0 a2.ne e⟩
  have ex' : ∃ e, w.valuation ϖ ^ e ≤ w.valuation π := ⟨N, ex⟩
  refine ⟨ϖ, a1, a2, a3, Nat.find ex', Nat.find_min' _ ex, le_antisymm ?_ (Nat.find_spec ex')⟩
  obtain e | ⟨e, he⟩ := (eq_or_ne (Nat.find ex') 0).imp_right Nat.exists_eq_succ_of_ne_zero
  · rw [e, pow_zero]; exact h.2.2.1.le
  have := a3 (π / ϖ ^ e) (div_mem (d.1 h.1) (pow_mem a1 e)) (by
    rw [map_div₀, map_pow, div_lt_one₀ (pow_pos q0 e)]; exact not_le.1 (Nat.find_min ex' (by omega)))
  rwa [map_div₀, map_pow, div_le_iff₀ (pow_pos q0 e), ← pow_succ', ← Nat.succ_eq_add_one, ← he] at this

end w581521.v169275.P
