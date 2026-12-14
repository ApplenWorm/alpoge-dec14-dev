import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M53115

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w650755

variable {K : Type} [Field K]

theorem w402103 {n : ℕ} (O : ValuationSubring K) (τ : Fin n → K) (B : O.ValueGroup)
    (hB : 1 ≤ B) (hτ : ∀ l, O.valuation (τ l) ≤ B) (q : MvPolynomial (Fin n) ℤ) {D : ℕ}
    (hD : q.totalDegree ≤ D) : O.valuation (aeval τ q) ≤ B ^ D := by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (q.coeff d)) ≤ 1 := by
    rw [O.valuation_le_one_iff, eq_intCast]
    exact intCast_mem O _
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤ B ^ (d.sum fun _ e => e) := by
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hτ i) _
  calc O.valuation (algebraMap ℤ K (q.coeff d)) * ∏ i ∈ d.support, O.valuation (τ i ^ d i)
      ≤ 1 * B ^ (d.sum fun _ e => e) := mul_le_mul' h1 h2
    _ = B ^ (d.sum fun _ e => e) := one_mul _
    _ ≤ B ^ D := pow_le_pow_right' hB ((le_totalDegree hd).trans hD)

theorem w265797 (O : ValuationSubring K) (A : O.ValueGroup) (a : ℕ → K) (d : ℕ) (x : K)
    (ha : ∀ k ≤ d, O.valuation (a k) ≤ A)
    (h : ∑ k ∈ Finset.range (d + 1), a k * x ^ k = 0) : O.valuation (a d * x) ≤ A := by
  rcases d with _ | e
  · simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one] at h
    simp [h]
  by_contra hlt
  push Not at hlt
  have hx1 : 1 < O.valuation x := by
    by_contra hle
    push Not at hle
    refine hlt.not_ge ?_
    rw [map_mul]
    calc O.valuation (a (e + 1)) * O.valuation x ≤ A * 1 := mul_le_mul' (ha _ le_rfl) hle
      _ = A := mul_one A
  have hw : O.valuation x ^ e ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hx1).ne'
  have w424931 : A * O.valuation x ^ e < O.valuation (a (e + 1) * x) * O.valuation x ^ e := by
    refine lt_of_not_ge fun h' => hlt.not_ge ?_
    simpa [mul_inv_cancel_right₀ hw] using mul_le_mul' h' (le_refl (O.valuation x ^ e)⁻¹)
  have w083353 : O.valuation (a (e + 1) * x) * O.valuation x ^ e =
      O.valuation (a (e + 1) * x ^ (e + 1)) := by
    rw [map_mul, map_mul, map_pow, pow_succ, mul_assoc, mul_comm (O.valuation x)]
  rw [Finset.sum_range_succ] at h
  have htop : a (e + 1) * x ^ (e + 1) = -∑ k ∈ Finset.range (e + 1), a k * x ^ k :=
    eq_neg_of_add_eq_zero_right h
  have w713276 : O.valuation (a (e + 1) * x ^ (e + 1)) ≠ 0 := by
    rw [← w083353]; exact (lt_of_le_of_lt zero_le w424931).ne'
  have hlt' : O.valuation (∑ k ∈ Finset.range (e + 1), a k * x ^ k) <
      O.valuation (a (e + 1) * x ^ (e + 1)) := by
    refine Valuation.map_sum_lt _ w713276 fun k hk => ?_
    have hk' : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_pow, ← w083353]
    calc O.valuation (a k) * O.valuation x ^ k ≤ A * O.valuation x ^ e :=
          mul_le_mul' (ha k (by omega)) (pow_le_pow_right' hx1.le hk')
      _ < _ := w424931
  rw [htop, Valuation.map_neg] at hlt'
  exact lt_irrefl _ hlt'

theorem w892142 {n : ℕ} (τ : Fin n → K) (x : K) (P : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim x τ) P =
      (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval τ).toRingHom x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

end w650755

namespace w650755

def w111896 (n s : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.image fun f : Fin n → Fin (s + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem w439672 {n s : ℕ} {m : Fin n →₀ ℕ} (h : ∀ i, m i ≤ s) : m ∈ w111896 n s := by
  refine Finset.mem_image.mpr ⟨fun i => ⟨m i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

theorem w586405 (n s : ℕ) : (w111896 n s).card ≤ (s + 1) ^ n :=
  Finset.card_image_le.trans (by simp)

def w318435 (n s : ℕ) : Finset (MvPolynomial (Fin n) ℤ) :=
  Finset.univ.image fun f : (↥(w111896 n s) → ↥(Finset.Icc (-(2 : ℤ) ^ s) (2 ^ s))) =>
    ∑ m : ↥(w111896 n s), monomial (m : Fin n →₀ ℕ) (f m : ℤ)

theorem w591311 {n s : ℕ} {c : MvPolynomial (Fin n) ℤ} (hc : v992012 s c) : c ∈ w318435 n s := by
  have hsupp : c.support ⊆ w111896 n s := fun m hm => w439672 fun i => by
    refine le_trans ?_ ((le_totalDegree hm).trans hc.1)
    by_cases hi : i ∈ m.support
    · exact Finset.single_le_sum (f := fun j => m j) (fun j _ => Nat.zero_le _) hi
    · simp only [Finsupp.mem_support_iff, not_not] at hi
      simp [hi]
  have w734129 : ∀ m, c.coeff m ∈ Finset.Icc (-(2 : ℤ) ^ s) (2 ^ s) := fun m => by
    have h : (c.coeff m).natAbs ≤ 2 ^ s := by
      by_cases hm : m ∈ c.support
      · exact (Finset.single_le_sum (f := fun a => (c.coeff a).natAbs)
          (fun j _ => Nat.zero_le _) hm).trans hc.2
      · simp only [MvPolynomial.mem_support_iff, not_not] at hm
        simp [hm]
    have h' : |c.coeff m| ≤ 2 ^ s := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h
    exact Finset.mem_Icc.mpr (abs_le.mp h')
  refine Finset.mem_image.mpr ⟨fun m => ⟨c.coeff m, w734129 m⟩, Finset.mem_univ _, ?_⟩
  simp only
  rw [Finset.sum_coe_sort (w111896 n s) (fun m => monomial m (c.coeff m))]
  conv_rhs => rw [c.as_sum]
  refine (Finset.sum_subset hsupp fun m _ hm => ?_).symm
  simp only [MvPolynomial.mem_support_iff, not_not] at hm
  simp [hm]

theorem w649952 {n s : ℕ} (hn : n ≤ s) : (w318435 n s).card ≤ (2 ^ (s + 2)) ^ ((s + 1) ^ s) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Int.card_Icc]
  have h1 : ((2 : ℤ) ^ s + 1 - -(2 : ℤ) ^ s).toNat ≤ 2 ^ (s + 2) := by
    rw [Int.toNat_le]
    have : (1 : ℤ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_add]
    nlinarith
  calc _ ≤ (2 ^ (s + 2)) ^ (w111896 n s).card := Nat.pow_le_pow_left h1 _
    _ ≤ (2 ^ (s + 2)) ^ ((s + 1) ^ s) := Nat.pow_le_pow_right (by positivity)
        ((w586405 n s).trans (Nat.pow_le_pow_right (by omega) hn))

theorem w449464 {G : ℕ → ℕ} (hG : w767388 G) {n s : ℕ} (hn : n ≤ s) :
    ∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ v992012 (G^[4] s) H ∧
      ∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → v992012 s c →
        ∃ c', v992012 (G^[4] s) c' ∧ H = c * c' := by
  classical
  set T := (w318435 n s).filter fun c => c ≠ 0 ∧ v992012 s c
  have hT : T.card * s ≤ G^[4] s := by
    have h1 : s + 2 ≤ G^[1] s := by rw [Function.iterate_one]; exact hG.w188650 s
    have h2 : 2 ^ (s + 2) ≤ G^[2] s := hG.w089393 h1
    have h3 : (s + 1) ^ s ≤ G^[2] s := hG.v049081 (by omega) (by omega)
    have h4 : (2 ^ (s + 2)) ^ ((s + 1) ^ s) ≤ G^[3] s := hG.v049081 h2 h3
    have h5 : T.card ≤ G^[3] s :=
      ((Finset.card_filter_le _ _).trans (w649952 hn)).trans h4
    exact hG.v904578 h5 (hG.w016201 3 s)
  have w728137 : ∀ S ⊆ T, v992012 (S.card * s) (∏ c ∈ S, c) := fun S hS =>
    (w951798 (Fin n) (MvPolynomial (Fin n) ℤ) s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S (fun c => c)
      (fun c hc => ((Finset.mem_filter.mp (hS hc)).2.2)) |>.2
  have hmono : ∀ {g g' : ℕ} {P : MvPolynomial (Fin n) ℤ}, g ≤ g' → v992012 g P → v992012 g' P :=
    fun {g g' P} => (w951798 (Fin n) (Fin n) g g' P P).1
  refine ⟨∏ c ∈ T, c, Finset.prod_ne_zero_iff.mpr fun c hc => (Finset.mem_filter.mp hc).2.1,
    hmono hT (w728137 T le_rfl), fun c hc hb => ?_⟩
  have w251034 : c ∈ T := Finset.mem_filter.mpr ⟨w591311 hb, hc, hb⟩
  refine ⟨∏ c' ∈ T.erase c, c', hmono ?_ (w728137 _ (Finset.erase_subset _ _)),
    (Finset.mul_prod_erase T (fun c => c) w251034).symm⟩
  exact (Nat.mul_le_mul_right _ (Finset.card_erase_le)).trans hT

end w650755

theorem w650755 : w317058 := by
  intro G G' hL s n hn
  obtain ⟨H, w152520, w954584, w157548⟩ := w650755.w449464 hL.1 hn
  have h4 : G^[4] s ≤ G' s := hL.le le_rfl (by norm_num)
  have h5 : G^[4] s + s ≤ G' s := hL.le (hL.1.v707039 (i := 4) le_rfl (hL.1.w016201 4 s))
    (by norm_num)
  have hmono : ∀ {g g' : ℕ} {P : MvPolynomial (Fin n) ℤ}, g ≤ g' → v992012 g P → v992012 g' P :=
    fun {g g' P} => (w951798 (Fin n) (Fin n) g g' P P).1
  refine ⟨H, w152520, hmono h4 w954584, fun c hc hb => (w157548 c hc hb).imp fun c' h => ⟨hmono h4 h.1, h.2⟩,
    ?_⟩
  intro X O x hx B hB hτ
  obtain ⟨P, hP0, hPb, hPx⟩ := hx
  set Q := optionEquivLeft ℤ (Fin n) P with w880091
  have hQ : w596923 s Q :=
    (w951798 (Fin n) (Fin n) s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hPb
  have w307765 : Q ≠ 0 := by
    intro h
    exact hP0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨c', w266330, w069535⟩ := w157548 Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr w307765) (hQ.2 _)
  have heq : ∑ k ∈ Finset.range (Q.natDegree + 1), aeval X.τ (Q.coeff k) * x ^ k = 0 := by
    have := hPx
    rw [w650755.w892142, Polynomial.eval₂_eq_sum_range] at this
    exact this
  have htop := w650755.w265797 O (B ^ s) (fun k => aeval X.τ (Q.coeff k)) Q.natDegree x
    (fun k _ => w650755.w402103 O X.τ B hB hτ _ (hQ.2 k).1) heq
  have hsplit : aeval X.τ (Q.leadingCoeff * c') * x =
      aeval X.τ c' * (aeval X.τ Q.leadingCoeff * x) := by rw [map_mul]; ring
  rw [w069535, hsplit, map_mul]
  calc O.valuation (aeval X.τ c') * O.valuation (aeval X.τ Q.leadingCoeff * x)
      ≤ B ^ (G^[4] s) * B ^ s :=
        mul_le_mul' (w650755.w402103 O X.τ B hB hτ c' w266330.1) htop
    _ = B ^ (G^[4] s + s) := (pow_add _ _ _).symm
    _ ≤ B ^ (G' s) := pow_le_pow_right' hB h5

end w439130.w705092.Cone
