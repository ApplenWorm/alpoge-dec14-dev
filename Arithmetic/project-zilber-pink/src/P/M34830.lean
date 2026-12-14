module
public import P.M39175

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private lemma w942250 {σ : Type*} (w : σ → ℕ) (G : σ → ℂ) (p : MvPolynomial σ ℚ)
    (m : ℕ) :
    (aeval (fun i => Polynomial.C (G i) * Polynomial.X ^ w i) p).coeff m =
      aeval G (weightedHomogeneousComponent w m p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    have w728137 : (d.prod fun i k => (Polynomial.C (G i) * Polynomial.X ^ w i) ^ k) =
        Polynomial.C (d.prod fun i k => G i ^ k) * Polynomial.X ^ Finsupp.weight w d := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, map_prod,
        Polynomial.C_pow, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum,
        smul_eq_mul, mul_comm]
    rw [aeval_monomial, w728137, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [(isWeightedHomogeneous_monomial w d r h.symm).weightedHomogeneousComponent_same,
        aeval_monomial]
    · rw [(isWeightedHomogeneous_monomial w d r rfl).weightedHomogeneousComponent_ne m h, map_zero]
  | add p p' hp hp' => rw [map_add, Polynomial.coeff_add, hp, hp', map_add, map_add]

private lemma w682669 {σ : Type*} (w : σ → ℕ) (G : σ → ℂ) (e : ℕ) (V : ℂ)
    (q : Polynomial (MvPolynomial σ ℚ))
    (h : ∀ t : ℂ, t ≠ 0 →
      q.eval₂ (aeval (fun i => t ^ w i * G i)).toRingHom (t ^ e * V) = 0) :
    ∑ k ∈ Finset.range (q.natDegree + 1),
      aeval G (weightedHomogeneousComponent w (e * (q.natDegree - k)) (q.coeff k)) * V ^ k =
        0 := by
  have w432456 : ∀ t : ℂ, t ≠ 0 → (q.eval₂
      (aeval (fun i => Polynomial.C (G i) * Polynomial.X ^ w i)).toRingHom
      (Polynomial.C V * Polynomial.X ^ e)).IsRoot t := by
    intro t ht
    rw [Polynomial.IsRoot.def, ← h t ht, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂]
    congr 1
    · apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
          Polynomial.coe_evalRingHom, Polynomial.algebraMap_apply, Polynomial.eval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        rw [mul_comm]
    · rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
  have w579418 := Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => w432456 t ht)
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (e * q.natDegree)) w579418
  simp only [Polynomial.coeff_zero] at hcoeff
  rw [← hcoeff, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  have w999132 : k ≤ q.natDegree := Finset.mem_range_succ_iff.mp hk
  rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, Polynomial.coeff_mul_X_pow']
  split_ifs with hle
  · rw [Polynomial.coeff_mul_C, ← Nat.mul_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      w942250]
  · exact absurd (Nat.mul_le_mul_left e w999132) hle

private lemma w001194 {σ : Type*} (N : ℕ) (p : MvPolynomial σ ℚ)
    (hp : ∀ d, (p.coeff d).den ∣ N) (a : ℕ) :
    ∃ r : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) r = C ((N : ℚ) ^ (a + 1)) * p := by
  have hmem : C ((N : ℚ) ^ (a + 1)) * p ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.mp hx
    obtain ⟨k, hk⟩ := hp d
    have hN : (N : ℚ) = (p.coeff d).den * k := by exact_mod_cast hk
    refine ⟨(N : ℤ) ^ a * k * (p.coeff d).num, ?_⟩
    rw [coeff_C_mul, eq_intCast]
    push_cast
    rw [← Rat.den_mul_eq_num, pow_succ, hN]
    ring
  obtain ⟨r, hr⟩ := hmem
  exact ⟨r, hr⟩

private lemma w252035 {σ : Type*} {w : σ → ℕ} {m : ℕ}
    {r : MvPolynomial σ ℤ} (h : (map (algebraMap ℤ ℚ) r).IsWeightedHomogeneous w m) :
    r.IsWeightedHomogeneous w m := by
  intro d hd
  apply h
  rw [coeff_map, eq_intCast]
  exact_mod_cast hd

private lemma w604995 {g M : ℕ} (hF : w610492 g M) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ w220811 g M N₁ := by
  classical
  choose q hmonic hq using hF
  set N₁ : ℕ := ∏ I : Option (Fin g) → w935068 g M,
    ∏ k ∈ Finset.range ((q I).natDegree + 1), ∏ d ∈ ((q I).coeff k).support,
      (((q I).coeff k).coeff d).den with hN₁
  have hpos : 0 < N₁ := Finset.prod_pos fun I _ => Finset.prod_pos fun k _ =>
    Finset.prod_pos fun d _ => Rat.den_pos _
  have hden : ∀ I k d, (((q I).coeff k).coeff d).den ∣ N₁ := by
    intro I k d
    by_cases hk : k ≤ (q I).natDegree
    · by_cases hd : d ∈ ((q I).coeff k).support
      · exact (Finset.dvd_prod_of_mem (fun d => (((q I).coeff k).coeff d).den) hd).trans
          ((Finset.dvd_prod_of_mem (fun k => ∏ d ∈ ((q I).coeff k).support,
            (((q I).coeff k).coeff d).den) (Finset.mem_range_succ_iff.mpr hk)).trans
          (Finset.dvd_prod_of_mem (fun I => ∏ k ∈ Finset.range ((q I).natDegree + 1),
            ∏ d ∈ ((q I).coeff k).support, (((q I).coeff k).coeff d).den) (Finset.mem_univ I)))
      · rw [notMem_support_iff.mp hd]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  refine ⟨N₁, hpos, fun I b => ?_⟩
  set n := (q I).natDegree with hn
  set w := w270325 g M with hw
  have hlift : ∀ j : Fin n, ∃ r : MvPolynomial (w935068 g M ⊕ w935068 g M) ℤ,
      map (algebraMap ℤ ℚ) r = C ((N₁ : ℚ) ^ ((j : ℕ) + 1)) *
        weightedHomogeneousComponent w (((j : ℕ) + 1) * (g + 1)) ((q I).coeff (n - 1 - j)) := by
    intro j
    refine w001194 N₁ _ (fun d => ?_) _
    rw [coeff_weightedHomogeneousComponent]
    split_ifs
    · exact hden _ _ _
    · simp
  choose d hd using hlift
  refine ⟨n, d, fun j => w252035 ?_, fun τ hτ hb z => ?_⟩
  · have w728137 := (isWeightedHomogeneous_C w ((N₁ : ℚ) ^ ((j : ℕ) + 1))).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) (((j : ℕ) + 1) * (g + 1))
        ((q I).coeff (n - 1 - j)))
    rw [zero_add] at w728137
    rw [hd j]
    exact w728137
  set G : w935068 g M ⊕ w935068 g M → ℂ :=
    Sum.elim (fun c => w667951 M τ c / w667951 M τ b)
      (fun c => w304546 M τ z c) with hG
  set V := w127550 M τ z I b with hV
  have hB := w682669 w G (g + 1) V (q I) (fun t ht => by
    have h0 := hq I τ z (Units.mk0 (w667951 M τ b)⁻¹ (inv_ne_zero hb)) (Units.mk0 t ht) hτ
    have w990265 : (fun i => t ^ w i * G i) = Sum.elim
        (fun c => ((Units.mk0 (w667951 M τ b)⁻¹ (inv_ne_zero hb) : ℂˣ) : ℂ) *
          w667951 M τ c)
        (fun c => ((Units.mk0 t ht : ℂˣ) : ℂ) * w304546 M τ z c) := by
      funext i
      cases i <;> simp [hw, w270325, hG, div_eq_mul_inv, mul_comm]
    have w107972 : t ^ (g + 1) * V =
        ((Units.mk0 (w667951 M τ b)⁻¹ (inv_ne_zero hb) : ℂˣ) : ℂ) ^ 2 *
          ((Units.mk0 t ht : ℂˣ) : ℂ) ^ (g + 1) *
            (w938599 M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
      simp only [Units.val_mk0, hV, w127550]
      ring
    rw [w990265, w107972]
    exact h0)
  rw [← hn] at hB
  have hlead : (q I).coeff n = 1 := hmonic I
  have htop : aeval G (weightedHomogeneousComponent w ((g + 1) * (n - n)) ((q I).coeff n)) = 1 := by
    rw [hlead, Nat.sub_self, mul_zero,
      (isWeightedHomogeneous_one ℚ w).weightedHomogeneousComponent_same, map_one]
  have w220495 : ∀ j : Fin n, aeval G (d j) = (N₁ : ℂ) ^ ((j : ℕ) + 1) *
      aeval G (weightedHomogeneousComponent w ((g + 1) * (n - (n - 1 - j))) ((q I).coeff
        (n - 1 - j))) := by
    intro j
    rw [← MvPolynomial.aeval_map_algebraMap ℚ, hd j, map_mul, aeval_C,
      show (g + 1) * (n - (n - 1 - (j : ℕ))) = ((j : ℕ) + 1) * (g + 1) by
        rw [show n - (n - 1 - (j : ℕ)) = (j : ℕ) + 1 by omega, mul_comm]]
    simp
  simp only [w220495]
  rw [Finset.sum_range_succ, htop, one_mul] at hB
  rw [Fin.sum_univ_eq_sum_range (fun j => (N₁ : ℂ) ^ (j + 1) *
      aeval G (weightedHomogeneousComponent w ((g + 1) * (n - (n - 1 - j))) ((q I).coeff
        (n - 1 - j))) * ((N₁ : ℂ) * V) ^ (n - 1 - j)) n]
  have hsum : ∑ j ∈ Finset.range n, (N₁ : ℂ) ^ (j + 1) *
      aeval G (weightedHomogeneousComponent w ((g + 1) * (n - (n - 1 - j))) ((q I).coeff
        (n - 1 - j))) * ((N₁ : ℂ) * V) ^ (n - 1 - j) =
      (N₁ : ℂ) ^ n * ∑ k ∈ Finset.range n,
        aeval G (weightedHomogeneousComponent w ((g + 1) * (n - k)) ((q I).coeff k)) * V ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    rw [show n - 1 - (n - 1 - j) = j by omega, mul_pow, show (N₁ : ℂ) ^ n =
      (N₁ : ℂ) ^ (n - 1 - j + 1) * (N₁ : ℂ) ^ j by rw [← pow_add]; congr 1; omega]
    ring
  rw [hsum, mul_pow, ← mul_add, add_comm (V ^ n), hB, mul_zero]

public theorem w251355 : w903543 := by
  intro h g
  obtain ⟨M₀, w140021, w378092⟩ := h g
  exact ⟨M₀, w140021, fun M hM w157548 => w604995 (w378092 M hM w157548)⟩

end w439130.w611278
