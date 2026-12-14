module

public import P.M79029
public import P.M35620
public import P.M91662

@[expose] public section

namespace w920300.w326614

open Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
noncomputable def w504332 (F : Ideal (𝓞 K) →* ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, w883580.w456063 K P.1 = p then
    F h.choose.1
  else 0

theorem w905359 (F : Ideal (𝓞 K) →* ℂ)
    (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    w504332 K F (w883580.w456063 K P.1) = F P.1 := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      w883580.w456063 K Q.1 = w883580.w456063 K P.1 := ⟨P, rfl⟩
  rw [w504332, dite_eq_left_of_eq_true (eq_true h), w883580.w283466 K h.choose_spec]

theorem w736247 (F : Ideal (𝓞 K) →* ℂ) {p : ℕ}
    (h : w504332 K F p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, w883580.w456063 K P.1 = p := by
  by_contra hn
  exact h (by rw [w504332, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def w520711 (F : Ideal (𝓞 K) →* ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ w504332 K F p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem w481453 (F : Ideal (𝓞 K) →* ℂ) {p : ℕ} (hp : p.Prime) :
    w520711 K F p = w504332 K F p := by
  simp [w520711, hp.ne_zero, hp.factorization]

theorem w422125 (F : Ideal (𝓞 K) →* ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    w520711 K F (w883580.w071291 K I) = F I := by
  conv_rhs =>
    rw [← associated_iff_eq.mp (prod_normalizedFactors (w883580.w361813 K hI))]
  rw [w883580.w071291, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [w481453 K F (w883580.w695509 K P),
    w905359 K F ⟨P, Ideal.isPrime_of_prime hp, h0⟩]

theorem w360962 (F : Ideal (𝓞 K) →* ℂ) (n : ℕ) (hn : w520711 K F n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, w883580.w071291 K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, w883580.w909069 K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := w736247 K F (w481453 K F hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (w883580.w094680 K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, w513829⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [w883580.w980569 K I.2 J.2, hI, w513829]

theorem w038384 (F : Ideal (𝓞 K) →* ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ w883580.w071291 K I.1) :
    w520711 K F n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := w360962 K F n h
  exact hn ⟨I, hI⟩

theorem w280915 (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Summable fun n ↦ ‖w520711 K F n‖ := by
  rw [← (w883580.w806270 K).summable_iff fun n hn ↦ by
    rw [w038384 K F n hn, norm_zero]]
  refine hF.congr fun I ↦ ?_
  simp only [Function.comp_apply, w422125 K F I.2]

theorem w595373 (F : Ideal (𝓞 K) →* ℂ) :
    ∑' n, w520711 K F n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← (w883580.w806270 K).tsum_eq (f := fun n ↦ w520711 K F n) fun n hn ↦ by
    by_contra h
    exact hn (w038384 K F n h)]
  exact tsum_congr fun I ↦ w422125 K F I.2

theorem w075898 (F : Ideal (𝓞 K) →* ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - w520711 K F p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨w883580.w456063 K P.1, w883580.w695509 K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (w883580.w283466 K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - w520711 K F p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [w481453 K F (w883580.w695509 K P.1), w905359]
  · have h1 : w504332 K F p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [w481453 K F p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := w736247 K F h1
    exact ⟨P, Subtype.ext hP⟩

theorem w085268 (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1)) =
      ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← w075898 K F,
    EulerProduct.exp_tsum_primes_log_eq_tsum (w280915 K F hF), w595373 K F]

variable {K}

noncomputable def w434864 (c : w043154 K) (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := c.toFun I * (absNorm I : ℂ) ^ (-s)
  map_one' := by
    change c.toFun 1 * ((absNorm (1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) = 1
    rw [map_one, Nat.cast_one, Complex.one_cpow, mul_one, Ideal.one_eq_top, c.map_top]
  map_mul' I J := by
    change c.toFun (I * J) * ((absNorm (I * J) : ℕ) : ℂ) ^ (-s) =
      c.toFun I * (absNorm I : ℂ) ^ (-s) * (c.toFun J * (absNorm J : ℂ) ^ (-s))
    rw [c.map_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem w197188 (c : w043154 K) (s : ℂ) (I : Ideal (𝓞 K)) :
    w434864 c s I = c.toFun I * (absNorm I : ℂ) ^ (-s) := rfl

theorem w247614 (c : w043154 K) (s : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ‖w434864 c s I‖ ≤ (absNorm I : ℝ) ^ (-s.re) := by
  rw [w197188, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero fun h ↦ hI (absNorm_eq_zero_iff.mp h)),
    Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (c.norm_le_one I)

theorem w630671 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (h0 : P ≠ ⊥) : ‖w434864 c s P‖ < 1 := by
  refine (w247614 c s h0).trans_lt ?_
  have h2 := w883580.w411799 K hP h0
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < absNorm P))
    (by linarith)

theorem w627407 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖w434864 c s I.1‖ :=
  (w883580.w366413 K hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun I ↦ w247614 c s I.2

theorem w235726 (c : w043154 K) {n : ℕ} (hn : n ≠ 0) :
    c.coeff n =
      ∑' y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n}, c.toFun y.1.1 := by
  let e : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} ≃
      {I : Ideal (𝓞 K) // absNorm I = n} :=
    { toFun := fun I ↦ ⟨I.1.1, I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, w883580.w427522 K I.2 hn⟩, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Eq.trans ?_ (e.tsum_eq fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦ c.toFun I.1).symm
  rw [tsum_eq_finsum (Set.toFinite _), w043154.coeff]
  exact (finsum_subtype_eq_finsum_cond (f := c.toFun) fun I ↦ absNorm I = n).symm

theorem w526318 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    c.w040367 s = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, w434864 c s I.1 := by
  have hsum := (w627407 c hs).of_norm
  have h1 := ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
    absNorm I.1).hasSum_iff.mpr hsum.hasSum).sigma fun n ↦ (Summable.of_finite).hasSum
  rw [← h1.tsum_eq, w043154.w040367, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      w434864 c s ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
        absNorm I.1) ⟨n, y⟩).1 = c.toFun y.1.1 * (n : ℂ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, w197188, y.2]
  simp only [Function.comp_def]
  simp_rw [hc]
  rw [tsum_mul_right, LSeries.term_def, if_neg hn, w235726 c hn, Complex.cpow_neg,
    div_eq_mul_inv]

theorem w124654 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - w434864 c s P.1)) = c.w040367 s := by
  rw [w085268 K (w434864 c s) (w627407 c hs), w526318 c hs]

theorem w149979 {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ z ^ (j + 1) / ((j : ℂ) + 1)) (-Complex.log (1 - z)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h
  convert h using 2 with j
  push_cast
  rfl

end w920300.w326614
