module
public import P.M61995
public import P.M12999
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w641021 w867590 w439130.V.w159965

namespace w772566

section w215269
variable {t : ℕ}

theorem v776837 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem w968251 {L : Type} [Field L] (w : Fin t → Lˣ) (n : ℕ) : v812463 (w ^ n) = fun l => v812463 w l ^ n :=
  w903803 (by simp) (fun i => by simp) fun i => by simp [inv_pow]

theorem w823512 {L : Type} [Field L] {c : L} (hc : c ≠ 0) (x : Fin (t + t + 1) → L) (hx : x 0 = 1)
    (l : Fin (t + t + 1)) : (c • x) l / (c • x) 0 = x l := by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx, mul_one, mul_div_cancel_left₀ _ hc]

end w215269

section divisor

def w059781 : MvPolynomial (Fin (1 + 1 + 1)) ℚ := X (w487240 0) + X (w522378 0) - C 3 * X 0

theorem w088189 : w059781.IsHomogeneous 1 :=
  ((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_C_mul_X _ _)

private theorem w699915 {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra w713276
  push_neg at w713276
  have w220495 : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := w220495 c₀ f (w713276 0)
  have h1 := w220495 c₁ (D f) (w713276 1)
  have h2 := w220495 c₂ (D (D f)) (w713276 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem w146985 (O : ValuationSubring (w747048 1)) (hO : ∀ c : ℚ, algebraMap ℚ (w747048 1) c ∈ O)
    {b : Fin (1 + 1 + 1)} (hb : b = 0 ∨ b = w487240 0 ∨ b = w522378 0) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (w068485 1 0)).foldr (fun D g => D g)
      (aeval (fun l => w970381 1 l / w970381 1 b) w059781)) := by
  set P := (w146250 1 0 : w747048 1)
  have hP0 : P ≠ 0 := (w146250 1 0).ne_zero
  have hP : w068485 1 0 P = P := w546171 0
  have hQ : w068485 1 0 P⁻¹ = -P⁻¹ := w085091 0
  have h3 : w068485 1 0 (3 : w747048 1) = 0 := by
    simpa using (w068485 1 0).map_natCast 3
  have hf : aeval (fun l => w970381 1 l / w970381 1 b) w059781 =
      P / w970381 1 b + P⁻¹ / w970381 1 b - 3 * (1 / w970381 1 b) := by
    simp only [w059781, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, w970381,
      w160277, w784097, w568914]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => w970381 1 l / w970381 1 0) w059781 = P + P⁻¹ - 3 := by
      rw [hf, show w970381 1 0 = 1 from w568914 _]
      ring
    rw [hf']
    refine w699915 O hO _ _ (-1 / 3) 0 (1 / 3) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, h3, map_div₀, map_one, map_zero, map_ofNat]
    ring
  · have hf' : aeval (fun l => w970381 1 l / w970381 1 (w487240 0)) w059781 =
        1 + P⁻¹ * P⁻¹ - 3 * P⁻¹ := by
      rw [hf, show w970381 1 (w487240 0) = P from w160277 _ _, div_self hP0]
      ring
    rw [hf']
    refine w699915 O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => w970381 1 l / w970381 1 (w522378 0)) w059781 =
        P * P + 1 - 3 * P := by
      rw [hf, show w970381 1 (w522378 0) = P⁻¹ from w784097 _ _, div_self (inv_ne_zero hP0)]
      field_simp
    rw [hf']
    refine w699915 O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem w451208 : (w382262 ℚ 1).w524619 0 (w970381 1) (fun _ : Unit => w059781) := by
  intro O b hO _ _
  have hb : b = 0 ∨ b = w487240 0 ∨ b = w522378 0 := by
    rcases w327419 b with h | ⟨a, h⟩ | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h, Fin.fin_one_eq_zero a]))
    · exact Or.inr (Or.inr (by rw [h, Fin.fin_one_eq_zero a]))
  obtain ⟨n, hn⟩ := w146985 O hO hb
  exact ⟨(), List.replicate n (w068485 1 0), fun D hD a' =>
    (List.eq_of_mem_replicate hD) ▸ w816585 0 a', hn⟩

def w015170 : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1

theorem w769407 : Irreducible w015170 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · have h : w015170.natDegree = 2 := by unfold w015170; compute_degree!
    rw [h]
    decide
  · have h : x ^ 2 - 3 * x + 1 = 0 := by simpa [w015170] using hx
    have hsq : IsSquare (5 : ℚ) := ⟨2 * x - 3, by linear_combination (-4) * h⟩
    have h5 : IsSquare (5 : ℤ) := by simpa using (Rat.isSquare_iff.1 hsq).1
    obtain ⟨r, hr⟩ := h5
    have h1 : r ≤ 2 := by nlinarith
    have h2 : -2 ≤ r := by nlinarith
    interval_cases r <;> norm_num at hr

instance : Fact (Irreducible w015170) := ⟨w769407⟩

theorem w770114 : AdjoinRoot.root w015170 * (3 - AdjoinRoot.root w015170) = 1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of w015170) (AdjoinRoot.root w015170)
      (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) = 0 := AdjoinRoot.eval₂_root w015170
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  rw [map_ofNat] at h
  linear_combination -h

def w717125 : (AdjoinRoot w015170)ˣ := Units.mkOfMulEqOne _ _ w770114

def w663116 : Fin (1 + 1 + 1) → AdjoinRoot w015170 := v812463 fun _ => w717125

theorem w535051 : w663116 0 = 1 := w568914 _

theorem w722249 : w663116 (w487240 0) = AdjoinRoot.root w015170 := w160277 _ _

theorem w003924 : w663116 (w522378 0) = 3 - AdjoinRoot.root w015170 := by
  rw [w663116, w784097]
  exact inv_eq_of_mul_eq_one_right w770114

def v089293 (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : MvPolynomial (Fin (1 + 1 + 1)) ℚ :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X 0 ^ (p.totalDegree - d) * homogeneousComponent d p

theorem v786488 (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) :
    (v089293 p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have h := ((isHomogeneous_X ℚ (0 : Fin (1 + 1 + 1))).pow (p.totalDegree - d)).mul
    (homogeneousComponent_isHomogeneous d p)
  rwa [one_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))] at h

theorem w631035 {L : Type} [CommRing L] [Algebra ℚ L] {x : Fin (1 + 1 + 1) → L} (hx : x 0 = 1)
    (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : aeval x (v089293 p) = aeval x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [v089293, map_sum, map_mul, map_pow, aeval_X, hx, one_pow, one_mul]

theorem w076607 {p : MvPolynomial (Fin (1 + 1 + 1)) ℚ} (hp : aeval (w970381 1) p = 0) :
    aeval w663116 p = 0 := by
  have h : aeval (w970381 1) (v089293 p) = 0 := by
    rw [w631035 (x := w970381 1) (w568914 _), hp]
  rw [← w631035 (x := w663116) w535051]
  exact w650992 (v786488 p) h _

theorem w171706 : aeval w663116 w059781 = 0 := by
  simp only [w059781, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, w535051,
    w722249, w003924]
  ring

abbrev w706249 : Ideal (MvPolynomial (Fin (1 + 1 + 1)) ℚ) :=
  RingHom.ker (aeval (R := ℚ) (w970381 1)) ⊔ Ideal.span {w059781}

theorem w868640 : w706249 ≤ RingHom.ker (aeval (R := ℚ) w663116) :=
  sup_le (fun _ hp => RingHom.mem_ker.2 (w076607 (RingHom.mem_ker.1 hp)))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 w171706)))

def w702279 (l : Fin (1 + 1 + 1)) : Polynomial ℚ :=
  if l = w487240 0 then Polynomial.X else if l = w522378 0 then 3 - Polynomial.X else 1

theorem w962955 : RingHom.ker (aeval (R := ℚ) w663116) ≤ w706249 := by
  intro p hp
  rw [RingHom.mem_ker] at hp
  let σ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (1 + 1 + 1)) ℚ := Polynomial.aeval (X (w487240 0))
  let m := Ideal.Quotient.mk w706249
  have w441061 : ∀ q, aeval (w970381 1) q = 0 → m q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (RingHom.mem_ker.2 hq))
  have hg0 : w970381 1 0 = 1 := w568914 _
  have hgu : w970381 1 (w487240 0) = w146250 1 0 := w160277 _ _
  have w247319 : w970381 1 (w522378 0) = (w146250 1 0 : w747048 1)⁻¹ := w784097 _ _
  have h0 : m (X 0) = 1 := by
    have := w441061 (X 0 - 1) (by simp [hg0])
    rwa [map_sub, map_one, sub_eq_zero] at this
  have huv : m (X (w487240 0)) * m (X (w522378 0)) = 1 := by
    have := w441061 (X (w487240 0) * X (w522378 0) - 1) (by simp [hgu, w247319, (w146250 1 0).ne_zero])
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  have hs : m (X (w487240 0)) + m (X (w522378 0)) - 3 * m (X 0) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl) : w059781 ∈ w706249)
    rwa [w059781, show (C 3 : MvPolynomial (Fin (1 + 1 + 1)) ℚ) = 3 from map_ofNat C 3, map_sub, map_add,
      map_mul, map_ofNat] at this
  have w855606 : (Ideal.Quotient.mkₐ ℚ w706249).comp (σ.comp (aeval w702279)) = Ideal.Quotient.mkₐ ℚ w706249 := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hvu : w522378 (0 : Fin 1) ≠ w487240 0 := by decide
    rcases w327419 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [AlgHom.comp_apply, aeval_X, w702279, if_neg (w884591 0).symm,
        if_neg (w048061 0).symm, map_one, Ideal.Quotient.mkₐ_eq_mk]
      exact h0.symm
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [σ, w702279]
    · obtain rfl := Fin.fin_one_eq_zero i
      have hc : w702279 (w522378 0) = 3 - Polynomial.X := by simp [w702279, hvu]
      simp only [AlgHom.comp_apply, aeval_X, hc, Ideal.Quotient.mkₐ_eq_mk, σ, map_sub, map_ofNat, Polynomial.aeval_X]
      linear_combination -hs - 3 * h0
  have hp' : m p = m (σ (aeval w702279 p)) := by
    have := congrArg (fun f => f p) w855606
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this.symm
  have hσ : ∀ q, aeval w663116 (σ q) = AdjoinRoot.mk w015170 q := fun q => by
    change aeval w663116 (Polynomial.aeval (X (w487240 0)) q) = _
    rw [← Polynomial.aeval_algHom_apply, aeval_X, w722249]
    exact AdjoinRoot.aeval_eq q
  have hdiff : aeval w663116 (p - σ (aeval w702279 p)) = 0 :=
    RingHom.mem_ker.1 (w868640 (Ideal.Quotient.eq.1 hp'))
  rw [map_sub, hp, zero_sub, neg_eq_zero, hσ, AdjoinRoot.mk_eq_zero] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hq : m (σ w015170) = 0 := by
    simp only [w015170, σ, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat,
      map_one]
    linear_combination m (X (w487240 0)) * hs - huv + 3 * m (X (w487240 0)) * h0
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [hp', hr, map_mul, map_mul, hq, zero_mul]

theorem w399729 : (w382262 ℚ 1).v354052 (w970381 1) w059781 := by
  intro b hb _
  obtain rfl := w362697.1 hb
  have hξ : (fun l => w970381 1 l / w970381 1 0) = w970381 1 := by
    funext l
    rw [show w970381 1 0 = 1 from w568914 _, div_one]
  rw [hξ]
  change w706249.IsRadical
  rw [le_antisymm w868640 w962955]
  exact (RingHom.ker_isPrime _).isRadical

end divisor

end w772566

open w772566 in
theorem w197455 (k : Type) [Field k] (t : ℕ) (G : (w382262 k t).w606158)
    (hG : ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.v294081 L ≃+ Additive (Fin t → Lˣ),
      ∀ P w, e P = .ofMul w ↔ P.v753664 (v812463 w)) : G.v415162 := by
  refine ⟨∅, fun L _ _ O _ n P x y hn hx hy ⟨o, ho, _, w598112⟩ => ?_⟩
  obtain rfl := w362697.1 ho
  obtain ⟨e, he⟩ := hG L
  have hP : P.v753664 (v812463 (Additive.toMul (e P))) := (he P _).1 rfl
  have w683593 : (n • P).v753664 (v812463 (Additive.toMul (e P) ^ n)) :=
    (he _ _).1 (by rw [map_nsmul, ofMul_pow, ofMul_toMul])
  obtain ⟨c, hc, rfl⟩ := hP.w317189 hx
  obtain ⟨d, hd, rfl⟩ := w683593.w317189 hy
  refine ⟨0, w362697.2 rfl, by simpa using hc, fun l => ?_⟩
  have hl := w598112 l
  rw [w823512 hd _ (w568914 _), w968251] at hl
  rw [w823512 hc _ (w568914 _)]
  exact v776837 O hn hl

open w772566 in
theorem w438367 : ∃ ξ : Fin (1 + 1 + 1) → w747048 1, (w382262 ℚ 1).v079265 0 ξ ∧
    w059781.IsHomogeneous 1 ∧ (w382262 ℚ 1).v354052 ξ w059781 ∧
    (w382262 ℚ 1).w524619 0 ξ (fun _ : Unit => w059781) :=
  ⟨w970381 1, w994200 1, w088189, w399729, w451208⟩

end w387988.w430892
