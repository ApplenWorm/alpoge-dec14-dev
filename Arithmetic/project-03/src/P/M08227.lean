module
public import P.M53251
import P.M44118

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

private theorem w370928 {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

private theorem w138917 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

private theorem w706588 {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k)
    {n : ℕ} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))
private theorem w860570 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) :
    (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))
private theorem w726848 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))
private theorem w925668 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
private theorem w696572 {k' : Type*} [CommRing k'] (f : k →+* k')
    {φ : MvPolynomial (Fin 2) k} {n : ℕ} (h : φ.IsWeightedHomogeneous w n) :
    (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])
private theorem w468011 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
private theorem w814171 (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine w706588 _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights
private theorem w173535 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (w439130.v447140.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, w439130.v447140.wt]
private theorem w734164 (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (w861641 p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    w860570 (w814171 p h) (by simpa using h.pow p)
  unfold w861641
  exact w706588 _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))
private theorem w452749 (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (w439130.v447140.wt a b) (w652651 a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (w439130.v447140.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (w439130.v447140.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (w439130.v447140.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [w439130.v447140.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (w439130.v447140.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (w439130.v447140.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (w439130.v447140.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [w439130.v447140.wt]
  rw [w652651]
  exact w860570 h1 h2
private theorem w143265 (p a b : ℕ) (hb : 0 < b) :
    p • b + p * (a * b) = p • ((b - 1) • a) + p * (a + b) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  ring
private theorem w661509 {a b m0 m1 n0 n1 : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (e : m0 * a + m1 * b = n0 * a + n1 * b) :
    m0 % b = n0 % b ∧ m1 + a * (m0 / b) = n1 + a * (n0 / b) := by
  have w245098 : m0 % b = n0 % b := by
    have h1 : a * m0 % b = a * n0 % b := by
      have : (m0 * a + m1 * b) % b = (n0 * a + n1 * b) % b := by rw [e]
      rwa [mul_comm m0, mul_comm n0, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hab) h1
  refine ⟨w245098, Nat.eq_of_mul_eq_mul_left hb ?_⟩
  have h1 := Nat.mod_add_div m0 b
  have h2 := Nat.mod_add_div n0 b
  rw [← h1, ← h2, w245098] at e
  nlinarith [e]
private theorem w762310 {R : Type*} [CommSemiring R] (m : Fin 2 →₀ ℕ) (c : R) :
    monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
private theorem w995220 {K : Type*} [Field K] {a b N : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (z : Fin 2 → K) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) N) (hz : eval z f = 0) :
    C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a ∣ f := by
  set lam : K := z 0 ^ b / z 1 ^ a with w605702
  have hza : z 1 ^ a ≠ 0 := pow_ne_zero _ h1
  have hl : C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a =
      C (z 1 ^ a) * (X 0 ^ b - C lam * X 1 ^ a : MvPolynomial (Fin 2) K) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, w605702, mul_div_cancel₀ _ hza]
  rw [hl, (IsUnit.map C (Ne.isUnit hza)).mul_left_dvd]
  set h' : MvPolynomial (Fin 2) K := X 0 ^ b - C lam * X 1 ^ a with hh'
  by_cases w029106 : f = 0
  · rw [w029106]; exact dvd_zero _
  obtain ⟨m₀, hm₀⟩ : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => w029106 (support_eq_empty.1 h)
  let T : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K := fun m =>
    C (f.coeff m * lam ^ (m 0 / b)) * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b)))
  have hw : ∀ m ∈ f.support, m 0 * a + m 1 * b = m₀ 0 * a + m₀ 1 * b := fun m hm => by
    rw [← w173535, ← w173535, hf (mem_support_iff.1 hm), hf (mem_support_iff.1 hm₀)]
  have w424931 : ∀ m ∈ f.support, h' ∣ monomial m (f.coeff m) - T m := by
    intro m hm
    obtain ⟨e1, e2⟩ := w661509 hb hab (hw m hm)
    have e : (X 0 ^ m 0 : MvPolynomial (Fin 2) K) = X 0 ^ (m 0 % b) * (X 0 ^ b) ^ (m 0 / b) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have key : monomial m (f.coeff m) - T m = C (f.coeff m) * X 0 ^ (m 0 % b) * X 1 ^ m 1 *
        ((X 0 ^ b) ^ (m 0 / b) - (C lam * X 1 ^ a) ^ (m 0 / b)) := by
      simp only [T, ← e1, ← e2]
      rw [w762310, e, map_mul, map_pow]
      ring
    rw [key]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  set κ : K := ∑ m ∈ f.support, f.coeff m * lam ^ (m 0 / b)
  have hsum : h' ∣ f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) := by
    have hT : C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) = ∑ m ∈ f.support, T m := by
      simp only [T, κ, map_sum, Finset.sum_mul]
    rw [show f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) =
        ∑ m ∈ f.support, (monomial m (f.coeff m) - T m) by
      rw [hT, Finset.sum_sub_distrib, support_sum_monomial_coeff]]
    exact Finset.dvd_sum w424931
  have w355847 : eval z h' = 0 := by
    simp only [hh', map_sub, map_mul, map_pow, eval_X, eval_C, w605702, div_mul_cancel₀ _ hza, sub_self]
  obtain ⟨t, ht⟩ := hsum
  have w000881 := congrArg (eval z) ht
  simp only [map_sub, map_mul, map_pow, hz, w355847, zero_mul, zero_sub, neg_eq_zero, eval_C, eval_X] at w000881
  have hκ : κ = 0 := by
    rcases mul_eq_zero.1 w000881 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 h0
      · exact absurd (pow_eq_zero_iff'.1 h).1 h1
  rw [hκ, C_0, zero_mul, sub_zero] at ht
  exact ⟨t, ht⟩
private theorem w444727 {K : Type*} [Field K] {h y : MvPolynomial (Fin 2) K}
    (hX : ¬ X 0 ∣ h) : ∀ e : ℕ, h ∣ X 0 ^ e * y → h ∣ y
  | 0, hd => by simpa using hd
  | e + 1, ⟨t, ht⟩ => by
    have hp : Prime (X 0 : MvPolynomial (Fin 2) K) := by
      have hq := Polynomial.prime_X (R := MvPolynomial (Fin 1) K)
      rw [← finSuccEquiv_X_zero (R := K) (n := 1)] at hq
      exact (MulEquiv.prime_iff (finSuccEquiv K 1).toMulEquiv).mp hq
    have w672845 : X 0 ∣ h * t := ⟨X 0 ^ e * y, by rw [← ht]; ring⟩
    obtain ⟨t', rfl⟩ := (hp.dvd_or_dvd w672845).resolve_left hX
    refine w444727 hX e ⟨t', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination ht

private theorem w064735 {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (F : Polynomial R) (n : ℕ) (c : ℕ → R)
    (hF : F = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j) :
    u ^ F.natDegree * c 0 =
      ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * (-v) ^ k * u ^ (F.natDegree - k) := by
  have hφ : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  set φ := algebraMap R (FractionRing R)
  have hu' : φ u ≠ 0 := (map_ne_zero_iff _ hφ).2 hu
  set t : FractionRing R := -(φ v) / φ u with w709570
  have ht : t * φ u = -(φ v) := div_mul_cancel₀ _ hu'
  have hom : Polynomial.eval₂ φ t (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0 := by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_comm, ht]; ring
  have h1 : Polynomial.eval₂ φ t F = φ (c 0) := by
    rw [hF, Polynomial.eval₂_finsetSum, Finset.sum_range_succ']
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, hom]
  have h2 : Polynomial.eval₂ φ t F = ∑ k ∈ Finset.range (F.natDegree + 1), φ (F.coeff k) * t ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  apply hφ
  rw [map_mul, map_pow, ← h1, h2, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ F.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have w462571 : φ u ^ F.natDegree = φ u ^ (F.natDegree - k) * φ u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  simp only [map_mul, map_pow, map_neg]
  rw [w462571, ← ht]
  ring

section w543293
variable {p : ℕ} [Fact p.Prime]

private theorem w804828 {a b E N w413722 : ℕ} {u v : w669257 p} {Q : w101355 p} (hQ : w239030 p a b E Q)
    (hu : u.IsWeightedHomogeneous (w439130.v447140.wt a b) w413722)
    (w573381 : v.IsWeightedHomogeneous (w439130.v447140.wt a b) (w413722 + p * (a + b))) :
    (∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k)).IsWeightedHomogeneous
      (w439130.v447140.wt a b) (E + N * w413722) := by
  refine w706588 _ _ fun k hk => ?_
  have w844260 : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  by_cases hE : p * (a + b) * k ≤ E
  swap
  · exact w138917 (by rw [(hQ k).2 (not_le.mp hE)]; simp) _
  refine w370928
    (((hQ k).1.mul ((w726848 w573381).pow k)).mul (hu.pow (N - k))) ?_
  simp only [smul_eq_mul]
  have h1 : k * w413722 ≤ N * w413722 := Nat.mul_le_mul_right w413722 w844260
  zify [hE, w844260, h1]
  ring
private theorem w229196 {w : Fin 2 → ℕ} (n : ℕ) :
    ∀ {φ : w669257 p} {e : ℕ}, φ.IsWeightedHomogeneous w e →
      ∃ e', ((⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[n] φ).IsWeightedHomogeneous w e' := by
  induction n with
  | zero => exact fun h => ⟨_, h⟩
  | succ n ih =>
    intro φ e h
    rw [Function.iterate_succ_apply]
    exact ih (w468011 h 0)
private theorem w585901 (h : w669257 p) : ∀ (m : ℕ) (F : w669257 p),
    h ∣ (⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[m] (h ^ m * F) -
      (m.factorial : w669257 p) * pderiv 0 h ^ m * F
  | 0, F => by simp
  | m + 1, F => by
    have key : pderiv 0 (h ^ (m + 1) * F) =
        h ^ m * (((m + 1 : ℕ) : w669257 p) * pderiv 0 h * F + h * pderiv 0 F) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [Function.iterate_succ_apply, key]
    have ih := w585901 h m (((m + 1 : ℕ) : w669257 p) * pderiv 0 h * F + h * pderiv 0 F)
    have e : (⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : w669257 p) * pderiv 0 h * F + h * pderiv 0 F)) -
        ((m + 1).factorial : w669257 p) * pderiv 0 h ^ (m + 1) * F =
        ((⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : w669257 p) * pderiv 0 h * F + h * pderiv 0 F)) -
          (m.factorial : w669257 p) * pderiv 0 h ^ m * (((m + 1 : ℕ) : w669257 p) * pderiv 0 h * F + h * pderiv 0 F)) +
        h * ((m.factorial : w669257 p) * pderiv 0 h ^ m * pderiv 0 F) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    exact dvd_add ih (dvd_mul_right _ _)

private theorem w751648 (b : ℕ) (f : w669257 p) : w908460 p b (Polynomial.C f) = Polynomial.C (pderiv 0 f) := by
  rw [w908460, Polynomial.sum_C_index (by simp), Polynomial.derivative_C, mul_zero, sub_zero,
    Polynomial.monomial_zero_left]
private theorem w303361 (b n : ℕ) (f : w669257 p) :
    (w908460 p b)^[n] (Polynomial.C f) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, w751648, ih]
private theorem w648932 (w431653 : w732475) (b n : ℕ) (f g : w101355 p) :
    (w908460 p b)^[n] (f + g) = (w908460 p b)^[n] f + (w908460 p b)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      (w431653 p 0 b 0 f g).2.2.2, ih]
private theorem w574643 (w431653 : w732475) (b m : ℕ) (h r : w669257 p) (om : w101355 p)
    (hom : w908460 p b om = Polynomial.C (h ^ (p - 1) * r)) (hm : m + 1 ≤ p) (f : w101355 p)
    (hf : ∃ A B : w101355 p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) :
    ∃ A B : w101355 p, w908460 p b f = Polynomial.C (h ^ m) * A + om * B := by
  obtain ⟨A, B, rfl⟩ := hf
  have hmul : ∀ f g : w101355 p, w908460 p b (f * g) = w908460 p b f * g + f * w908460 p b g :=
    fun f g => (w431653 p 0 b 0 f g).2.2.1
  have w081924 : ∀ f g : w101355 p, w908460 p b (f + g) = w908460 p b f + w908460 p b g :=
    fun f g => (w431653 p 0 b 0 f g).2.2.2
  obtain ⟨t, ht⟩ : ∃ t, p - 1 = m + t := ⟨p - 1 - m, by omega⟩
  refine ⟨Polynomial.C (((m + 1 : ℕ) : w669257 p) * pderiv 0 h) * A + Polynomial.C h * w908460 p b A +
      Polynomial.C (h ^ t * r) * B, w908460 p b B, ?_⟩
  rw [w081924, hmul, hmul, w751648, hom, ht, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul, map_pow, map_natCast, pow_add]
  ring
private theorem w884024 (w431653 : w732475) (b : ℕ) (h r : w669257 p) (om : w101355 p)
    (hom : w908460 p b om = Polynomial.C (h ^ (p - 1) * r)) (n : ℕ) :
    ∀ (m : ℕ), m + n ≤ p → ∀ f : w101355 p, (∃ A B : w101355 p, f = Polynomial.C (h ^ (m + n)) * A + om * B) →
      ∃ A B : w101355 p, (w908460 p b)^[n] f = Polynomial.C (h ^ m) * A + om * B := by
  induction n with
  | zero => exact fun m _ f hf => hf
  | succ n ih =>
    intro m hmn f hf
    rw [Function.iterate_succ_apply]
    refine ih m (by omega) _ (w574643 w431653 b (m + n) h r om hom (by omega) f ?_)
    rwa [show m + n + 1 = m + (n + 1) by omega]
private theorem w059421 (ε : w101355 p →+* w646443 p) (z : Fin 2 → w646443 p) (h : w669257 p) (om : w101355 p)
    (w936743 : ∀ f, ε (Polynomial.C f) = eval z f) (hh : eval z h = 0) (hom : ε om = 0) (m : ℕ) (f : w101355 p)
    (hf : ∃ A B : w101355 p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) : ε f = 0 := by
  obtain ⟨A, B, rfl⟩ := hf
  rw [map_add, map_mul, map_mul, w936743, hom, map_pow, hh]
  simp
private theorem w598665 (w431653 : w732475) (b : ℕ) (ε : w101355 p →+* w646443 p) (z : Fin 2 → w646443 p)
    (w936743 : ∀ f, ε (Polynomial.C f) = eval z f) :
    ∀ (m : ℕ) (c : w669257 p) (Q : w101355 p), (∀ j < m, ε ((w908460 p b)^[j] Q) = 0) →
      ε ((w908460 p b)^[m] (Polynomial.C c * Q)) = eval z c * ε ((w908460 p b)^[m] Q)
  | 0, c, Q, _ => by simp [w936743]
  | m + 1, c, Q, hQ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, (w431653 p 0 b 0 _ _).2.2.1, w751648,
      w648932 w431653, map_add,
      w598665 w431653 b ε z w936743 m _ Q (fun j hj => hQ j (by omega)),
      w598665 w431653 b ε z w936743 m c (w908460 p b Q)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hQ (j + 1) (by omega)),
      hQ m (by omega), mul_zero, zero_add]

private theorem w306758 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : Fin 2 → A)
    (Ψ : MvPolynomial (Fin 2) ℤ) : f (aeval g Ψ) = aeval (fun i => f (g i)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem w295844 {B : Type*} [CommRing B] (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ((eval x Ψ : ℤ) : B) = aeval (fun i => (x i : B)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem w987903 (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) (hj : j < 2) :
    ev (w646443 p) w184290 (w664217 p (w646443 p) x) ((w582686 p Ψ).coeff j) =
      ((eval x Ψ : ℤ) : WittVector p (w646443 p)).coeff j := by
  have h1 : ev (w646443 p) w184290 (w664217 p (w646443 p) x) ((w582686 p Ψ).coeff j) =
      (WittVector.map (ev (w646443 p) w184290 (w664217 p (w646443 p) x) : v129527 (w646443 p) w184290 →+* w646443 p) (w582686 p Ψ)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  have h2 : WittVector.truncate 2
      (WittVector.map (ev (w646443 p) w184290 (w664217 p (w646443 p) x) : v129527 (w646443 p) w184290 →+* w646443 p) (w582686 p Ψ)) =
      WittVector.truncate 2 ((eval x Ψ : ℤ) : WittVector p (w646443 p)) := by
    rw [w582686, w306758, w295844, w306758, w306758]
    congr 2
    funext i
    exact w920867 (K := w646443 p) (dep := w184290) (w664217 p (w646443 p) x) i
  rw [h1, ← WittVector.coeff_truncate _ (⟨j, hj⟩ : Fin 2), h2, WittVector.coeff_truncate]

end w543293

theorem w008713 (w255992 : w362078) (w414257 : w118111) (w675157 : w474073) (w431653 : w732475) (w112323 : w618295)
    (w899762 : w952228) : w831683 := by
  intro p _ a b E i x Q ha hb hab w815029 hx hQ hip hind hnot
  have : CharP (w646443 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (w646443 p)).injective p
  have hp : p.Prime := Fact.out
  have w791419 : (b : w646443 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (w646443 p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have w683052 : ((x 0 : ℤ) : w646443 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (w646443 p) p]
    exact fun h => hx (h.mul_right (x 1))
  have w832455 : ((x 1 : ℤ) : w646443 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (w646443 p) p]
    exact fun h => hx (h.mul_left (x 0))
  have w468756 : w454857 p (w652651 a b x) =
      C (((x 1 : ℤ) : w646443 p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : w646443 p) ^ b) * X 1 ^ a := by
    simp [w454857, w652651]
  have hpd : pderiv 0 (w454857 p (w652651 a b x)) = C ((b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a) * X 0 ^ (b - 1) := by
    rw [w468756, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a ≠ 0 := mul_ne_zero w791419 (pow_ne_zero _ w832455)
  have hX : ¬ (X 0 : w669257 p) ∣ w454857 p (w652651 a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → w646443 p)) he
    rw [w468756] at h
    simp [zero_pow hb.ne', w683052] at h
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → w646443 p, z = fun j => ((x j : ℤ) : w646443 p) := ⟨_, rfl⟩
  have w534474 : w454857 p (w652651 a b x) = C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a := by
    rw [w468756, hz]
  obtain ⟨ε, hε⟩ : ∃ ε : w101355 p →+* w646443 p, ∀ f, w271110 p a b x f = ε f :=
    ⟨(ev (w646443 p) w184290 (w664217 p (w646443 p) x) : v129527 (w646443 p) w184290 →+* w646443 p).comp (v602423 p a b), fun _ => rfl⟩
  have w936743 : ∀ f, ε (Polynomial.C f) = eval z f := fun f => by
    rw [← hε, hz]; exact w255992 p a b x f
  have w355847 : eval z (w454857 p (w652651 a b x)) = 0 := by
    rw [w534474]; simp only [map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have w475613 := w452749 a b x
  have w427636 : eval x (w652651 a b x) = 0 := by
    simp only [w652651, map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have w117865 : ε (w603970 p b (w652651 a b x)) = 0 := by
    rw [← hε]
    show ev (w646443 p) w184290 (w664217 p (w646443 p) x) (v602423 p a b (w603970 p b (w652651 a b x))) = 0
    rw [(w414257 p a b (a * b) (w652651 a b x) w475613).1]
    simp only [map_sub, map_mul, map_pow]
    rw [w987903 x _ 1 (by norm_num), w987903 x _ 0 (by norm_num), w427636]
    simp [hp.ne_zero]
  have w329637 : w908460 p b (w603970 p b (w652651 a b x)) = Polynomial.C (w454857 p (w652651 a b x) ^ (p - 1) *
      -(C (b : w646443 p) * X 1 ^ p * pderiv 0 (w454857 p (w652651 a b x)))) := by
    rw [(w112323 p a b 0 (w652651 a b x)).1, ← map_neg]
    congr 1
    ring
  obtain ⟨s, w, n, c, hs, hrel, w157548, heq⟩ := hind
  obtain ⟨g, hg⟩ := w157548 0
  have hg' : c 0 = w454857 p (w652651 a b x) ^ i * g := by simpa using hg
  have hsplit : Polynomial.C s * Q = Polynomial.C (w454857 p (w652651 a b x) ^ i * g) +
      w603970 p b (w652651 a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * w603970 p b (w652651 a b x) ^ j := by
    rw [heq, Finset.sum_range_succ', hg', Finset.mul_sum, add_comm, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
  have w240261 : eval z s ≠ 0 := by
    intro h0
    have hdvd : w454857 p (w652651 a b x) ∣ s := by
      rw [w534474]
      exact w995220 hb hab z (by rw [hz]; exact w683052) (by rw [hz]; exact w832455) hs h0
    have hu := (hrel hdvd dvd_rfl).map (eval z)
    rw [w355847] at hu
    exact not_isUnit_zero hu
  have w307406 : ∀ m < i, ε ((w908460 p b)^[m] (Polynomial.C s * Q)) = 0 := by
    intro m hm
    obtain ⟨A, B', hAB⟩ := w884024 w431653 b (w454857 p (w652651 a b x)) _ _ w329637 m (i - m)
      (by omega) (Polynomial.C s * Q)
      ⟨Polynomial.C g, _, by rw [hsplit, show i - m + m = i by omega, map_mul]⟩
    refine w059421 ε z _ _ w936743 w355847 w117865 (i - m - 1) _ ⟨A, B', ?_⟩
    rw [hAB, show i - m - 1 + 1 = i - m by omega]
  have w800715 : ∀ m < i, ε ((w908460 p b)^[m] Q) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m w728601 =>
      intro hm
      have h1 := w598665 w431653 b ε z w936743 m s Q (fun j hj => w728601 j hj (by omega))
      rw [w307406 m hm] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left w240261
  have w107972 : ε ((w908460 p b)^[i] (Polynomial.C s * Q)) =
      eval z ((i.factorial : w669257 p) * pderiv 0 (w454857 p (w652651 a b x)) ^ i * g) := by
    rw [hsplit, w648932 w431653, map_add, w303361, w936743]
    have hB0 : ε ((w908460 p b)^[i] (w603970 p b (w652651 a b x) *
        ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * w603970 p b (w652651 a b x) ^ j)) = 0 := by
      obtain ⟨A, B', hAB⟩ := w884024 w431653 b (w454857 p (w652651 a b x)) _ _ w329637 i
        (p - i - 1 + 1) (by omega)
        (w603970 p b (w652651 a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * w603970 p b (w652651 a b x) ^ j)
        ⟨0, _, by rw [mul_zero, zero_add]⟩
      exact w059421 ε z _ _ w936743 w355847 w117865 _ _ ⟨A, B', hAB⟩
    rw [hB0, add_zero]
    obtain ⟨t, ht⟩ := w585901 (w454857 p (w652651 a b x)) i g
    rw [eq_add_of_sub_eq ht, map_add, map_mul, w355847, zero_mul, zero_add]
  have htop := w598665 w431653 b ε z w936743 i s Q w800715
  rw [hε]
  intro h0
  rw [h0, mul_zero, w107972] at htop
  obtain ⟨u, hu⟩ : ∃ u : w669257 p, u = pderiv 0 (w454857 p (w652651 a b x)) ^ p := ⟨_, rfl⟩
  obtain ⟨v, w573381⟩ : ∃ v : w669257 p, v = C (b : w646443 p) * X 1 ^ p * w116538 p (w652651 a b x) := ⟨_, rfl⟩
  have w719579 : w603970 p b (w652651 a b x) = Polynomial.C u * Polynomial.X + Polynomial.C v := by
    rw [hu, w573381]; rfl
  have hu0 : u ≠ 0 := by
    rw [hu, hpd]
    exact pow_ne_zero _ (mul_ne_zero (fun h0 => hc (C_eq_zero.1 h0)) (pow_ne_zero _ (X_ne_zero _)))
  have huw : u.IsWeightedHomogeneous (w439130.v447140.wt a b) (p • ((b - 1) • w439130.v447140.wt a b 0)) := by
    rw [hu, hpd]
    exact (w925668
      ((isWeightedHomogeneous_X (w646443 p) (w439130.v447140.wt a b) 0).pow (b - 1)) _).pow p
  have hvw : v.IsWeightedHomogeneous (w439130.v447140.wt a b) (p • ((b - 1) • w439130.v447140.wt a b 0) + p * (a + b)) := by
    rw [w573381]
    refine w370928 ((w925668
      ((isWeightedHomogeneous_X (w646443 p) (w439130.v447140.wt a b) 1).pow p) _).mul
      (w696572 _ (w734164 p w475613))) ?_
    exact w143265 p a b hb
  obtain ⟨N, hN⟩ : ∃ N, N = (Polynomial.C s * Q).natDegree := ⟨_, rfl⟩
  have w354342 := w064735 u v hu0 (Polynomial.C s * Q) n c (by rw [heq, w719579])
  rw [← hN] at w354342
  have hG : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
      w454857 p (w652651 a b x) ^ i * (u ^ N * g) := by
    have e1 : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C s * Q).coeff k * (-v) ^ k * u ^ (N - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul]; ring
    rw [e1, ← w354342, hg']
    ring
  have w089497 := hs.mul (w804828 (N := N) hQ huw hvw)
  rw [hG] at w089497
  obtain ⟨e', w168374⟩ := w229196 i w089497
  obtain ⟨t, ht⟩ := w585901 (w454857 p (w652651 a b x)) i (u ^ N * g)
  have w164261 : eval z ((⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[i]
      (w454857 p (w652651 a b x) ^ i * (u ^ N * g))) = 0 := by
    rw [eq_add_of_sub_eq ht, map_add, map_mul, w355847, zero_mul, zero_add,
      show (i.factorial : w669257 p) * pderiv 0 (w454857 p (w652651 a b x)) ^ i * (u ^ N * g) =
        (i.factorial : w669257 p) * pderiv 0 (w454857 p (w652651 a b x)) ^ i * g * u ^ N by ring,
      map_mul, htop, zero_mul]
  have hF : w454857 p (w652651 a b x) ∣ (⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[i]
      (w454857 p (w652651 a b x) ^ i * (u ^ N * g)) := by
    rw [w534474]
    rw [w534474] at w164261 w168374
    exact w995220 hb hab z (by rw [hz]; exact w683052) (by rw [hz]; exact w832455) w168374 w164261
  have w137697 : w454857 p (w652651 a b x) ∣ (i.factorial : w669257 p) * pderiv 0 (w454857 p (w652651 a b x)) ^ i * (u ^ N * g) := by
    have := dvd_sub hF ⟨t, ht⟩
    rwa [sub_sub_cancel] at this
  have w353262 : (i.factorial : w669257 p) * pderiv 0 (w454857 p (w652651 a b x)) ^ i * (u ^ N * g) =
      X 0 ^ ((b - 1) * (i + p * N)) *
        (C ((i.factorial : w646443 p) * ((b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a) ^ (i + p * N)) * g) := by
    obtain ⟨k, hk⟩ : ∃ k, k = i + p * N := ⟨_, rfl⟩
    have e1 : pderiv 0 (w454857 p (w652651 a b x)) ^ i * u ^ N =
        (C ((b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a) * X 0 ^ (b - 1)) ^ k := by
      rw [hu, hpd, ← pow_mul, ← pow_add, hk]
    have e2 : (C ((b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a) * X 0 ^ (b - 1) : w669257 p) ^ k =
        C (((b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a) ^ k) * X 0 ^ ((b - 1) * k) := by
      rw [mul_pow, ← map_pow, ← pow_mul]
    rw [← hk, map_mul, map_natCast]
    calc (i.factorial : w669257 p) * pderiv 0 (w454857 p (w652651 a b x)) ^ i * (u ^ N * g)
        = (i.factorial : w669257 p) * (pderiv 0 (w454857 p (w652651 a b x)) ^ i * u ^ N) * g := by ring
      _ = (i.factorial : w669257 p) * (C (((b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a) ^ k) * X 0 ^ ((b - 1) * k)) * g := by
        rw [e1, e2]
      _ = _ := by ring
  rw [w353262] at w137697
  have hfac : (i.factorial : w646443 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (w646443 p) p, hp.dvd_factorial]
    omega
  have w792287 : w454857 p (w652651 a b x) ∣ g := by
    have h1 := w444727 hX _ w137697
    exact (IsUnit.dvd_mul_left ((Ne.isUnit (mul_ne_zero hfac (pow_ne_zero _ hc))).map C)).1 h1
  apply hnot
  refine ⟨s, w, n, c, hs, hrel, fun j => ?_, heq⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.mul_zero, Nat.sub_zero, pow_succ, hg']
    exact mul_dvd_mul_left _ w792287
  · have hpj : p ≤ p * j := Nat.le_mul_of_pos_right p hj
    rw [show i + 1 - p * j = 0 by omega, pow_zero]
    exact one_dvd _

end w439130.v447140.w851393
