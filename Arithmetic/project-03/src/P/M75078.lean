module
public import P.M53251
public import P.M67784

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

theorem w460898 (i : Fin 2) : w269440 p (w321856 i 0) = 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((0 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1 / p
  rw [Fin.val_zero, zero_add, pow_one, pow_two, div_mul_eq_div_div, div_self hp]

theorem w031296 (i : Fin 2) : w269440 p (w321856 i 1) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((1 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1
  rw [Fin.val_one]
  exact div_self (pow_ne_zero _ hp)

theorem w279411 (a b : ℕ) (i : Fin 2) (k : ℕ) :
    (X (w321856 i 0) ^ k : v129527 (w646443 p) w184290) ∈ w548977 p w184290 (w646443 p) (w755173 a b) (k * (w755173 a b i / p)) := by
  have h := w595802 (w360855.w143506 (p := p) (K := w646443 p) (w755173 a b) (w321856 i 0)) k
  rw [w460898, mul_one_div] at h
  exact h

theorem w599096 (a b : ℕ) (i : Fin 2) :
    (X (w321856 i 1) : v129527 (w646443 p) w184290) ∈ w548977 p w184290 (w646443 p) (w755173 a b) (w755173 a b i) := by
  have h := w360855.w143506 (p := p) (K := w646443 p) (w755173 a b) (w321856 i 1)
  rw [w031296, mul_one] at h
  exact h

theorem w899699 {a b w : ℕ} {f : w669257 p} (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) w) :
    lo p f ∈ w548977 p w184290 (w646443 p) (w755173 a b) ((w : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight (w439130.v447140.wt a b) m = w := hf (mem_support_iff.1 hm)
  have hw' : ((m 0 * a + m 1 * b : ℕ) : ℝ) = w := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [w439130.v447140.wt]
  have w295639 : lo p (monomial m (f.coeff m)) = f.coeff m • (X (w321856 0 0) ^ m 0 * X (w321856 1 0) ^ m 1) := by
    rw [smul_eq_C_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [lo]
  rw [w295639]
  refine Submodule.smul_mem _ _ ?_
  have h := w256183 (w279411 p a b 0 (m 0)) (w279411 p a b 1 (m 1))
  have e0 : w755173 a b 0 = (a : ℝ) := rfl
  have e1 : w755173 a b 1 = (b : ℝ) := rfl
  have hd : (w : ℝ) / p = (m 0 : ℝ) * (w755173 a b 0 / p) + (m 1 : ℝ) * (w755173 a b 1 / p) := by
    rw [← hw', e0, e1]
    push_cast
    ring
  rw [hd]
  exact h

theorem w965364 (a b : ℕ) : w847231 p a b ∈ w548977 p w184290 (w646443 p) (w755173 a b) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hx : ∀ i j : Fin 2, (X (w321856 i 0) ^ p * X (w321856 j 1) : v129527 (w646443 p) w184290) ∈
      w548977 p w184290 (w646443 p) (w755173 a b) (w755173 a b i + w755173 a b j) := by
    intro i j
    have h := w256183 (w279411 p a b i p) (w599096 p a b j)
    have hd : w755173 a b i + w755173 a b j = (p : ℝ) * (w755173 a b i / p) + w755173 a b j := by
      rw [mul_div_cancel₀ _ hp]
    rw [hd]
    exact h
  have e : ((a : ℝ) + b) = w755173 a b 1 + w755173 a b 0 := by
    show (a : ℝ) + b = b + a
    ring
  have e' : ((a : ℝ) + b) = w755173 a b 0 + w755173 a b 1 := rfl
  unfold w847231
  refine Submodule.sub_mem _ ?_ ?_
  · rw [mul_assoc, C_mul', e]
    exact Submodule.smul_mem _ _ (hx 1 0)
  · rw [mul_assoc, C_mul', e']
    exact Submodule.smul_mem _ _ (hx 0 1)

theorem w215322 (a b : ℕ) (f : w669257 p) : v602423 p a b (Polynomial.C f) = lo p f := by
  show Polynomial.eval₂ (lo p).toRingHom (w847231 p a b) (Polynomial.C f) = lo p f
  rw [Polynomial.eval₂_C]
  rfl

theorem w192954 {a b E : ℕ} {Q : w101355 p} (hQ : w239030 p a b E Q) :
    v602423 p a b Q ∈ w548977 p w184290 (w646443 p) (w755173 a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show Polynomial.eval₂ (lo p).toRingHom (w847231 p a b) Q ∈ _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : Q.coeff i = 0
  · rw [h0, map_zero, zero_mul]
    exact Submodule.zero_mem _
  · have hle : p * (a + b) * i ≤ E := by
      by_contra hlt
      exact h0 ((hQ i).2 (lt_of_not_ge hlt))
    have h1 := w256183 (w899699 p (hQ i).1) (w595802 (w965364 p a b) i)
    have hd : (E : ℝ) / p = ((E - p * (a + b) * i : ℕ) : ℝ) / p + i * ((a : ℝ) + b) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h1

end

theorem w183140 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro m hm
  rw [coeff_map] at hm
  exact h fun h0 => hm (by rw [h0, map_zero])

theorem w814287 {R : Type} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem w814171 (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (expand p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hmem : expand p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    rw [φ.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [expand_monomial, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, h (mem_support_iff.1 hm), smul_eq_mul])
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

private theorem w734164 (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (w861641 p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hS : (expand p φ - φ ^ p).IsWeightedHomogeneous w (p * n) := by
    have h1 := w814171 p h
    have h2 := h.pow p
    rw [smul_eq_mul] at h2
    have hmem : expand p φ - φ ^ p ∈ weightedHomogeneousSubmodule ℤ w (p * n) :=
      Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h2)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
  have hmem : w861641 p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    unfold w861641
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (hS (mem_support_iff.1 hm))
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

section
variable (p : ℕ) [Fact p.Prime]

theorem w493605 (w675157 : w474073) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (w439130.v447140.wt a b) Φ δ) :
    (w582686 p Φ).coeff 0 ∈ w548977 p w184290 (w646443 p) (w755173 a b) ((δ : ℝ) / p) := by
  rw [w675157 p Φ]
  exact w899699 p (w183140 _ hΦ)

theorem w101825 (w078650 : w138148) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : a ≤ δ) (hb : b ≤ δ)
    (hΦ : IsWeightedHomogeneous (w439130.v447140.wt a b) Φ δ) :
    (w582686 p Φ).coeff 1 ∈ w548977 p w184290 (w646443 p) (w755173 a b) (δ : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have w181837 : (w454857 p Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) δ := w183140 _ hΦ
  have w220495 : ∀ i : Fin 2, w439130.v447140.wt a b i ≤ δ →
      lo p (pderiv i (w454857 p Φ)) ^ p * X (w321856 i 1) ∈ w548977 p w184290 (w646443 p) (w755173 a b) (δ : ℝ) := by
    intro i hi
    have h := w256183 (w595802 (w899699 p (w814287 w181837 i)) p)
      (w599096 p a b i)
    have hwi : w755173 a b i = (w439130.v447140.wt a b i : ℝ) := by
      fin_cases i <;> rfl
    have hd : (δ : ℝ) = (p : ℝ) * (((δ - w439130.v447140.wt a b i : ℕ) : ℝ) / p) + w755173 a b i := by
      rw [mul_div_cancel₀ _ hp, hwi, Nat.cast_sub hi]
      ring
    rw [hd]
    exact h
  have hc : lo p (w116538 p Φ) ∈ w548977 p w184290 (w646443 p) (w755173 a b) (δ : ℝ) := by
    have h := w899699 p (w183140 (Int.castRingHom (w646443 p)) (w734164 p hΦ))
    have hd : (δ : ℝ) = ((p * δ : ℕ) : ℝ) / p := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  rw [w078650 p Φ]
  exact Submodule.add_mem _ (Submodule.add_mem _ (w220495 0 ha) (w220495 1 hb)) hc

theorem w299110 (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ∃ v : w669257 p, w988498 p a b l m Ψ = Polynomial.C (w697402 p l m Ψ ^ p) * Polynomial.X + Polynomial.C v := by
  haveI : CharP (w646443 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (w646443 p)).injective p
  haveI : CharP (w669257 p) p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) (w646443 p)) p
  refine ⟨C (algebraMap (ZMod p) (w646443 p) l) * (C (b : w646443 p) * X 1 ^ p * w116538 p Ψ) -
    C (algebraMap (ZMod p) (w646443 p) m) * (C (a : w646443 p) * X 0 ^ p * w116538 p Ψ), ?_⟩
  have hc : ∀ c : ZMod p, (C (algebraMap (ZMod p) (w646443 p) c) : w669257 p) ^ p = C (algebraMap (ZMod p) (w646443 p) c) := by
    intro c
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  have hfr : w697402 p l m Ψ ^ p = C (algebraMap (ZMod p) (w646443 p) l) * pderiv 0 (w454857 p Ψ) ^ p +
      C (algebraMap (ZMod p) (w646443 p) m) * pderiv 1 (w454857 p Ψ) ^ p := by
    unfold w697402
    rw [add_pow_char, mul_pow, mul_pow, hc, hc]
  rw [hfr]
  simp only [w988498, w603970, w989800, map_add, map_sub, map_mul, map_neg]
  ring

theorem w744804 (i : Fin 2) : w199037 p w184290 (w646443 p) (X i) = X (w321856 i 0) ^ p := by
  rw [w199037, aeval_X]
  show (w317477 p w184290 (w646443 p) i).coeff 0 ^ p ^ 1 = X (w321856 i 0) ^ p
  rw [pow_one]
  rfl

private theorem w776824 (i : Fin 2) : lo p (X i) = X (w321856 i 0) := rename_X _ _

theorem w183847 (w749965 : w213354) (w813429 : w586370) (w781970 : w326355) (w414257 : w118111)
    (w675157 : w474073) {a b δ ν T : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {Q : w101355 p} (l m : ZMod p)
    (hΦ : IsWeightedHomogeneous (w439130.v447140.wt a b) Φ δ) (hT : Q.natDegree ≤ T)
    (hr : IsRelPrime (w697402 p l m Φ) (w454857 p Φ)) (hI : w166059 p a b (w454857 p Φ) (w988498 p a b l m Φ) (p * ν) Q) :
    ∃ A' : ℕ → v129527 (w646443 p) w184290, lo p ((w697402 p l m Φ ^ p) ^ T) * v602423 p a b Q =
      ∑ j ∈ Finset.range (ν + 1), ((w582686 p Φ).coeff 0 ^ p) ^ (ν - j) * (w582686 p Φ).coeff 1 ^ j * A' j := by
  obtain ⟨v, w573381⟩ := w299110 p a b l m Φ
  rw [w573381] at hI
  obtain ⟨c, hc, -⟩ := w749965 p a b 0 T 0 (w697402 p l m Φ ^ p) v Q hT
  have w157548 := w813429 p a b (p * ν) T (w454857 p Φ) (w697402 p l m Φ ^ p) v c Q (hr.pow_left) hI hT hc
  have hex : ∀ j, ∃ e : w669257 p, j ≤ T → c j = w454857 p Φ ^ (p * ν - p * j) * e := by
    intro j
    by_cases hj : j ≤ T
    · obtain ⟨e, he⟩ := w157548 j hj
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using hex
  obtain ⟨hX, hY⟩ := w414257 p a b δ Φ hΦ
  have hom : v602423 p a b (Polynomial.C (w697402 p l m Φ ^ p) * Polynomial.X + Polynomial.C v) =
      (C (algebraMap (ZMod p) (w646443 p) l) * C (b : w646443 p) * X (w321856 1 0) ^ p -
          C (algebraMap (ZMod p) (w646443 p) m) * C (a : w646443 p) * X (w321856 0 0) ^ p) * (w582686 p Φ).coeff 1 +
        (C (algebraMap (ZMod p) (w646443 p) m) * C (δ : w646443 p) * X (w321856 0 1) -
          C (algebraMap (ZMod p) (w646443 p) l) * C (δ : w646443 p) * X (w321856 1 1)) * (w582686 p Φ).coeff 0 ^ p := by
    rw [← w573381, w988498, map_sub, map_mul, map_mul, hX, hY, w215322, w215322]
    simp only [lo, rename_C]
    ring
  obtain ⟨A', hA'⟩ := w781970 (v129527 (w646443 p) w184290) ((w582686 p Φ).coeff 0 ^ p) ((w582686 p Φ).coeff 1)
    (C (algebraMap (ZMod p) (w646443 p) l) * C (b : w646443 p) * X (w321856 1 0) ^ p -
      C (algebraMap (ZMod p) (w646443 p) m) * C (a : w646443 p) * X (w321856 0 0) ^ p)
    (C (algebraMap (ZMod p) (w646443 p) m) * C (δ : w646443 p) * X (w321856 0 1) -
      C (algebraMap (ZMod p) (w646443 p) l) * C (δ : w646443 p) * X (w321856 1 1)) ν T (fun j => lo p (e j))
  refine ⟨A', ?_⟩
  rw [← hA', ← w215322 p a b ((w697402 p l m Φ ^ p) ^ T), ← map_mul (v602423 p a b), hc, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have w415066 : j ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcj : lo p (c j) = ((w582686 p Φ).coeff 0 ^ p) ^ (ν - j) * lo p (e j) := by
    rw [he j w415066, map_mul, map_pow, ← w675157 p Φ, ← pow_mul, mul_tsub]
  rw [map_mul, map_pow, w215322, hom, hcj]

end

theorem w675018 (w908270 : w366460) (w749965 : w213354) (w813429 : w586370) (w781970 : w326355) (w023576 : w946769) (w510072 : w372629) (w414257 : w118111) (w675157 : w474073) (w078650 : w138148) (w186021 : w517786) (w346491 : w878540) (w831037 : w833813) : w290315 := by
  intro p _ a b δ ν E T Φ Q hΦ w926297 hν w785927 hT w789912 hiso hind i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have w697374 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have ha := hΦ.pos
  have hab := hΦ.le
  have w619423 := hΦ.w641148
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, hw₁, hw₂, hr₁, hd₁, hG₁, hr₂, hd₂, hG₂, hr₁₂⟩ :=
    w510072 p a b δ Φ hΦ w926297 w697374
  obtain ⟨A₁, h₁⟩ := w183847 p w749965 w813429 w781970 w414257 w675157 l₁ m₁ hΦ.iso hT hr₁ (hind l₁ m₁ hr₁ hd₁)
  obtain ⟨A₂, h₂⟩ := w183847 p w749965 w813429 w781970 w414257 w675157 l₂ m₂ hΦ.iso hT hr₂ (hind l₂ m₂ hr₂ hd₂)
  have hwi : 1 ≤ w439130.v447140.wt a b i := by
    fin_cases i
    · show 1 ≤ a
      omega
    · show 1 ≤ b
      omega
  have hf₁ := (hG₁.pow p).pow T
  have hf₂ := (hG₂.pow p).pow T
  have hlt : T • p • w₁ + T • p • w₂ < w439130.v447140.wt a b i * (p * (2 * δ * T)) + a + b := by
    simp only [smul_eq_mul]
    have e1 : T * (p * w₁) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₁.le)
    have e2 : T * (p * w₂) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₂.le)
    have w694113 : p * (2 * δ * T) ≤ w439130.v447140.wt a b i * (p * (2 * δ * T)) := Nat.le_mul_of_pos_left _ hwi
    have w033666 : p * (2 * δ * T) = T * (p * δ) + T * (p * δ) := by ring
    omega
  obtain ⟨A, B, hAB⟩ := w023576 p a b _ _ (p * (2 * δ * T)) _ _ i ha (by omega) hΦ.w073250 hf₁ hf₂
    hr₁₂.pow_left.pow_left.pow_right.pow_right hlt
  have hF : w199037 p w184290 (w646443 p) (X i) ^ (2 * δ * T) * v602423 p a b Q = ∑ j ∈ Finset.range (ν + 1),
      ((w582686 p Φ).coeff 0 ^ (p * (ν - j)) * (w582686 p Φ).coeff 1 ^ j) * (lo p A * A₁ j + lo p B * A₂ j) := by
    rw [w744804, ← pow_mul, ← w776824 p i, ← map_pow, hAB, map_add, map_mul, map_mul, add_mul, mul_assoc,
      mul_assoc, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
    ring
  have w120671 := w493605 p w675157 hΦ.iso
  have w133111 := w101825 p w078650 (by omega : a ≤ δ) (by omega : b ≤ δ) hΦ.iso
  have w995398 : w199037 p w184290 (w646443 p) (X i) ^ (2 * δ * T) * v602423 p a b Q ∈
      w548977 p w184290 (w646443 p) (w755173 a b) (((2 * δ * T : ℕ) : ℝ) * w755173 a b i + (E : ℝ) / p) := by
    refine w256183 ?_ (w192954 p hiso)
    rw [w744804, ← pow_mul]
    have h := w279411 p a b i (p * (2 * δ * T))
    have hd : ((2 * δ * T : ℕ) : ℝ) * w755173 a b i = ((p * (2 * δ * T) : ℕ) : ℝ) * (w755173 a b i / p) := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  have hG : ∀ j, (w582686 p Φ).coeff 0 ^ (p * (ν - j)) * (w582686 p Φ).coeff 1 ^ j ∈
      w548977 p w184290 (w646443 p) (w755173 a b) (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) :=
    fun j => w256183 (w595802 w120671 _) (w595802 w133111 _)
  obtain ⟨A', w326521, hA'⟩ := w186021 p (w755173 a b) ν _
    (fun j => (w582686 p Φ).coeff 0 ^ (p * (ν - j)) * (w582686 p Φ).coeff 1 ^ j)
    (fun j => lo p A * A₁ j + lo p B * A₂ j) (((2 * δ * T : ℕ) : ℝ) * w755173 a b i + (E : ℝ) / p)
    (fun j => ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) w995398 hG hF
  refine ⟨2 * δ * T, A', w789912, fun j => ?_, hA'⟩
  refine w360855.w333856 (fun _ => le_rfl) ?_ (w326521 j)
  show ((2 * δ * T : ℕ) : ℝ) * w755173 a b i + (E : ℝ) / p - (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) ≤
    (E : ℝ) / p + w755173 a b i * ((2 * δ * T : ℕ) : ℝ) - δ * ν
  have h1 : ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) = ((ν - j : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul]
    field_simp
    try ring
  have h2 : (ν : ℝ) ≤ ((ν - j : ℕ) : ℝ) + j := by exact_mod_cast (by omega : ν ≤ ν - j + j)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
  rw [h1]
  nlinarith [h4]

end w439130.v447140.w851393
