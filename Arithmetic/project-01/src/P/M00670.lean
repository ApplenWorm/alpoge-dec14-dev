module
public import P.M12944

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial

namespace w034838

variable {Ω : Type} [Field Ω] {c : ℕ}

def w818946 (ρ : Fin c → Ω) (α : Fin c →₀ ℕ) : Ω := ∑ j, (α j : Ω) * ρ j

lemma w406458 (ρ : Fin c → Ω) (a b : Fin c →₀ ℕ) :
    w818946 ρ (a + b) = w818946 ρ a + w818946 ρ b := by
  simp [w818946, add_mul, Finset.sum_add_distrib]

lemma w452299 (ρ : Fin c → Ω) (j : Fin c) : w818946 ρ (Finsupp.single j 1) = ρ j := by
  simp [w818946, Finsupp.single_apply]

lemma w502403 (ρ : Fin c → Ω) : w818946 ρ 0 = 0 := by simp [w818946]

def v224228 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    MvPolynomial (Fin c) Ω →+ MvPolynomial (Fin c) Ω :=
  (Finsupp.liftAddHom fun α =>
    (monomial α).toAddMonoidHom.comp
      (D.toLinearMap.toAddMonoidHom + AddMonoidHom.mulLeft (w818946 ρ α))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

lemma w759806 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (α : Fin c →₀ ℕ)
    (x : Ω) :
    v224228 D ρ (monomial α x) = monomial α (D x + w818946 ρ α * x) := by
  simp [v224228, MvPolynomial.monomial]

lemma w625928 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (x : Ω) :
    v224228 D ρ (C x) = C (D x) := by
  rw [C_apply, w759806, w502403, zero_mul, add_zero, ← C_apply]

lemma w590398 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    v224228 D ρ (1 : MvPolynomial (Fin c) Ω) = 0 := by
  rw [← C_1, C_apply, w759806, Derivation.map_one_eq_zero, w502403]
  simp

lemma w982674 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f g : MvPolynomial (Fin c) Ω) :
    v224228 D ρ (f * g) = f * v224228 D ρ g + g * v224228 D ρ f := by
  refine MvPolynomial.induction_on' f (fun a x => ?_) (fun p q hp hq => ?_)
  · refine MvPolynomial.induction_on' g (fun b y => ?_) (fun p q hp hq => ?_)
    · rw [monomial_mul_monomial, w759806, w759806, w759806,
        monomial_mul_monomial, monomial_mul_monomial,
        add_comm b a, ← map_add, w406458, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      congr 1
      ring
    · rw [mul_add, map_add, hp, hq, map_add]
      ring
  · rw [add_mul, map_add, hp, hq, map_add]
    ring

lemma w281993 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) {ι : Type}
    [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial (Fin c) Ω) :
    v224228 D ρ (∏ l ∈ s, f l) = ∑ l ∈ s, v224228 D ρ (f l) * ∏ k ∈ s.erase l, f k := by
  induction s using Finset.induction_on with
  | empty => simp [w590398]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, w982674, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hla : l ≠ a := fun h => ha (h ▸ hl)
      rw [Finset.erase_insert_of_ne hla.symm,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

lemma w049359 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) : (v224228 D ρ f).coeff α = D (f.coeff α) + w818946 ρ α * f.coeff α := by
  classical
  refine MvPolynomial.induction_on' f (fun b x => ?_) (fun p q hp hq => ?_)
  · rw [w759806, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  · simp [hp, hq]
    ring

def w651751 {R : Type} [CommRing R] (b₀ : R) (b : Fin c → R) : MvPolynomial (Fin c) R :=
  C b₀ + ∑ j, C (b j) * X j

lemma w049934 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b₀ : R)
    (b : Fin c → R) :
    map f (w651751 b₀ b) = w651751 (f b₀) (fun j => f (b j)) := by
  simp [w651751]

lemma w571693 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (b₀ : Ω)
    (b : Fin c → Ω) :
    v224228 D ρ (w651751 b₀ b) = w651751 (D b₀) (fun j => D (b j) + ρ j * b j) := by
  simp only [w651751, map_add, map_sum, C_mul_X_eq_monomial, w759806, w452299, w625928]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, C_mul_X_eq_monomial, C_mul_X_eq_monomial]

lemma w011815 (b₀ e₀ w554061 t : Ω) (b e b' : Fin c → Ω) :
    w651751 b₀ b + C t * w651751 e₀ e - w651751 w554061 b' =
      w651751 (b₀ + t * e₀ - w554061) (fun j => b j + t * e j - b' j) := by
  simp only [w651751, map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_add, mul_assoc]
  ring


section Valued

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

lemma w986015 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b := by gcongr
    _ = O.valuation b := one_mul _
    _ < 1 := hb

lemma w881959 (x : O) :
    O.valuation (x : Ω) < 1 ↔ IsLocalRing.residue O x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

variable {O} {N : ℕ} (𝒲 : v413650 O N)

open Classical in
def w545476 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : v413650 O N) (y : Ω) : O :=
  if h : 𝒲.ch y ∈ O then ⟨𝒲.ch y, h⟩ else 0

lemma w660819 {y : Ω} (hy : y ∈ 𝒲.H) : (w545476 𝒲 y : Ω) = 𝒲.ch y := by
  unfold w545476
  split_ifs with h
  · rfl
  · exact absurd (𝒲.integral y hy) h

def w143361 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : v413650 O N) (y : Ω) :
    IsLocalRing.ResidueField O :=
  IsLocalRing.residue O (w545476 𝒲 y)

lemma w960875 {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 := fun h => 𝒲.ne_zero (h ▸ hy)

lemma w656191 {y : Ω} (hy : O.valuation y = 1) : y ∈ 𝒲.H ∧ w143361 𝒲 y = 0 := by
  obtain ⟨hH, hs⟩ := 𝒲.unit y hy
  refine ⟨hH, (w881959 O _).1 ?_⟩
  rwa [w660819 𝒲 hH]

lemma w787001 {y y' : Ω} (hy : y ∈ 𝒲.H) (hy' : y' ∈ 𝒲.H) :
    y * y' ∈ 𝒲.H ∧ w143361 𝒲 (y * y') = w143361 𝒲 y + w143361 𝒲 y' := by
  obtain ⟨hm, hs⟩ := 𝒲.mul y hy y' hy'
  refine ⟨hm, ?_⟩
  have h0 : IsLocalRing.residue O (w545476 𝒲 (y * y') - w545476 𝒲 y - w545476 𝒲 y') = 0 := by
    refine (w881959 O _).1 ?_
    simpa [w660819 𝒲 hm, w660819 𝒲 hy, w660819 𝒲 hy'] using hs
  simp only [map_sub] at h0
  unfold w143361
  linear_combination h0

lemma one_mem' : (1 : Ω) ∈ 𝒲.H ∧ w143361 𝒲 1 = 0 := w656191 𝒲 (map_one _)

lemma w018347 : (-1 : Ω) ∈ 𝒲.H ∧ w143361 𝒲 (-1) = 0 :=
  w656191 𝒲 (by rw [Valuation.map_neg, map_one])

lemma w369519 {y : Ω} (hy : y ∈ 𝒲.H) : y⁻¹ ∈ 𝒲.H ∧ w143361 𝒲 y⁻¹ = -w143361 𝒲 y := by
  have hi := 𝒲.inv y hy
  refine ⟨hi, ?_⟩
  have h := (w787001 𝒲 hy hi).2
  rw [mul_inv_cancel₀ (w960875 𝒲 hy), (one_mem' 𝒲).2] at h
  linear_combination -h

lemma w547862 {y : Ω} (hy : y ∈ 𝒲.H) (k : ℕ) :
    y ^ k ∈ 𝒲.H ∧ w143361 𝒲 (y ^ k) = k * w143361 𝒲 y := by
  induction k with
  | zero => simpa using one_mem' 𝒲
  | succ k ih =>
    obtain ⟨hm, he⟩ := w787001 𝒲 ih.1 hy
    rw [pow_succ]
    refine ⟨hm, ?_⟩
    rw [he, ih.2]
    push_cast
    ring

lemma w374372 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ 𝒲.H) :
    (∏ i ∈ s, f i) ∈ 𝒲.H ∧ w143361 𝒲 (∏ i ∈ s, f i) = ∑ i ∈ s, w143361 𝒲 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem' 𝒲
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hm, he⟩ := w787001 𝒲 (hf a (Finset.mem_insert_self a s)) ih'.1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨hm, by rw [he, ih'.2]⟩

lemma w739662 {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) : O.valuation (b * 𝒲.ch b) < 1 := by
  have hle := (O.valuation_le_one_iff b).2 hb
  rcases hle.lt_or_eq with hlt | heq
  · rw [mul_comm]
    exact w986015 O ((O.valuation_le_one_iff _).2 (𝒲.integral b hH)) hlt
  · exact w986015 O hle (𝒲.unit b heq).2

lemma w300224 {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) (T : O)
    (hT : IsLocalRing.residue O T = w143361 𝒲 b) : O.valuation (b * T) < 1 := by
  have h1 : O.valuation ((T : Ω) - 𝒲.ch b) < 1 := by
    rw [← w660819 𝒲 hH]
    refine (w881959 O (T - w545476 𝒲 b)).2 ?_
    rw [map_sub, hT, w143361, sub_self]
  have h2 : b * T = b * ((T : Ω) - 𝒲.ch b) + b * 𝒲.ch b := by ring
  rw [h2]
  exact Valuation.map_add_lt _ (w986015 O ((O.valuation_le_one_iff b).2 hb) h1)
    (w739662 𝒲 hb hH)

end Valued

section w934631

variable {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω)

lemma w001718 {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma w425071 {x : Ω} (hx : x ≠ 0) : D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

lemma w372639 {x : Ω} (hx : x ≠ 0) (k : ℕ) : D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, w001718 D (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

lemma w200656 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      w001718 D (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih']

end w934631

section w507421

variable {K : Type} [Field K] {c : ℕ}

lemma w050306 (y : Fin c → K) (b₀ : K) (b : Fin c → K) :
    aeval y (w651751 b₀ b) = b₀ + ∑ j, b j * y j := by
  simp [w651751]

lemma w842210 {ι : Type} (s : Finset ι) (a : ι → Fin c → K) :
    ∑ l ∈ s, w651751 0 (a l) = w651751 0 (fun j => ∑ l ∈ s, a l j) := by
  simp only [w651751, map_zero, zero_add, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

def w691568 (κ : Fin c → K) (j₀ : Fin c) (j : Fin c) : MvPolynomial (Fin c) K :=
  if j = j₀ then C (-(κ j₀)⁻¹) * (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') else X j

lemma w897636 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) :
    aeval (w691568 κ j₀) (w651751 1 κ) = 0 := by
  rw [w651751, map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hs : ∑ j ∈ Finset.univ.erase j₀, aeval (w691568 κ j₀) (C (κ j) * X j) =
      ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j' := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [w691568, Finset.ne_of_mem_erase hj]
  rw [hs]
  have hC : C (κ j₀) * C (-(κ j₀)⁻¹) = (-1 : MvPolynomial (Fin c) K) := by
    rw [← map_mul, mul_neg, mul_inv_cancel₀ hκ, map_neg, map_one]
  simp only [w691568, ↓reduceIte, map_mul, aeval_C, aeval_X, algebraMap_eq, map_one]
  linear_combination (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') * hC

lemma w083843 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) (b₀ : K)
    (b : Fin c → K) (h : aeval (w691568 κ j₀) (w651751 b₀ b) = 0) : ∀ j, b j = b₀ * κ j := by
  classical
  have hx : ∀ x : Fin c → K,
      b₀ + b j₀ * (-(κ j₀)⁻¹ * (1 + ∑ j' ∈ Finset.univ.erase j₀, κ j' * x j'))
      + ∑ j ∈ Finset.univ.erase j₀, b j * x j = 0 := by
    intro x
    have h1 := congrArg (aeval x) h
    rw [← AlgHom.comp_apply, comp_aeval, w050306, map_zero] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h1
    have hs : ∑ j ∈ Finset.univ.erase j₀, b j * aeval x (w691568 κ j₀ j) =
        ∑ j ∈ Finset.univ.erase j₀, b j * x j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [w691568, Finset.ne_of_mem_erase hj]
    rw [hs] at h1
    simpa [w691568, ← add_assoc] using h1
  have h0 := hx 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
  have hb₀ : b j₀ = b₀ * κ j₀ := by
    field_simp at h0
    linear_combination -h0
  intro j
  by_cases hj : j = j₀
  · subst hj; exact hb₀
  have h1 := hx (Pi.single j 1)
  have hs1 : ∑ j' ∈ Finset.univ.erase j₀, κ j' * (Pi.single j (1 : K) : Fin c → K) j' = κ j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  have w344415 : ∑ j' ∈ Finset.univ.erase j₀, b j' * (Pi.single j (1 : K) : Fin c → K) j' = b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  rw [hs1, w344415, hb₀] at h1
  field_simp at h1
  linear_combination h1

lemma w176919 {n : ℕ} (L : Fin n → MvPolynomial (Fin c) K) (a : Fin n → Fin c → K)
    (S : Finset (Fin n)) (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0)
    (hS : ∀ l ∈ S, L l = w651751 1 κ)
    (hT : ∀ l ∉ S, ∃ b₀ b, L l = w651751 b₀ b ∧ ¬ ∀ j, b j = b₀ * κ j)
    (hsum : ∑ l, w651751 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = 0) :
    ∑ l ∈ S, a l j₀ = 0 := by
  classical
  have w836084 : w651751 1 κ ≠ 0 := fun h => by
    have := congrArg (aeval (0 : Fin c → K)) h
    rw [w050306, map_zero] at this
    simp at this
  have w692752 : ∀ l ∉ S, aeval (w691568 κ j₀) (L l) ≠ 0 := by
    intro l hl h
    obtain ⟨b₀, b, hL, hb⟩ := hT l hl
    rw [hL] at h
    exact hb (w083843 κ j₀ hκ b₀ b h)
  have w420806 : ∀ l ∉ S, L l ≠ 0 := fun l hl h => w692752 l hl (by rw [h, map_zero])
  set m := S.card
  have w728137 : ∏ k, L k = w651751 1 κ ^ m * ∏ k ∈ Sᶜ, L k := by
    rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl hS, Finset.prod_const]
  rcases S.eq_empty_or_nonempty with hS0 | w713276
  · simp [hS0]
  have w462571 : w651751 1 κ ^ m = w651751 1 κ ^ (m - 1) * w651751 1 κ := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 w713276)]
  have w022884 : ∀ l ∈ S,
      ∏ k ∈ Finset.univ.erase l, L k = w651751 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k := by
    intro l hl
    apply mul_right_cancel₀ w836084
    have h1 : (∏ k ∈ Finset.univ.erase l, L k) * L l = ∏ k, L k :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ l)
    rw [hS l hl, w728137, w462571] at h1
    rw [h1]
    ring
  have w434331 : ∀ l ∈ Sᶜ,
      ∏ k ∈ Finset.univ.erase l, L k = w651751 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k := by
    intro l hl
    apply mul_right_cancel₀ (w420806 l (Finset.mem_compl.1 hl))
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ l), w728137, mul_assoc,
      Finset.prod_erase_mul _ _ hl]
  have hsplit : ∑ l, w651751 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = w651751 1 κ ^ (m - 1) *
      (w651751 0 (fun j => ∑ l ∈ S, a l j) * ∏ k ∈ Sᶜ, L k +
        w651751 1 κ * ∑ l ∈ Sᶜ, w651751 0 (a l) * ∏ k ∈ Sᶜ.erase l, L k) := by
    have e1 : ∑ l ∈ S, w651751 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ S, w651751 0 (a l) * (w651751 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [w022884 l hl]
    have e2 : ∑ l ∈ Sᶜ, w651751 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ Sᶜ, w651751 0 (a l) * (w651751 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [w434331 l hl]
    rw [← Finset.sum_add_sum_compl S, e1, e2, ← w842210, mul_add, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by rw [w462571]; ring
  rw [hsplit] at hsum
  have h2 := (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ w836084)
  have h3 := congrArg (aeval (w691568 κ j₀)) h2
  rw [map_add, map_mul, map_mul, w897636 κ j₀ hκ, zero_mul, add_zero, map_zero] at h3
  have hR : aeval (w691568 κ j₀) (∏ k ∈ Sᶜ, L k) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l hl => w692752 l (Finset.mem_compl.1 hl)
  have h4 := (mul_eq_zero.1 h3).resolve_right hR
  simpa using w083843 κ j₀ hκ 0 _ h4 j₀

end w507421

end w034838

end w439130.V.w121505
