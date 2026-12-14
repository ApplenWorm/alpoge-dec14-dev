module
public import P.M36938
public import P.M52658
public import P.M04883
public import P.M24649
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669

open MvPolynomial Matrix Complex w439130.V.w618655

variable {g : ℕ}

private theorem w253087 {M : ℕ} (hM : 0 < M) (m : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * m / M) = exp (2 * Real.pi * I / M) ^ n := by
  have hk : (((m % M).toNat : ℕ) : ℤ) = m % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm : ((m : ℤ) : ℂ) = (((m % M).toNat : ℕ) : ℂ) + M * ((m / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv m M
    rw [← hk] at h
    exact_mod_cast h.symm
  have w406952 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 2 * (Real.pi : ℂ) * I * m / M =
      ((m % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((m / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hm]
    field_simp
  refine ⟨(m % M).toNat, ?_⟩
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def w510389 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem w129641 (k m : Fin 4) : w770130 k m = 1 / 2 - (w510389 k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [w770130, w510389]

private theorem w527591 {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (w510389 k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (w510389 k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

private theorem w144539 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → w935068 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ (α β : Fin g → Fin 2) (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
        (z : Fin 4 → Fin g → ℂ),
        (2 : ℂ) ^ g * w122150 (fun i j => (a i j : ℝ) / M) β *
            w247581 S τ (w682693 (fun i j => (a i j : ℝ) / M) α)
              (w030128 (fun i j => z i j + (b i j : ℂ) / M) β) =
          l α β * ∏ k, w970752 (S k) M τ (fun j => ∑ i, (w770130 k i : ℂ) * z i j) (q α β k) := by
  obtain ⟨H, hH⟩ := h2
  have w152520 : H ≠ 0 := by
    rintro rfl
    omega
  have ha' : ∀ j, ∃ r, ∑ i, a i j = r + r := ha
  have hb' : ∀ j, ∃ r, ∑ i, b i j = r + r := hb
  choose w537118 hsa using ha'
  choose w582664 w718680 using hb'
  obtain ⟨a', ha'⟩ : ∃ a' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ α k j,
      a' α k j = w537118 j - ∑ m, w510389 k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = w582664 j - ∑ m, w510389 k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  have w418967 : ∀ (α β : Fin g → Fin 2) (k : Fin 4), ∃ (c : w935068 g M) (n : ℕ),
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ),
        w909634 s τ (fun j => (a' α k j : ℝ) / M) (fun j => w j + (b' β k j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ n * w970752 s M τ w c := fun α β k => by
    obtain ⟨c, n, -, h⟩ := w993475 hM (a' α k) (b' β k)
    exact ⟨c, n, h⟩
  choose q n hq using w418967
  have hMr : (M : ℝ) = 2 * H := by exact_mod_cast hH
  have w406952 : (M : ℂ) = 2 * H := by exact_mod_cast hH
  have w091241 : (H : ℝ) ≠ 0 := by exact_mod_cast w152520
  have w069535 : (H : ℂ) ≠ 0 := by exact_mod_cast w152520
  have hshift : ∀ α, w682693 (fun i j => (a i j : ℝ) / M) α = fun k j => (a' α k j : ℝ) / M := by
    intro α
    funext k j
    have h := w527591 k w770130 w129641 w091241 hMr (fun m => (a m j : ℝ)) (w537118 j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [w682693]
    rw [h, ha']
    push_cast
    ring
  have w379370 : ∀ (z : Fin 4 → Fin g → ℂ) β, w030128 (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (w770130 k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (w770130 k m : ℂ) = 1 / 2 - (w510389 k m : ℂ) := fun k m => by
      rw [w129641]
      push_cast
      ring
    have h := w527591 k (fun k m => (w770130 k m : ℂ)) ht w069535 w406952 (fun m => (b m j : ℂ)) (w582664 j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast w718680 j)
    simp only [w030128, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · obtain ⟨m, hm⟩ := w253087 hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j)
    refine ⟨m + ∑ k, n α β k, ?_⟩
    dsimp only
    rw [pow_add, ← hm, Finset.prod_pow_eq_pow_sum]
    congr 2
    push_cast
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
  have w728137 : ∏ k, w909634 (S k) τ (fun j => (a' α k j : ℝ) / M)
      (fun j => (∑ i, (w770130 k i : ℂ) * z i j) + (b' β k j : ℂ) / M) =
      (∏ k, exp (2 * Real.pi * I / M) ^ n α β k) *
        ∏ k, w970752 (S k) M τ (fun j => ∑ i, (w770130 k i : ℂ) * z i j) (q α β k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hq α β k _ _ _
  rw [hshift, w379370]
  simp only [w247581, w122150]
  rw [w728137, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  ring

private theorem w255978 (ε n : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hn : Even (∑ i, n i)) :
    Even (∑ i, ε i * n i) := by
  have e : ∑ i, ε i * n i = ∑ i, n i - ∑ i, (1 - ε i) * n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : ∀ i, Even ((1 - ε i) * n i) := fun i => by
    rcases hε i with h | h
    · simp [h]
    · exact ⟨n i, by rw [h]; ring⟩
  have h4 : Even (∑ i, (1 - ε i) * n i) := by
    rw [Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  rw [e]
  exact hn.sub h4

private theorem w586508 {M : ℕ} {a b c d : w935068 g M} (h : w974279 a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → w935068 g M) i).1 j : ℕ) : ℤ)) := by
  have := (h j).1.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem w200886 {M : ℕ} {a b c d : w935068 g M} (h : w974279 a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → w935068 g M) i).2 j : ℕ) : ℤ)) := by
  have := (h j).2.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem w078322 {M : ℕ} (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : w935068 g M) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (z : Fin g → ℂ) :
    w909634 s τ (fun j => ((ε * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun j => z j + ((ε * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      (ε : ℂ) ^ s.card * w970752 s M τ ((ε : ℂ) • z) c := by
  rcases hε with rfl | rfl
  · simp [w970752]
  · have e1 : (fun j => ((-1 * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) = -fun j => ((c.1 j : ℕ) : ℝ) / M := by
      funext j
      simp only [Pi.neg_apply]
      push_cast
      ring
    have e2 : (fun j => z j + ((-1 * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
        -fun j => (((-1 : ℤ) : ℂ) • z) j + ((c.2 j : ℕ) : ℂ) / M := by
      funext j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e1, e2, w841944, w970752, Int.cast_neg, Int.cast_one]

private theorem w522740 {M : ℕ} (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (χ : Fin 4 → w935068 g M) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : Fin 4 → Fin g → ℂ) :
    w247581 S τ (fun i j => ((ε i * (((χ i).1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((ε i * (((χ i).2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      ∏ i, (ε i : ℂ) ^ (S i).card * w970752 (S i) M τ ((ε i : ℂ) • z i) (χ i) :=
  Finset.prod_congr rfl fun i _ => w078322 (S i) τ (χ i) (ε i) (hε i) (z i)

private theorem w355921 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (χ : Fin 4 → w935068 g M)
    (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ₁ : ∀ t, Even (∑ i, (((χ i).1 t : ℕ) : ℤ)))
    (hχ₂ : ∀ t, Even (∑ i, (((χ i).2 t : ℕ) : ℤ))) :
    ∃ (q : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → w935068 g M)
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, ∃ m : ℕ, l p = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z : Fin 4 → Fin g → ℂ,
        (2 : ℂ) ^ g * ∏ i, w970752 0 M τ ((ε i : ℂ) • z i) (χ i) =
            ∑ p, l p * ∏ k, w970752 0 M τ (fun t => ∑ r, (w770130 k r : ℂ) * z r t) (q p k) ∧
          ∀ (i i' : Fin 4) (j j' : Fin g),
            (2 : ℂ) ^ g * ∏ m, (ε m : ℂ) ^ ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m).card *
                w970752 ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  ((ε m : ℂ) • z m) (χ m) =
              ∑ p, l p * ∑ k, ∑ k', (w770130 i k : ℂ) * (w770130 i' k' : ℂ) *
                ∏ m, w970752 ((Pi.single k {j} + Pi.single k' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  (fun t => ∑ r, (w770130 m r : ℂ) * z r t) (q p m) := by
  obtain ⟨q, l, hl, h⟩ := w144539 hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
    (fun i t => ε i * (((χ i).2 t : ℕ) : ℤ)) (fun t => w255978 ε _ hε (hχ₁ t))
    (fun t => w255978 ε _ hε (hχ₂ t))
  refine ⟨fun p => q p.1 p.2, fun p => l p.1 p.2, fun p => hl _ _, fun τ hτ z => ⟨?_, fun i i' j j' => ?_⟩⟩
  · have e := w522740 0 τ χ ε hε z
    simp only [Pi.zero_apply, Multiset.card_zero, pow_zero, one_mul] at e
    rw [← e, w973765 hτ, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, h α β 0 τ z]
    rfl
  · rw [← w522740 _ τ χ ε hε z, w929626 hτ, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e := h α β (Pi.single k {j} + Pi.single k' {j'}) τ z
    linear_combination (w770130 i k : ℂ) * (w770130 i' k' : ℂ) * e

private theorem w108435 (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (w770130 i k : ℂ) * (w770130 i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, w770130]
  ring


private theorem w667221 {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem w083184 {ι : Type*} [Fintype ι] (f : Fin 4 → Fin 4 → ι → ℂ) :
    ∑ i, ∑ i', ∑ p, f i i' p = ∑ p, ∑ i, ∑ i', f i i' p :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private def w388299 (e : Fin 2 × Fin 2) : Fin 4 → ℤ := ![(-1) ^ (e.1 : ℕ), (-1) ^ (e.2 : ℕ), 1, 1]

private theorem w998170 (e : Fin 2 × Fin 2) (i : Fin 4) : w388299 e i = 1 ∨ w388299 e i = -1 := by
  fin_cases i <;> simp [w388299, neg_one_pow_eq_or]

private theorem w311830 (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) :
    ∑ e, ((w388299 e 0 * w388299 e 1 : ℤ) : ℂ) * ∑ i, ∑ i', ∏ m,
        ((w388299 e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m =
      4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_four, w388299,
    w667221, Pi.add_apply]
  simp +decide only [Pi.single_apply, add_zero, zero_add, Multiset.card_zero,
    Multiset.card_singleton, Multiset.card_add, Fin.val_zero, Fin.val_one, ↓reduceIte]
  ring

private theorem w252670 (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) (C : ℂ) :
    ∑ e, ((w388299 e 0 * w388299 e 1 : ℤ) : ℂ) * (C * ∑ i, ∑ i', ∏ m,
        ((w388299 e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m) =
      C * (4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3)) := by
  rw [← w311830, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

private theorem w458586 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    {a b c d : w935068 g M} (h : w974279 a b c d) :
    ∃ (q : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) →
        w935068 g M × w935068 g M × w935068 g M × w935068 g M)
      (u : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℤ)
      (n : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℕ),
      (∀ p, u p = 1 ∨ u p = -1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * w970752 0 M τ 0 (q p).1 *
          w970752 0 M τ 0 (q p).2.1 * w970752 0 M τ 0 (q p).2.2.1 * w970752 0 M τ 0 (q p).2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * w970752 0 M τ 0 c * w970752 0 M τ 0 d *
            (w970752 {j} M τ 0 a * w970752 {k} M τ 0 b + w970752 {k} M τ 0 a * w970752 {j} M τ 0 b) =
          ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * w970752 0 M τ 0 (q p).1 *
            w970752 0 M τ 0 (q p).2.1 * w970752 0 M τ 0 (q p).2.2.1 *
            w970752 {j, k} M τ 0 (q p).2.2.2 := by
  classical
  choose q l hl H using fun e => w355921 hM h2 ![a, b, c, d] (w388299 e) (w998170 e)
    (w586508 h) (w200886 h)
  choose n hn using hl
  have hu : ∀ p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2),
      w388299 p.1 0 * w388299 p.1 1 = 1 ∨ w388299 p.1 0 * w388299 p.1 1 = -1 := fun p => by
    rcases w998170 p.1 0 with h0 | h0 <;> rcases w998170 p.1 1 with h1 | h1 <;> simp [h0, h1]
  refine ⟨fun p => (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0),
    fun p => w388299 p.1 0 * w388299 p.1 1, fun p => n p.1 p.2, hu, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((w388299 e 0 * w388299 e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      w667221] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, w388299]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((w388299 e 0 * w388299 e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [w083184 (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, w108435,
      Pi.zero_apply, smul_zero, mul_zero, Finset.sum_const_zero, hz] at key
    rw [w252670 (fun s m => w970752 s M τ 0 (![a, b, c, d] m))] at key
    simp only [w667221] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

private theorem w012128 {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : s ≤ t) (hP : v992012 s P) :
    v992012 t P :=
  (w951798 σ σ s t P 0).1 h hP

private theorem w549633 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := w951798 σ σ 0 0 0 0
  exact h i

private theorem w034872 {σ : Type} {m : ℤ} (hm : m.natAbs ≤ 1) : v992012 0 (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := w951798 σ σ 0 0 0 0
  exact h m (by simpa using hm)

private theorem w594796 {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 s P) (hQ : v992012 t Q) :
    v992012 (s + t) (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := w951798 σ σ s t P Q
  exact h hP hQ

private theorem w927796 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 s P) (k : ℕ) :
    v992012 (k * s) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := w951798 σ σ s s P P
  exact h hP k

private theorem w156700 {σ ι : Type} {s : ℕ} (S : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ S, v992012 s (f i)) : v992012 (s + S.card) (∑ i ∈ S, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ ι s s 0 0
  exact (h S f hf).1

private theorem w984129 {M : ℕ} (a : w935068 g M) (e e' : w246527 g M) :
    w974279 e.1 e'.1 a a := fun j =>
  ⟨by rw [add_assoc]; exact ((e.2 j).1.add (e'.2 j).1).add ⟨_, rfl⟩,
    by rw [add_assoc]; exact ((e.2 j).2.add (e'.2 j).2).add ⟨_, rfl⟩⟩

private theorem w155705 {M : ℕ} (hM : 0 < M) (m : ℕ) :
    exp (2 * Real.pi * I / M) ^ m = w794249 M ^ (8 * M * (m % M)) := by
  have w406952 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have w376869 : w794249 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
    rw [w794249, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h1 : exp (2 * Real.pi * I / M) ^ M = 1 := by
    rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [pow_mul, w376869]
  conv_lhs => rw [← Nat.mod_add_div m M, pow_add, pow_mul, h1, one_pow, mul_one]

private theorem w446705 {G G' : ℕ → ℕ} (hG : Lift G G') (g M : ℕ) :
    8 * M * M + 3 + 2 * 2 * (2 ^ g * 2 ^ g) ≤ G' (g + M) := by
  have h := hG.1
  have hM1 : M ≤ G^[1] (g + M) := (Nat.le_add_left M g).trans (h.w016201 1 _)
  have hg1 : g ≤ G^[1] (g + M) := (Nat.le_add_right g M).trans (h.w016201 1 _)
  have hk : ∀ k ≤ 1000, k ≤ G^[2] (g + M) := fun k hk => hk.trans (h.w397981 _)
  have w351098 : 8 * M ≤ G^[3] (g + M) := h.v904578 (hk 8 (by norm_num)) (h.up hM1 (by norm_num))
  have w605345 : 8 * M * M ≤ G^[4] (g + M) := h.v904578 w351098 (h.up hM1 (by norm_num))
  have h2g : 2 ^ g ≤ G^[2] (g + M) := h.w089393 hg1
  have w202164 : 2 ^ g * 2 ^ g ≤ G^[3] (g + M) := h.v904578 h2g h2g
  have w306891 : 2 * 2 * (2 ^ g * 2 ^ g) ≤ G^[4] (g + M) := h.v904578 (h.up (hk 4 (by norm_num)) (by norm_num)) w202164
  have hA : 8 * M * M + 3 ≤ G^[5] (g + M) := h.v707039 w605345 (h.up (hk 3 (by norm_num)) (by norm_num))
  exact hG.le (h.v707039 hA (h.up w306891 (by norm_num))) (by norm_num)

private theorem w927425 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u : ℤ) (m : ℕ)
    (x y z : w935068 g M) :
    aeval (fun o : Option (w935068 g M) => o.elim (w794249 M) (w667951 M τ))
        (C u * X none ^ (8 * M * (m % M)) * X (some x) * X (some y) * X (some z)) =
      (u : ℂ) * exp (2 * Real.pi * I / M) ^ m * w970752 0 M τ 0 x * w970752 0 M τ 0 y *
        w970752 0 M τ 0 z := by
  simp only [map_mul, map_pow, aeval_C, aeval_X, Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, map_intCast,
    w667951, w639509, w155705 hM]

private theorem w975312 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : ι → κ) (f : ι → ℂ)
    (F : κ → ℂ) : ∑ c, (∑ p ∈ Finset.univ.filter (fun p => t p = c), f p) * F c = ∑ p, f p * F (t p) := by
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ t (fun p => f p * F (t p))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2]

public theorem w662625 : w561101 := by
  classical
  intro G G' hG g M hM h2
  choose q u n hu H using fun (a : w935068 g M) (e e' : w246527 g M) =>
    w458586 hM h2 (w984129 a e e')
  refine ⟨fun a e e' c => ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c),
    C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) *
      X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1), fun a e e' => ⟨fun c => ⟨?_, ?_⟩, fun τ hτ => ?_⟩⟩
  · have w220495 : ∀ p, v992012 (8 * M * M + 3) (C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) *
        X (some (q a e e' p).1) * X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1) :
          MvPolynomial (Option (w935068 g M)) ℤ) := fun p => by
      have hC : v992012 0 (C (u a e e' p) : MvPolynomial (Option (w935068 g M)) ℤ) :=
        w034872 (by rcases hu a e e' p with h | h <;> simp [h])
      have hk : 8 * M * (n a e e' p % M) ≤ 8 * M * M := Nat.mul_le_mul_left _ (Nat.mod_lt _ hM).le
      refine w012128 ?_ (w594796 (w594796 (w594796 (w594796 hC
        (w927796 (w549633 none) _)) (w549633 _)) (w549633 _)) (w549633 _))
      simp only [mul_one, zero_add]
      linarith
    have hcard : (Finset.univ.filter fun p => (q a e e' p).2.2.2 = c).card ≤ 2 * 2 * (2 ^ g * 2 ^ g) :=
      (Finset.card_filter_le _ _).trans (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun])
    exact w012128 ((Nat.add_le_add_left hcard _).trans (w446705 hG g M))
      (w156700 _ _ fun p _ => w220495 p)
  · refine (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.sum_mem _ fun p _ =>
      (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_)
    have := ((((isWeightedHomogeneous_C (fun o : Option (w935068 g M) => o.elim 0 fun _ => (1 : ℕ))
      (u a e e' p)).mul ((isWeightedHomogeneous_X ℤ _ none).pow (8 * M * (n a e e' p % M)))).mul
        (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).1))).mul
          (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.1))).mul
            (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.2.1))
    simpa using this
  · dsimp only
    have hθ : ∀ c, w667951 M τ c = w970752 0 M τ 0 c := fun c => w639509 M τ 0 c
    have w573381 : ∀ c, aeval (fun o : Option (w935068 g M) => o.elim (w794249 M) (w667951 M τ))
        (∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), C (u a e e' p) *
          X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) * X (some (q a e e' p).2.1) *
            X (some (q a e e' p).2.2.1)) =
        ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), (u a e e' p : ℂ) *
          exp (2 * Real.pi * I / M) ^ n a e e' p * w970752 0 M τ 0 (q a e e' p).1 *
            w970752 0 M τ 0 (q a e e' p).2.1 * w970752 0 M τ 0 (q a e e' p).2.2.1 := fun c => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => w927425 hM τ _ _ _ _ _
    refine ⟨?_, fun j k => ?_⟩
    · simp only [w573381, hθ]
      rw [w975312 (fun p => (q a e e' p).2.2.2)]
      exact (H a e e' τ hτ).1
    · simp only [w573381, hθ, v049955]
      rw [w975312 (fun p => (q a e e' p).2.2.2), ← (H a e e' τ hτ).2 j k]
      ring

end w439130.w611278.w960669
