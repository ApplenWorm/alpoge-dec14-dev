module
public import P.M00352

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open Matrix Complex w439130.w611278 w439130.w056416

variable {g : ℕ}

abbrev w653895 (g M : ℕ) : Type :=
  w935068 g M × w935068 g M × w935068 g M × w935068 g M

abbrev w249640 (g : ℕ) : Type := Fin 2 × (Fin g → Fin 2) × (Fin g → Fin 2)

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

private theorem w826429 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → w935068 g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → w935068 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z w : Fin 4 → Fin g → ℂ,
        (∀ k, w k = fun j => ∑ i, (w770130 k i : ℂ) * z i j) →
        (2 : ℂ) ^ g * ∏ i, w970752 0 M τ (z i) (e i) =
            ∑ α, ∑ β, l α β * ∏ k, w970752 0 M τ (w k) (q α β k) ∧
        ∀ (i : Fin 4) (j : Fin g),
          (2 : ℂ) ^ g * ∏ m, w970752 ((Pi.single i {j} : Fin 4 → Multiset (Fin g)) m) M τ (z m) (e m) =
            ∑ α, ∑ β, l α β * ∑ k, (w770130 i k : ℂ) *
              ∏ m, w970752 ((Pi.single k {j} : Fin 4 → Multiset (Fin g)) m) M τ (w m) (q α β m) := by
  have w000881 : ∀ f : Fin 4 → ℕ, Even (∑ i, f i) → Even (∑ i, (f i : ℤ)) := fun f h => by
    have h' := (Int.even_coe_nat _).2 h
    push_cast at h'
    exact h'
  obtain ⟨q, l, hl, h⟩ := w144539 hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
    (fun j => w000881 _ (he j).1) (fun j => w000881 _ (he j).2)
  have hP : ∀ (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin 4 → Fin g → ℂ),
      ∏ i, w970752 (S i) M τ (z i) (e i) = w247581 S τ (fun i j => ((((e i).1 j : ℕ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((((e i).2 j : ℕ) : ℤ) : ℂ) / M) := fun S τ z => by
    simp only [w247581, w970752, Int.cast_natCast]
  refine ⟨q, l, hl, fun τ hτ z w hw => ⟨?_, fun i j => ?_⟩⟩
  · rw [show ∏ i, w970752 0 M τ (z i) (e i) = w247581 0 τ _ _ from hP 0 τ z, w973765 hτ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hw]
    linear_combination h α β 0 τ z
  · rw [hP, w948149 hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hw]
    linear_combination (w770130 i k : ℂ) * h α β (Pi.single k {j}) τ z

theorem w855867 {M : ℕ} (hM : 0 < M) (c : w935068 g M) :
    ∃ (c' : w935068 g M) (n : ℕ), ∀ (S : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
        w970752 S M τ (-z) c = (-1) ^ S.card * exp (2 * Real.pi * I / M) ^ n * w970752 S M τ z c' := by
  obtain ⟨c', n, -, h⟩ := w993475 hM (fun j => -((c.1 j : ℕ) : ℤ))
    (fun j => -((c.2 j : ℕ) : ℤ))
  refine ⟨c', n, fun S τ z => ?_⟩
  rw [mul_assoc, ← h, ← w841944]
  unfold w970752
  congr 1 <;> funext j <;> simp <;> ring

private theorem w019008 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : w935068 g M}
    (h : w974279 a b c d) :
    ∃ (q : w249640 g → w653895 g M) (n : w249640 g → ℕ), ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * w970752 0 M τ 0 c * w970752 0 M τ 0 d *
            (w970752 0 M τ z b * w970752 {j} M τ z a - w970752 0 M τ z a * w970752 {j} M τ z b) =
          ∑ p, exp (2 * Real.pi * I / M) ^ n p * w970752 0 M τ z (q p).1 * w970752 0 M τ z (q p).2.1 *
            w970752 0 M τ 0 (q p).2.2.1 * w970752 {j} M τ 0 (q p).2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := w826429 hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose n hn using hl
  refine ⟨fun p => if p.1 = 0 then (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 3, q p.2.1 p.2.2 2)
    else (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 2, q p.2.1 p.2.2 3), fun p => n p.2.1 p.2.2,
    fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (w770130 k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [w770130, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : w653895 g M → ℂ,
      ∀ x, F x = w970752 0 M τ z x.1 * w970752 0 M τ z x.2.1 * w970752 0 M τ 0 x.2.2.1 *
        w970752 {j} M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ m, w970752 ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) -
        (2 : ℂ) ^ g * ∏ m, w970752 ((Pi.single 1 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * F (q α β 0, q α β 1, q α β 3, q α β 2) +
          l α β * F (q α β 0, q α β 1, q α β 2, q α β 3)) := by
        rw [h1 0 j, h1 1 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, w770130, hF]
        ring
    _ = _ := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [hF, hn]
        simp
        ring

private theorem w955365 (F : w034115 g) :
    w837711 g F = algebraMap (w722280 g) (w660187 g) (w874333 g F) := rfl

private theorem w308130 (M : ℕ) (j : Fin g) (a : w935068 g M) :
    w895158 j (algebraMap (w722280 g) (w660187 g) (w456002 M a)) =
      algebraMap (w722280 g) (w660187 g) (w147241 g * w061606 {j} M 1 a) := by
  rw [w831180, w456002, Derivation.leibniz,
    w683806, w715357, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private theorem w330409 {f f' : w722280 g} (h : ∀ x, w999892.v080867 x f = w999892.v080867 x f') :
    f = f' := Subtype.ext (funext h)

private theorem w597631 (x : w162124 g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : w935068 g M) : w999892.v080867 x (w061606 s M r c) =
      w970752 s M (w144437 fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem w879135 (x : w162124 g) : w999892.v080867 x (w147241 g) = x.1 (.inr none) := rfl

private theorem w034977 (x : w162124 g) :
    w999892.v080867 x (w874333 g (w969531 g)) = x.1 (.inl none) := rfl

private theorem w139353 (x : w162124 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : w935068 g M) : w999892.v080867 x (w874333 g (w616038 s M c)) =
      w970752 s M (w144437 fun t => x.1 (.inl t)) 0 c := rfl

theorem w107762 {ι : Type} [Fintype ι] {M : ℕ} {a b c d : w935068 g M} (q : ι → w653895 g M) (l : ι → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * w970752 0 M τ 0 c * w970752 0 M τ 0 d *
          (w970752 0 M τ z b * w970752 {j} M τ z a - w970752 0 M τ z a * w970752 {j} M τ z b) =
        ∑ x : ι, l x * w970752 0 M τ z (q x).1 * w970752 0 M τ z (q x).2.1 *
          w970752 0 M τ 0 (q x).2.2.1 * w970752 {j} M τ 0 (q x).2.2.2) (j : Fin g) :
    (2 : w660187 g) ^ g * w837711 g (w252331 M c) * w837711 g (w252331 M d) *
        (w907575 M b * w895158 j (w907575 M a) -
          w907575 M a * w895158 j (w907575 M b)) =
      ∑ x : ι, algebraMap ℂ (w660187 g) (l x) * w907575 M (q x).1 * w907575 M (q x).2.1 *
        w837711 g (w252331 M (q x).2.2.1) * w024281 M (q x).2.2.2 j := by
  have hA :
      (2 : w722280 g) ^ g * w874333 g (w252331 M c) * w874333 g (w252331 M d) *
          (w456002 M b * (w147241 g * w061606 {j} M 1 a) -
            w456002 M a * (w147241 g * w061606 {j} M 1 b)) =
        ∑ x : ι, algebraMap ℂ (w722280 g) (l x) * w456002 M (q x).1 * w456002 M (q x).2.1 *
          w874333 g (w252331 M (q x).2.2.1) * w874333 g (w969531 g * w616038 {j} M (q x).2.2.2) := by
    refine w330409 fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      w456002, w252331, w597631, w879135, w034977,
      w139353, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (w722280 g) (w660187 g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (w722280 g) (w660187 g)] at h
  simp only [w907575, w308130, w024281, w955365, map_mul]
  linear_combination h

theorem w222175 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : w935068 g M}
    (h : w974279 a b c d) :
    ∃ (q : w249640 g → w653895 g M) (n : w249640 g → ℕ), ∀ j : Fin g,
      (2 : w660187 g) ^ g * w837711 g (w252331 M c) * w837711 g (w252331 M d) *
          (w907575 M b * w895158 j (w907575 M a) -
            w907575 M a * w895158 j (w907575 M b)) =
        ∑ p, algebraMap ℂ (w660187 g) (exp (2 * Real.pi * I / M) ^ n p) * w907575 M (q p).1 *
          w907575 M (q p).2.1 * w837711 g (w252331 M (q p).2.2.1) * w024281 M (q p).2.2.2 j := by
  obtain ⟨q, n, hrel⟩ := w019008 hM h2 h
  exact ⟨q, n, w107762 q _ hrel⟩

theorem w261789 {M : ℕ} (c : ℕ) (E : Fin g → w935068 g M) :
    w375369 g c * (Matrix.of fun i j => w024281 M (E i) j).det = c * w837711 g (w829896 M E) := by
  symm
  have hm : (Matrix.of fun i j => w024281 M (E i) j) =
      (w837711 g).mapMatrix (w969531 g • Matrix.of fun i j => w616038 {j} M (E i)) := by
    ext i j
    rfl
  rw [w375369, w829896, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc, ← map_mul]
  congr 2
  ring

end w439130.w611278.w808686
