import P.M15797
import P.M71715

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379
open v476208 w429976

private def w856318 (g : ℕ) (S : Finset ℕ) (B : ℕ) : Finset (ℕ × ℕ × ℕ × ℤ) :=
  ((w740608 g).image fun q => (0, q.1, 0, q.2)) ∪
  (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
    fun p => (1, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image fun p => (2, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g)).filter fun h => h ∉ S).image fun h => (3, h, 0, 0)) ∪
  ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
    fun p => (4, p.1, p.2.1, p.2.2))

private theorem w090368 {g : ℕ} {S : Finset ℕ} (hS : w147810 g S) {B : ℕ}
    (hB : (4 * g + 2) ^ 2 ≤ B) : (w856318 g S B).card ≤ 5 * ((4 * g + 2) ^ 2 * (2 * B + 1)) := by
  have hsq : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hM : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h0 : ((w740608 g).image fun q => ((0 : ℕ), q.1, (0 : ℕ), q.2)).card ≤
      (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [w740608, Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    calc (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) ≤ (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (4 * g + 2) * (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = (4 * g + 2) ^ 2 * (2 * B + 1) := by ring
  have h1 : (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
      fun p => ((1 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range]
    rw [← pow_two]
    exact hM
  have h2 : (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image
      fun p => ((2 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range, hS.1]
    nlinarith
  have h3 : (((Finset.range (2 * g)).filter fun h => h ∉ S).image
      fun h => ((3 : ℕ), h, (0 : ℕ), (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_range]
    omega
  have h4 : ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
      fun p => ((4 : ℕ), p.1, p.2.1, p.2.2)).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((B : ℤ) + 1 - -(B : ℤ)) = ((2 * B + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    rw [pow_two, mul_assoc]
  unfold w856318
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _).trans ?_
  omega

private theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 a P) (hab : a ≤ b) :
    v992012 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

variable {R : Type} [CommRing R] {g : ℕ}

private def w965388 (C : w569116 R g) (x : ℕ × ℤ → R) (ω : ℕ × ℕ × ℕ × ℤ) : R :=
  if ω.1 = 0 then C.c ω.2.1 ω.2.2.2 - x (ω.2.1, ω.2.2.2)
  else if ω.1 = 1 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ)) - if ω.2.2.1 = ω.2.1 then 1 else 0
  else if ω.1 = 2 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ))
  else if ω.1 = 3 then (C.f (C.top + 2 * g - ω.2.1)).coeff (-(C.top : ℤ))
  else (C.w433116 ω.2.1 ω.2.2.1).coeff ω.2.2.2

private theorem w088255 (w482950 : w899759) (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (hg : 0 < g) (S : Finset ℕ)
    (hS : w147810 g S) (C : w569116 R g) (hCS : C.w658876 = S) (x : ℕ × ℤ → R) (hx : ∀ p, ν (x p) ≤ 2)
    (hf : ∀ j, w488775 ν (ex^[20 * (g + j + 1)] g) (C.f j)) :
    (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(w999382 g : ℤ), (C.w433116 i j).coeff n = 0) ∧
    ∀ ω ∈ w856318 g S (w999382 g), ν (w965388 C x ω) ≤ 2 ^ (ex (w999382 g) + 1) := by
  obtain ⟨-, hy, hsum, -, -⟩ := w482950 R ν hν
  have w029106 : ∀ j ≤ 8 * g + 2, w488775 ν (ex^[20 * (9 * g + 3)] g) (C.f j) := fun j hj =>
    (hy _ _ (hf j)).1 _ (w938894 g (by omega))
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := w751078 g
  have hB : w999382 g = 8 * ex (ex (ex^[20 * (9 * g + 3)] g)) := rfl
  rw [hB]
  generalize ex^[20 * (9 * g + 3)] g = s0 at w029106 hsq ⊢
  have w411156 : 2 * s0 + 1 ≤ ex s0 := w196191 s0
  have w447202 : 2 * ex s0 + 1 ≤ ex (ex s0) := w196191 _
  have w180367 : ex s0 ≤ ex (8 * ex (ex s0)) := w266739 (by omega)
  have h1B : 1 ≤ ex (8 * ex (ex s0)) := by have := w196191 (8 * ex (ex s0)); omega
  generalize w374189 : ex (8 * ex (ex s0)) = eB at w180367 h1B ⊢
  generalize w440162 : ex (ex s0) = s2 at w447202 w374189 ⊢
  have w728137 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, w488775 ν (ex s0) (C.f i * C.f j) := fun i hi j hj =>
    (hy _ _ ((hy _ _ (w029106 i (by omega))).2.2.2.2.1 _ (w029106 j (by omega)))).1 _ w411156
  have hpc : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ l : ℕ, ν ((C.f i * C.f j).coeff (-(l : ℤ))) ≤ 2 ^ s2 :=
    fun i hi j hj l => w440162 ▸ (hy _ _ (w728137 i hi j hj)).2.2.2.2.2 _ (by omega)
  have hcard : 8 * g + 3 ≤ 2 ^ (2 * s2) := by
    have h1 : s2 < 2 ^ s2 := Nat.lt_two_pow_self
    have h2 : 2 ^ s2 ≤ 2 ^ (2 * s2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have w220781 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, w488775 ν (8 * s2) (C.w433116 i j) := by
    intro i hi j hj
    have w220495 : ∀ l ∈ Finset.range (8 * g + 3),
        w488775 ν (2 * s2) ((C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := fun l hl =>
      (hy _ _ ((hy _ _ (w029106 l (by simp at hl; omega))).1 s2 (by omega))).2.2.2.1 _ (hpc i hi j hj l)
    have hS2 := hsum ℕ (Finset.range (8 * g + 3)) _ (2 * s2) (by simpa using hcard) w220495
    have hP : w488775 ν (4 * s2) (C.f i * C.f j) := (hy _ _ (w728137 i hi j hj)).1 _ (by omega)
    have hN : w488775 ν (4 * s2) (-∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := by
      have := (hy _ _ hS2).2.1
      rwa [show 2 * (2 * s2) = 4 * s2 by ring] at this
    have h2 := hsum (Fin 2) Finset.univ ![C.f i * C.f j, -∑ l ∈ Finset.range (8 * g + 3),
      (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l] (4 * s2)
      (by simp; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 4 * s2)))
      (by
        intro k _
        fin_cases k
        · exact hP
        · exact hN)
    have : 2 * (4 * s2) = 8 * s2 := by ring
    rw [this, Fin.sum_univ_two] at h2
    simpa [w569116.w433116, sub_eq_add_neg] using h2
  refine ⟨fun i hi j hj n hn => (w220781 i hi j hj).1 n (by exact_mod_cast hn), ?_⟩
  have h2B : (2 : ℝ) ≤ 2 ^ eB := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ eB := pow_le_pow_right₀ (by norm_num) h1B
  have w734129 : ∀ j ≤ 4 * g + 1, ∀ n : ℤ, n ≤ s0 → ν ((C.f j).coeff n) ≤ 2 ^ eB :=
    fun j hj n hn => ((hy _ _ (w029106 j (by omega))).2.2.2.2.2 n hn).trans
      (pow_le_pow_right₀ (by norm_num) w180367)
  have w462571 : (2 : ℝ) ^ (eB + 1) = 2 ^ eB + 2 ^ eB := by
    ring
  have htop : C.top < 2 * g := by
    unfold w569116.top
    rw [Finset.sup_lt_iff (by simp; omega)]
    intro i hi
    exact (hS.2 i (hCS ▸ hi)).2
  intro ω hω
  simp only [w856318, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, w740608] at hω
  rcases hω with (((⟨q, ⟨w094685, w423175⟩, rfl⟩ | ⟨p, ⟨⟨hp1, hp2⟩, -⟩, rfl⟩) | ⟨p, ⟨⟨hp1, -⟩, hp3⟩, rfl⟩) |
    ⟨h, ⟨hh, -⟩, rfl⟩) | ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
  · simp only [w965388, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [w462571]
    gcongr
    · exact w734129 _ (by omega) _ (by
      have h : (4 * (g : ℤ) + 2) ^ 2 ≤ (s0 : ℤ) := by exact_mod_cast hsq
      have : (0 : ℤ) ≤ q.1 := by positivity
      linarith [w423175.2])
    · exact (hx _).trans h2B
  · simp only [w965388, show (1 : ℕ) ≠ 0 from one_ne_zero, ite_false, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [w462571]
    gcongr
    · exact w734129 _ (by omega) _ (by omega)
    · split_ifs
      · exact hν.trans (by linarith)
      · rw [map_zero]; positivity
  · simp only [w965388, show (2 : ℕ) ≠ 0 from by norm_num, show (2 : ℕ) ≠ 1 from by norm_num, ite_false,
      ite_true]
    exact (w734129 _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [w965388, show (3 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num,
      show (3 : ℕ) ≠ 2 from by norm_num, ite_false, ite_true]
    exact (w734129 _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [w965388, show (4 : ℕ) ≠ 0 from by norm_num, show (4 : ℕ) ≠ 1 from by norm_num,
      show (4 : ℕ) ≠ 2 from by norm_num, show (4 : ℕ) ≠ 3 from by norm_num, ite_false]
    exact ((hy _ _ (w220781 _ (by omega) _ (by omega))).2.2.2.2.2 _ (by exact_mod_cast hp3.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

private def w667068 {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : R →ₙ+* K)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem w177624 {K : Type} [CommRing K] (ρ : R →+* K) (y : R⸨X⸩) :
    w667068 ρ y = y.map ρ := rfl

private theorem w310859 {K : Type} [CommRing K] (ρ : R →+* K) (a : R) (y : R⸨X⸩) :
    w667068 ρ (a • y) = ρ a • w667068 ρ y := by
  ext n
  simp [w177624]

private theorem w945193 {K : Type} [CommRing K] (C : w569116 R g) (ρ : R →+* K) (i j : ℕ) :
    (C.map ρ).w433116 i j = (C.w433116 i j).map ρ := by
  have hc : ∀ n, ((C.f i).map ρ * (C.f j).map ρ).coeff n = ρ ((C.f i * C.f j).coeff n) := fun n => by
    rw [← w177624, ← w177624, ← map_mul, w177624, HahnSeries.map_coeff]
  show (C.f i).map ρ * (C.f j).map ρ - ∑ l ∈ Finset.range (8 * g + 3),
      ((C.f i).map ρ * (C.f j).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ = _
  conv_rhs => rw [w569116.w433116, ← w177624, map_sub, map_sum, map_mul]
  simp only [w310859]
  simp only [w177624, hc]

private theorem w999531 {K : Type} [CommRing K] {y z : K⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun w842588 hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge w842588.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem w148875 (w643111 : v754175) {K : Type} [Field K] (C : w569116 K g) (hV : C.v225906) (hE : C.v307400)
    {i j : ℕ} (hi : i ≤ 4 * g + 1) (hj : j ≤ 4 * g + 1) : C.w433116 i j = 0 := by
  have w800715 : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [w569116.c] using this
  have hmem : C.f i * C.f j ∈ C.ring :=
    C.ring.mul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (Algebra.subset_adjoin (Set.mem_range_self j))
  have w354342 := ((w643111.w814691 K g C hV).1 _).1 hmem
  have w728137 := w999531 (w800715 i) (w800715 j)
  unfold w569116.w433116
  rw [sub_eq_zero]
  conv_lhs => rw [w354342]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l = 0
  rw [w728137 _ (by omega), zero_smul]

private theorem w077625 (w643111 : v754175) (w703352 : w980052) (w351038 : v695077) {L : Type} [Field L]
    (hg : 0 < g) {S : Finset ℕ} (hS : w147810 g S) (C : w569116 R g) (hCS : C.w658876 = S) (x : ℕ × ℤ → R) (ρ : R →+* L)
    (hT : (C.map ρ).w184553)
    (hu : ∀ C' : w569116 L g, C'.v225906 → C'.v645707 → C'.w658876 = S → (∀ p ∈ w740608 g, C'.c p.1 p.2 = ρ (x p)) →
      C.map ρ = C')
    (w800715 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(w999382 g : ℤ), (C.w433116 i j).coeff n = 0) :
    (∀ ω ∈ w856318 g S (w999382 g), ρ (w965388 C x ω) = 0) ↔
      ∃ C' : w569116 L g, C'.w232148 S ∧ ∀ p ∈ w740608 g, C'.c p.1 p.2 = ρ (x p) := by
  classical
  have hDf : ∀ j n, ((C.map ρ).f j).coeff n = ρ ((C.f j).coeff n) := fun j n => by simp [w569116.map]
  have hc : ∀ j w, (C.map ρ).c j w = ρ (C.c j w) := fun j w => hDf j _
  have w378662 : ∀ i j n, ((C.map ρ).w433116 i j).coeff n = ρ ((C.w433116 i j).coeff n) := fun i j n => by
    rw [w945193]; simp
  have w105040 : (C.map ρ).w658876 = S := hCS
  have m0 : ∀ q ∈ w740608 g, ((0, q.1, 0, q.2) : ℕ × ℕ × ℕ × ℤ) ∈ w856318 g S (w999382 g) :=
    fun q hq => by
      unfold w856318
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ?_)))
      exact Finset.mem_image_of_mem _ hq
  have m1 : ∀ j < 4 * g + 2, ∀ i < 4 * g + 2, j ∉ S → i ∉ S →
      ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ w856318 g S (w999382 g) := fun j hj i hi w839087 hiS => by
    unfold w856318
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ ?_)))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hi, w839087, hiS], rfl⟩
  have w066881 : ∀ j < 2 * g, ∀ i ∈ S, j < i →
      ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ w856318 g S (w999382 g) := fun j hj i hiS hji => by
    unfold w856318
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hiS, hji], rfl⟩
  have w894543 : ∀ k < 2 * g, k ∉ S → ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) ∈ w856318 g S (w999382 g) :=
    fun k hk w302204 => by
      unfold w856318
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨k, by simp [hk, w302204], rfl⟩
  have w258653 : ∀ i < 4 * g + 2, ∀ j < 4 * g + 2, ∀ n : ℤ, -(w999382 g : ℤ) ≤ n → n ≤ w999382 g →
      ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) ∈ w856318 g S (w999382 g) := fun i hi j hj n hn1 hn2 => by
    unfold w856318
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.2 ⟨(i, j, n), by simp [hi, hj, hn1, hn2], rfl⟩
  have v0 : ∀ a b, w965388 C x ((0, a, 0, b) : ℕ × ℕ × ℕ × ℤ) = C.c a b - x (a, b) := fun a b => by
    simp [w965388]
  have v1 : ∀ j i, w965388 C x ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0 := fun j i => by simp [w965388]
  have v2 : ∀ j i, w965388 C x ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) = (C.f j).coeff (-(i : ℤ)) := fun j i => by
    simp [w965388]
  have v3 : ∀ k, w965388 C x ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) := fun k => by simp [w965388]
  have w490815 : ∀ i j n, w965388 C x ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) = (C.w433116 i j).coeff n := fun i j n => by
    simp [w965388]
  constructor
  · intro h
    have h0 : ∀ q ∈ w740608 g, (C.map ρ).c q.1 q.2 = ρ (x q) := fun q hq => by
      have := h _ (m0 q hq)
      rw [v0, map_sub, sub_eq_zero] at this
      rw [hc]; exact this
    have h1 : ∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ (C.map ρ).w658876 → i ∉ (C.map ρ).w658876 →
        ((C.map ρ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := fun j hj i hi w839087 hiS => by
      rw [w105040] at w839087 hiS
      have := h _ (m1 j (by omega) i (by omega) w839087 hiS)
      rw [v1, map_sub, sub_eq_zero] at this
      rw [hDf, this]
      split_ifs <;> simp
    have h2 : ∀ j < 2 * g, ∀ i ∈ S, j < i → ((C.map ρ).f j).coeff (-(i : ℤ)) = 0 := fun j hj i hiS hji => by
      have := h _ (w066881 j hj i hiS hji)
      rw [v2] at this
      rw [hDf, this]
    have h4 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.map ρ).w433116 i j = 0 := by
      intro i hi j hj
      by_contra w713276
      have w472461 := w703352 L g (C.map ρ) hg hT i hi j hj
      have hB : (ex (ex (4 * g)) : ℤ) ≤ w999382 g := by exact_mod_cast w947878 g
      have hnz : ((C.map ρ).w433116 i j).coeff ((C.map ρ).w433116 i j).order ≠ 0 :=
        fun h0 => w713276 (HahnSeries.coeff_order_eq_zero.1 h0)
      set o := ((C.map ρ).w433116 i j).order with ho
      apply hnz
      rw [w378662]
      rcases lt_or_ge o (-(w999382 g : ℤ)) with hl | hl
      · rw [w800715 i hi j hj _ hl, map_zero]
      · have := h _ (w258653 i (by omega) j (by omega) o hl (by omega))
        rw [w490815] at this
        exact this
    have hV : (C.map ρ).v225906 := w351038 L g (C.map ρ) hg (by rw [w105040]; exact hS) hT h1 h4
    have hE : (C.map ρ).v307400 := by
      intro j w hw
      by_cases w940972 : j ∈ (C.map ρ).w658876
      · rw [w569116.c, hV.zero j w940972]; rfl
      obtain ⟨i, hi⟩ : ∃ i : ℕ, w - (j : ℤ) = -(i : ℤ) := ⟨(j - w).toNat, by omega⟩
      have hji : j < i := by omega
      rw [w569116.c, hi]
      by_cases hig : i ∈ (C.map ρ).w658876
      · have hiS : i ∈ S := w105040 ▸ hig
        exact h2 j (by have := (hS.2 i hiS).2; omega) i hiS hji
      · rw [hV.w730648 j w940972 i hig]
        simp [show i ≠ j by omega]
    have hN : (C.map ρ).v645707 := by
      refine ⟨hT.base.2.2, fun k hk w105152 => ?_⟩
      have := h _ (w894543 k hk (w105040 ▸ w105152))
      rw [v3] at this
      show ((C.map ρ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
      rw [hDf, this]
    exact ⟨C.map ρ, ⟨hV, hE, hN, w105040⟩, h0⟩
  · rintro ⟨C', ⟨hV', w745764, hN', hg'⟩, hc'⟩
    have hD := hu C' hV' hN' hg' hc'
    intro ω hω
    simp only [w856318, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc] at hω
    rcases hω with ((((⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨p, hp, rfl⟩)
    · rw [v0, map_sub, ← hc, hD, hc' q hq, sub_self]
    · rw [v1, map_sub, ← hDf, hD, hV'.w730648 _ (by rw [hg']; exact hp.2.1) _ (by rw [hg']; exact hp.2.2)]
      split_ifs <;> simp
    · rw [v2, ← hDf, hD]
      have := w745764 p.1 ((p.1 : ℤ) - p.2) (by omega)
      simpa [w569116.c] using this
    · rw [v3, ← hDf, show C.top = (C.map ρ).top from rfl, hD]
      exact hN'.2 k hk.1 (by rw [hg']; exact hk.2)
    · rw [w490815, ← w378662, hD, w148875 w643111 C' hV' w745764 (by omega) (by omega)]
      rfl

theorem w375602 : w119884 := by
  intro w643111 w986768 w482950 w528673 w703352 w351038 g N S co hg hS hinj w734129
  classical
  set I : Ideal (MvPolynomial (Option (Fin N)) ℤ) :=
    Ideal.span {MvPolynomial.C (small g : ℤ) * X none - 1} with hI
  let γ : Option (Fin N) → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun o => Ideal.Quotient.mk I (X o)
  have hγ : ∀ P, aeval γ P = Ideal.Quotient.mk I P := by
    intro P
    have h : (aeval γ : MvPolynomial (Option (Fin N)) ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
      MvPolynomial.algHom_ext fun o => by simp [γ]
    rw [h]
    rfl
  have hsurj : Function.Surjective (aeval γ : MvPolynomial (Option (Fin N)) ℤ → _ ⧸ I) := by
    intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, hγ P⟩
  have ht : (small g : MvPolynomial (Option (Fin N)) ℤ ⧸ I) * γ none = 1 := by
    have h : MvPolynomial.C (small g : ℤ) * X none - 1 ∈ I := Ideal.subset_span rfl
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero] at h
    simpa using h
  let xR : ℕ × ℤ → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun q =>
    if h : q ∈ Set.range co then γ (some h.choose) else 0
  have hxR : ∀ p, xR (co p) = γ (some p) := by
    intro p
    have h : co p ∈ Set.range co := ⟨p, rfl⟩
    simp only [xR, h, ↓reduceDIte]
    rw [hinj h.choose_spec]
  obtain ⟨C, hCS, w428092, w700477⟩ := w528673 _ g S (γ none) xR hg hS ht
  obtain ⟨ν, w563615, w545573, hlift⟩ := w986768.1 _ (Option (Fin N)) γ hsurj
  have w035228 : ∀ p, ν (xR p) ≤ 2 := by
    intro p
    simp only [xR]
    split_ifs
    · exact w545573 _
    · simp
  obtain ⟨w800715, w107972⟩ := w088255 w482950 ν w563615 hg S hS C hCS xR w035228 (w700477 ν w563615 (w545573 none) w035228)
  set Ω := w856318 g S (w999382 g)
  have w547274 : ∀ n, n ≤ ex n := fun n => by have := w196191 n; omega
  have hcard : Ω.card ≤ w531275 g := by
    refine (w090368 hS ?_).trans (w024456 hg)
    refine (w751078 g).trans ((w547274 _).trans ((w547274 _).trans ?_))
    unfold w999382
    omega
  have hQ : ∀ ω, ∃ Q : MvPolynomial (Option (Fin N)) ℤ, ω ∈ Ω →
      v992012 (ex (w999382 g) + 2) Q ∧ aeval γ Q = w965388 C xR ω := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨Q, w146387, w376242⟩ := hlift _ _ (w107972 ω h)
      exact ⟨Q, fun _ => ⟨w146387, w376242⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Q hQ using hQ
  have hP : ∀ ω, ∃ P : MvPolynomial (Fin N) ℤ, ω ∈ Ω →
      v992012 (w531275 g) P ∧ ∀ (L : Type) [CommRing L] (x : Fin N → L) (t : L), (small g : L) * t = 1 →
        aeval x P = (small g : L) ^ (ex (w999382 g) + 2) * aeval (fun o : Option (Fin N) => o.elim t x) (Q ω) := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨P, hP1, hP2⟩ := w986768.2 (Fin N) (small g) _ (Q ω) (hQ ω h).1
      exact ⟨P, fun _ => ⟨w586498 hP1 (w735485 hg), fun L _ x t ht => hP2 L x t ht⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose P hP using hP
  refine ⟨fun k => if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hP _ (Ω.equivFin.symm ⟨k.1, h⟩).2).1
    · exact ⟨by simp, by simp⟩
  intro L _ _ x
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hst : (small g : L) * (small g : L)⁻¹ = 1 := mul_inv_cancel₀ hs
  let ρ : (MvPolynomial (Option (Fin N)) ℤ ⧸ I) →+* L :=
    Ideal.Quotient.lift I (aeval fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x).toRingHom (by
      intro a ha
      rw [hI, Ideal.mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      simp [hst])
  have hρ : ∀ F : MvPolynomial (Option (Fin N)) ℤ, ρ (aeval γ F) = aeval (fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x) F := by
    intro F
    rw [hγ]
    rfl
  have w992962 : ∀ p, ρ (xR (co p)) = x p := by
    intro p
    rw [hxR]
    have h := hρ (X (some p))
    rw [aeval_X, aeval_X] at h
    exact h
  have key : (∀ k : Fin (w531275 g), aeval x (if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0) = 0) ↔
      ∀ ω ∈ Ω, ρ (w965388 C xR ω) = 0 := by
    have hω : ∀ ω ∈ Ω, (aeval x (P ω) = 0 ↔ ρ (w965388 C xR ω) = 0) := by
      intro ω h
      rw [(hP ω h).2 L x _ hst, ← (hQ ω h).2, hρ, mul_eq_zero]
      simp [hs]
    constructor
    · intro hk ω h
      have hi := (Ω.equivFin ⟨ω, h⟩).2
      have := hk ⟨_, hi.trans_le hcard⟩
      simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact (hω ω h).1 this
    · intro hk k
      split_ifs with h
      · exact (hω _ (Ω.equivFin.symm ⟨k.1, h⟩).2).2 (hk _ (Ω.equivFin.symm ⟨k.1, h⟩).2)
      · simp
  rw [key, w077625 w643111 w703352 w351038 hg hS C hCS xR ρ (w428092 L ρ).1
    (fun C' h1 h2 h3 h4 => (w428092 L ρ).2 C' inferInstance h1 h2 h3 h4) w800715]
  constructor
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, funext fun p => ?_⟩
    have hp : co p ∈ w740608 g := by
      rw [← Finset.mem_coe, ← w734129]
      exact ⟨p, rfl⟩
    simp only [w569116.v812463]
    rw [hc _ hp, w992962]
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, fun q hq => ?_⟩
    obtain ⟨p, rfl⟩ : q ∈ Set.range co := by
      rw [w734129]
      exact hq
    rw [w992962, ← hc]
    rfl

end w439130.w705092.w541206.v228379
