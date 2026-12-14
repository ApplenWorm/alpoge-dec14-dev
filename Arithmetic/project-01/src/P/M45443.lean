module
public import P.M54826

@[expose] public section

noncomputable section

namespace w439130.w611278.w150362

open IsDedekindDomain NumberField

theorem w387818 {L L' L'' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Field L''] [NumberField L''] [Algebra L L'] [Algebra L' L''] [Algebra L L'']
    [IsScalarTower L L' L''] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : w886516 w w') (h' : w886516 w' w'') :
    w886516 w w'' := by
  intro c
  rw [IsScalarTower.algebraMap_apply L L' L'' c]
  exact (h' _).trans (h c)

theorem w244033 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : w886516 w w') (x : L) :
    w'.valuation L' (algebraMap L L' x) ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : algebraMap L L' x ≠ 0 := by simpa using hx
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hx, Valuation.one_lt_val_iff _ hx',
    ← map_inv₀]
  exact not_congr (h x⁻¹)

theorem w441887 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : w886516 w w') {π : L} (hπ : w.valuation L π = WithZero.exp (-1 : ℤ)) (x : L) :
    w316878 w' (algebraMap L L' x) = w316878 w x * w316878 w' (algebraMap L L' π) := by
  by_cases hx : x = 0
  · simp [hx, w316878]
  have w452736 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set n := w316878 w x with hn
  have hwx : w.valuation L x = WithZero.exp (-n) := by
    rw [hn, w316878, neg_neg, WithZero.exp_log]
    exact (Valuation.ne_zero_iff _).2 hx
  have w346767 : w.valuation L (π ^ n) = WithZero.exp (-n) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  set u := x / π ^ n with hu
  have hwu : w.valuation L u = 1 := by
    rw [hu, map_div₀, hwx, w346767, div_self WithZero.exp_ne_zero]
  have hle : w'.valuation L' (algebraMap L L' u) ≤ 1 :=
    (w244033 h u).2 hwu.le
  have hnlt : ¬ w'.valuation L' (algebraMap L L' u) < 1 := by
    rw [h u, hwu]
    exact lt_irrefl 1
  have hu1 : w'.valuation L' (algebraMap L L' u) = 1 := le_antisymm hle (not_lt.1 hnlt)
  have w964064 : x = u * π ^ n := by rw [hu, div_mul_cancel₀ _ (zpow_ne_zero _ w452736)]
  have w573381 : w'.valuation L' (algebraMap L L' x) = (w'.valuation L' (algebraMap L L' π)) ^ n := by
    rw [w964064, map_mul, map_zpow₀, map_mul, hu1, one_mul, map_zpow₀]
  rw [w316878, w573381, WithZero.log_zpow, w316878, smul_eq_mul]
  ring

theorem w480784 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : w886516 w w') (x z : L) :
    w316878 w' (algebraMap L L' x) * w316878 w z =
      w316878 w x * w316878 w' (algebraMap L L' z) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  rw [w441887 h hπ x, w441887 h hπ z]
  ring

theorem w826141 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Real.log (FinitePlace.mk w x) = -(w316878 w x : ℝ) * Real.log (Ideal.absNorm w.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  by_cases hx : x = 0
  · subst hx; simp [w316878]
  · have w573381 : w.valuation L x ≠ 0 := by simpa using hx
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp w573381
    have ha' : ((a : Multiplicative ℤ) :      WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.coe_ne_zero
    rw [w316878, ← ha, WithZeroMulInt.toNNReal_neg_apply _ ha']
    simp [Real.log_zpow]
    exact Or.inl rfl

theorem w635927 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ((Ideal.absNorm w.asIdeal : ℕ) : L) ≠ 0 ∧
      w.valuation L ((Ideal.absNorm w.asIdeal : ℕ) : L) < 1 := by
  refine ⟨Nat.cast_ne_zero.mpr (by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega), ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L)).mpr
    (Ideal.absNorm_mem _)
  simpa using h

theorem w989013 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) : ∃ l : ℕ, l.Prime ∧ w.valuation L (l : L) < 1 := by
  have hN := Ideal.absNorm_mem w.asIdeal
  have w595136 : Ideal.absNorm w.asIdeal ≠ 0 := by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega
  rw [← Nat.prod_primeFactorsList w595136, Nat.cast_list_prod, ← Multiset.prod_coe] at hN
  obtain ⟨z, hz, hzw⟩ := (w.isPrime.multiset_prod_mem_iff_exists_mem _).1 hN
  rw [Multiset.mem_coe, List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  refine ⟨p, Nat.prime_of_mem_primeFactorsList hp, ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) (p : 𝓞 L)).mpr hzw
  simpa using h

theorem w114798 (g δ l : ℕ) (hl : l.Prime) :
    l ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2)) ∣
      δ.factorial ^ (4 * g) := by
  split_ifs with h
  · simp
  · have hl' : l ≤ δ := by omega
    have := Fact.mk hl
    have w573381 : 1 ≤ padicValNat l δ.factorial :=
      one_le_padicValNat_of_dvd (Nat.factorial_pos δ).ne' (Nat.dvd_factorial hl.pos hl')
    calc l ^ (g * (2 * padicValNat l δ.factorial + 2))
          ∣ l ^ (padicValNat l δ.factorial * (4 * g)) := pow_dvd_pow l (by nlinarith)
      _ = (l ^ padicValNat l δ.factorial) ^ (4 * g) := by rw [pow_mul]
      _ ∣ δ.factorial ^ (4 * g) := pow_dvd_pow_of_dvd pow_padicValNat_dvd _

theorem w187880 {L : Type} [Field L] [NumberField L] {ι : Type}
    [Fintype ι] (w : HeightOneSpectrum (𝓞 L)) (y : ι → L) (hy : y ≠ 0) :
    ∃ b, y b ≠ 0 ∧ (⨆ c, FinitePlace.mk w (y c)) = FinitePlace.mk w (y b) ∧
      ∀ c, w.valuation L (y c / y b) ≤ 1 := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra! h; exact hy (funext h)
  have : Nonempty ι := ⟨c₀⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun c => FinitePlace.mk w (y c)
  have key : ∀ z : L, FinitePlace.mk w z ≤ 1 ↔ w.valuation L z ≤ 1 := by
    intro z
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_le_coe]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)
  have hpos : 0 < FinitePlace.mk w (y b) :=
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hc₀) (hb c₀)
  have hyb : y b ≠ 0 := FinitePlace.pos_iff.mp hpos
  refine ⟨b, hyb, le_antisymm (ciSup_le hb)
    (le_ciSup (f := fun c => FinitePlace.mk w (y c)) (Finite.bddAbove_range _) b), fun c => ?_⟩
  rw [← key, map_div₀]
  exact (div_le_one hpos).mpr (hb c)

theorem w273439 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : w316878 w (x * y) = w316878 w x + w316878 w y := by
  unfold w316878
  rw [map_mul, WithZero.log_mul ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem w214891 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : w316878 w (x / y) = w316878 w x - w316878 w y := by
  unfold w316878
  rw [map_div₀, WithZero.log_div ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem w674778 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 ≤ w316878 w x ↔ w.valuation L x ≤ 1 := by
  unfold w316878
  rw [neg_nonneg, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem w978828 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < w316878 w x ↔ w.valuation L x < 1 := by
  unfold w316878
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem w602034 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (hn : (n : L) ≠ 0) : 0 ≤ w316878 w (n : L) := by
  rw [w674778 w hn]
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  simpa using this

theorem w709906 {L L'' : Type} [Field L] [NumberField L] [Field L'']
    [NumberField L''] [Algebra L L''] {w : HeightOneSpectrum (𝓞 L)}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : w886516 w w'') (a yb : L) (c : L'')
    (lE N₁ P : ℕ) (ha : a ≠ 0) (hyb : yb ≠ 0) (hc : c ≠ 0) (w065503 : lE ≠ 0) (hN₁ : N₁ ≠ 0)
    (hP : P ≠ 0) (hdvd : lE * N₁ ∣ P)
    (hint : w''.valuation L'' (algebraMap L L'' ((lE : L) * N₁ * a) /
      (c * algebraMap L L'' (yb ^ 2))) ≤ 1) :
    Real.log (FinitePlace.mk w a) - 2 * Real.log (FinitePlace.mk w yb) +
      Real.log (FinitePlace.mk w (P : L)) ≤ w823236 w w'' c := by
  obtain ⟨q, hq⟩ := hdvd
  have w190203 : q ≠ 0 := by rintro rfl; simp at hq; exact hP hq
  have w859267 : (lE : L) ≠ 0 := Nat.cast_ne_zero.2 w065503
  have w523543 : (N₁ : L) ≠ 0 := Nat.cast_ne_zero.2 hN₁
  have w017274 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 w190203
  obtain ⟨w595136, w757804⟩ := w635927 w
  set N := Ideal.absNorm w.asIdeal with w902749
  have hNN : N ≠ 0 := fun h0 => w595136 (by rw [h0]; simp)
  have w061437 : N ≠ 1 := fun h1 => by rw [h1] at w757804; simp at w757804
  have hN1 : 1 < N := by omega
  have w587115 : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN1)
  have w451134 : 0 < w316878 w (N : L) := (w978828 w w595136).2 w757804
  have w895316 : algebraMap L L'' (N : L) ≠ 0 := (map_ne_zero _).2 w595136
  have w186734 : 0 < w316878 w'' (algebraMap L L'' (N : L)) := by
    rw [w978828 w'' w895316]
    exact (h _).2 w757804
  have hnum : (lE : L) * N₁ * a ≠ 0 := mul_ne_zero (mul_ne_zero w859267 w523543) ha
  have hden : c * algebraMap L L'' (yb ^ 2) ≠ 0 :=
    mul_ne_zero hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))
  have hι : algebraMap L L'' ((lE : L) * N₁ * a) ≠ 0 := (map_ne_zero _).2 hnum
  have h0 := (w674778 w'' (div_ne_zero hι hden)).2 hint
  rw [w214891 w'' hι hden, w273439 w'' hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))]
    at h0
  have p1 := w480784 h ((lE : L) * N₁ * a) (N : L)
  have p2 := w480784 h (yb ^ 2) (N : L)
  rw [w273439 w (mul_ne_zero w859267 w523543) ha, w273439 w w859267 w523543] at p1
  have hy2 : w316878 w (yb ^ 2) = 2 * w316878 w yb := by
    rw [pow_two, w273439 w hyb hyb]; ring
  rw [hy2] at p2
  have hP' : w316878 w (P : L) = w316878 w (lE : L) + w316878 w (N₁ : L) +
      w316878 w (q : L) := by
    rw [hq]; push_cast
    rw [w273439 w (mul_ne_zero w859267 w523543) w017274, w273439 w w859267 w523543]
  have w884245 := w602034 w w017274
  have hPL : (P : L) ≠ 0 := Nat.cast_ne_zero.2 hP
  rw [w826141, w826141, w826141, hP']
  unfold w823236
  rw [← w902749]
  set A := w316878 w'' (algebraMap L L'' ((lE : L) * N₁ * a))
  set B := w316878 w'' (algebraMap L L'' (yb ^ 2))
  set w189078 := w316878 w'' c
  set e := w316878 w'' (algebraMap L L'' (N : L))
  set o := w316878 w (N : L)
  have key : (w189078 : ℝ) * o / e ≤ w316878 w (lE : L) + w316878 w (N₁ : L) +
      w316878 w (q : L) + w316878 w a - 2 * w316878 w yb := by
    have he : (0 : ℝ) < e := by exact_mod_cast w186734
    rw [div_le_iff₀ he]
    have w918091 : (w189078 : ℝ) ≤ A - B := by exact_mod_cast (by linarith : w189078 ≤ A - B)
    have ho : (0 : ℝ) ≤ o := by exact_mod_cast w451134.le
    have p1' : (A : ℝ) * o = (w316878 w (lE : L) + w316878 w (N₁ : L) +
        w316878 w a) * e := by exact_mod_cast p1
    have p2' : (B : ℝ) * o = (2 * w316878 w yb) * e := by exact_mod_cast p2
    have hq' : (0 : ℝ) ≤ w316878 w (q : L) := by exact_mod_cast w884245
    nlinarith
  have := mul_le_mul_of_nonneg_right key w587115.le
  push_cast
  nlinarith

end w439130.w611278.w150362
