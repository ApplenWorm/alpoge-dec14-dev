module
public import P.M66928
public import P.M36988
public import P.M33618
public import P.M10162
public import P.M29441
public import P.M19604

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma w386054 {n M : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ≤ 2 * n → p ∣ M) (hM : M ≠ 0) :
    n.centralBinom ≤ (2 * n) ^ M.primeFactors.card := by
  set C := n.centralBinom with hC
  have w819175 : C ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hsub : C.primeFactors ⊆ M.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have w357838 := Nat.dvd_of_mem_primeFactors hp
    have hfac : C ∣ (2 * n).factorial := by
      rw [hC, Nat.centralBinom_eq_two_mul_choose,
        ← Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega), mul_assoc]
      exact Dvd.intro _ rfl
    have hle : p ≤ 2 * n := (hpp.dvd_factorial).1 (w357838.trans hfac)
    exact Nat.mem_primeFactors.2 ⟨hpp, h p hpp hle, hM⟩
  have w728137 : C = ∏ p ∈ C.primeFactors, p ^ C.factorization p :=
    (Nat.prod_factorization_pow_eq_self w819175).symm
  have hbound : ∀ p ∈ C.primeFactors, p ^ C.factorization p ≤ 2 * n := by
    intro p _
    rw [hC, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  calc C = ∏ p ∈ C.primeFactors, p ^ C.factorization p := w728137
    _ ≤ (2 * n) ^ C.primeFactors.card := Finset.prod_le_pow_card _ _ _ hbound
    _ ≤ (2 * n) ^ M.primeFactors.card :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

private lemma w426196 (M : ℕ) (hM : M ≠ 0) :
    ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ l ≤ 32 * (M.primeFactors.card + 1) ^ 2 := by
  set k := M.primeFactors.card with hk
  by_contra hcon
  push Not at hcon
  set n := 16 * (k + 1) ^ 2 with hn
  have w143865 : 0 < n := by positivity
  have w264725 : ∀ p : ℕ, p.Prime → p ≤ 2 * n → p ∣ M := by
    intro p hp hle
    by_contra hnd
    exact absurd (hcon p hp hnd) (by omega)
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom n w143865
  have h2 := w386054 w143865 w264725 hM
  have h3 : 4 ^ n ≤ (2 * n) ^ (k + 1) := by
    calc 4 ^ n ≤ 2 * n * n.centralBinom := h1
      _ ≤ 2 * n * (2 * n) ^ k := Nat.mul_le_mul_left _ h2
      _ = (2 * n) ^ (k + 1) := by ring
  have w053627 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have h2n : 2 * n ≤ 2 ^ (2 * k + 5) := by
    have : (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left w053627 2
    calc 2 * n = 32 * (k + 1) ^ 2 := by rw [hn]; ring
      _ ≤ 32 * (2 ^ k) ^ 2 := Nat.mul_le_mul_left _ this
      _ = 2 ^ (2 * k + 5) := by ring
  have h4 : (2 * n) ^ (k + 1) ≤ 2 ^ ((2 * k + 5) * (k + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h2n _
  have h5 : 2 ^ ((2 * k + 5) * (k + 1)) < 4 ^ n := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    rw [hn]
    nlinarith
  omega

private lemma w830015 {M : ℕ} (hM : 1 ≤ M) :
    (M.primeFactors.card : ℝ) ≤ 2 * log M := by
  have w462571 : 2 ^ M.primeFactors.card ≤ M := by
    calc 2 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ M := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd M)
  have hR : (2 : ℝ) ^ M.primeFactors.card ≤ M := by exact_mod_cast w462571
  have w463900 := Real.log_le_log (by positivity) hR
  rw [Real.log_pow] at w463900
  have w667311 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have w532320 : (0 : ℝ) ≤ M.primeFactors.card := Nat.cast_nonneg _
  nlinarith

private lemma w372239 {M : ℕ} (hM : 1 ≤ M) :
    ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ 128 * (1 + log M) ^ 2 := by
  obtain ⟨l, hl, w104236, hle⟩ := w426196 M (by omega)
  refine ⟨l, hl, w104236, ?_⟩
  have hk := w830015 hM
  have w463900 : 0 ≤ log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have w001909 : (l : ℝ) ≤ 32 * ((M.primeFactors.card : ℝ) + 1) ^ 2 := by exact_mod_cast hle
  have w578897 : (M.primeFactors.card : ℝ) + 1 ≤ 2 * (1 + log M) := by linarith
  have w532320 : (0 : ℝ) ≤ (M.primeFactors.card : ℝ) + 1 := by positivity
  nlinarith [pow_le_pow_left₀ w532320 w578897 2]

private lemma w529243 {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma w907816 {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ w445573 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold w445573 w537826
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma w643199 (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have w579870 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨w579870, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private lemma w304696 (a : ℕ → ℤ) (ha : w041862 a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have w143865 : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact w643199   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt w143865.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private lemma w875434 : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private lemma w901859 (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : w041862 a)
    (hG : w682200 a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := w304696 a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have w941848 : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm w941848)
  have w391614 : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [w391614, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm w941848
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := w941848.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := w875434

private lemma w570253 (w733108 : w082114) (w765761 : w543216)
    (w635146 : w289579) {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (B : ℝ)
    (hM : 1 ≤ M) (hf : w669086 f a) (h1 : a 1 = 1) (ha : w041862 a)
    (hG : w682200 a G) (hB : w401524 f G 0 B) : ‖G 1‖ ≤ B := by
  have w646646 : (0 : ℝ) < M := by exact_mod_cast hM
  rcases hB with ⟨hF, rfl⟩ | ⟨hz, n, rfl⟩
  · have := w733108 0 M f a G hM hf ha hG hF
    rwa [iteratedDeriv_zero] at this
  · have := w635146 0 n G (log M) (Real.log_nonneg (by exact_mod_cast hM)) hG.1 hz
      (w901859 a G h1 ha hG) (fun s h0 h12 => w765761 M f a G hM hf ha hG s h0 h12)
    rwa [iteratedDeriv_zero, ← mul_one_div, ← Real.rpow_def_of_pos w646646] at this

private lemma w882714 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < w019674 (W.map (Int.castRingHom ℂ)) := by
  unfold w019674
  by_contra hle
  push Not at hle
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 := (le_max_left _ _).trans hle
  have w911673 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 := (le_max_right _ _).trans hle
  have w110434 : (W.map (Int.castRingHom ℂ)).c₄ = 0 := by
    have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1
      (le_antisymm h4 (by positivity))
    exact norm_eq_zero.1 this
  have w458281 : (W.map (Int.castRingHom ℂ)).c₆ = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm w911673 (by positivity))
    exact norm_eq_zero.1 this
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [w110434, w458281, WeierstrassCurve.map_Δ] at hrel
  apply hΔ
  simp only [eq_intCast] at hrel
  norm_num at hrel
  exact_mod_cast hrel

theorem w154277 (w733108 : w082114) (w765761 : w543216) (w635146 : w289579) :
    w913321 := by
  intro ε K hε hε' hK w188020 W L M f G B hW hG hB Ω w976298 s hs w417284
  obtain ⟨hΔ, w159613, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : w352087 W a := w943547 W hΔ w159613
  have hR : w041862 a := w644758 W a hE
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w260099 : 0 ≤ log (M : ℝ) := Real.log_nonneg hM1
  obtain ⟨c, hc1, w772902, w860387⟩ := w762633 W L M f a hΔ hL hM hE hf
  obtain ⟨l, w159769, w104236, w448414⟩ := w372239 hM
  have hNM : w445573 W ∣ M := w808693 W M f a hΔ hE hf
  have w972350 : ¬ (l : ℤ) ∣ W.Δ := fun h => w104236 (dvd_trans (w907816 w159769 hΔ h) hNM)
  obtain ⟨γ, hγ, w458507⟩ := w566817 W M l f a G hM hE hf hG w159769 w104236 w972350
  obtain ⟨w217079, w669565⟩ := w529243 w159769.two_le ((w360782 W l w159769).1 w972350)
  set t : ℤ := (l : ℤ) + 1 - w083312 W l with ht
  have hmem := w860387 γ hγ I
  rw [← w458507] at hmem
  have w688553 : (((c : ℝ) * t * s * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hs]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (w976298 _).mp w688553
  have w286259 : Ω ≠ 0 := by
    rintro rfl
    apply w417284
    rw [hs]
    simp
  have w942730 : (c : ℝ) * t * s = k := mul_right_cancel₀ w286259 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg w217079.le]
  have w944736 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : 0 < m := by
    rw [hm]
    exact Nat.mul_pos (by omega) (by omega)
  have w699658 : (m : ℚ) * s = k := by
    have : ((m : ℚ) : ℝ) * (s : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [w944736]
      exact w942730
    exact_mod_cast this
  have hnum : (m : ℤ) * s.num = k * s.den := by
    have h1 : (m : ℚ) * s.num = k * s.den := by
      rw [← Rat.mul_den_eq_num, ← mul_assoc, w699658]
    exact_mod_cast h1
  have hden : (s.den : ℤ) ∣ m := by
    have hcop : IsCoprime (s.den : ℤ) s.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact s.reduced
    exact hcop.dvd_of_dvd_mul_right ⟨k, by rw [hnum, mul_comm]⟩
  have w313717 : (s.den : ℝ) ≤ m := by
    have := Int.le_of_dvd (by exact_mod_cast hm0) hden
    exact_mod_cast this
  have w160013 : |(s.num : ℝ)| = |(s : ℝ)| * s.den := by
    have : ((s.num : ℚ) : ℝ) = (s : ℝ) * (s.den : ℝ) := by
      rw [← Rat.mul_den_eq_num]
      push_cast
      ring
    rw [show ((s.num : ℤ) : ℝ) = ((s.num : ℚ) : ℝ) by push_cast; rfl, this, abs_mul,
      Nat.abs_cast]
  have w875819 : ‖G 1‖ = |(s : ℝ)| * |Ω| := by
    rw [hs, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have w297803 : ‖G 1‖ ≤ B :=
    w570253 w733108 w765761 w635146 f a G B hM hf hE.2.1 hR hG hB
  set S := w019674 (W.map (Int.castRingHom ℂ)) with w677583
  have hS0 : 0 < S := w882714 hΔ
  have w968821 : S ^ (-(1 / 12 : ℝ)) ≤ |Ω| := by
    have w119982 : (Ω : ℂ) ∈ L.lattice := (w976298 Ω).mpr ⟨1, by simp⟩
    have := w935893 _ L hL (Ω : ℂ) w119982 (Complex.ofReal_ne_zero.mpr w286259)
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hsize : S ^ (1 / 12 : ℝ) ≤ w707298 ε K (w445573 W) :=
    w669953 ε K hε hε' hK w188020 W hΔ w159613
  have w313712 : 1 ≤ w707298 ε K (w445573 W) * |Ω| := by
    have he : S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    calc (1 : ℝ) = S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) := he.symm
      _ ≤ w707298 ε K (w445573 W) * |Ω| :=
          mul_le_mul hsize w968821 (by positivity) ((Real.rpow_nonneg hS0.le _).trans hsize)
  have hsB : |(s : ℝ)| ≤ B * w707298 ε K (w445573 W) := by
    calc |(s : ℝ)| ≤ |(s : ℝ)| * (w707298 ε K (w445573 W) * |Ω|) :=
          le_mul_of_one_le_right (abs_nonneg _) w313712
      _ = ‖G 1‖ * w707298 ε K (w445573 W) := by rw [w875819]; ring
      _ ≤ B * w707298 ε K (w445573 W) := by
          have : 0 ≤ w707298 ε K (w445573 W) := by unfold w707298; positivity
          exact mul_le_mul_of_nonneg_right w297803 this
  have w203211 : log (2 * (M : ℝ)) ≤ 1 + log M := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_two_lt_d9
    linarith
  have hmb : (m : ℝ) ≤ 10 ^ 9 * (1 + log M) ^ 3 := by
    have w000344 : (t : ℝ) ≤ 3 * l := by exact_mod_cast w669565
    have w846707 : (0 : ℝ) ≤ t := by exact_mod_cast w217079.le
    have hc : (c : ℝ) ≤ 200000 * (1 + log M) := by nlinarith
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hX : (0 : ℝ) ≤ 1 + log M := by linarith
    rw [w944736]
    calc (c : ℝ) * t ≤ (200000 * (1 + log M)) * (3 * (128 * (1 + log M) ^ 2)) := by
          apply mul_le_mul hc (w000344.trans (by nlinarith)) w846707 (by positivity)
      _ ≤ 10 ^ 9 * (1 + log M) ^ 3 := by nlinarith [pow_nonneg hX 3]
  have hBS : 0 ≤ B * w707298 ε K (w445573 W) := (abs_nonneg _).trans hsB
  calc |(s.num : ℝ)| = |(s : ℝ)| * s.den := w160013
    _ ≤ (B * w707298 ε K (w445573 W)) * m :=
        mul_le_mul hsB w313717 (Nat.cast_nonneg _) hBS
    _ ≤ (B * w707298 ε K (w445573 W)) * (10 ^ 9 * (1 + log M) ^ 3) :=
        mul_le_mul_of_nonneg_left hmb hBS
    _ = 10 ^ 9 * (1 + log M) ^ 3 * B * w707298 ε K (w445573 W) := by ring

end w387988
