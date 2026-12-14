module
public import P.M61903

public section

namespace w387988

open Filter Topology WeierstrassCurve Height

variable {A B : ℤ}

private lemma w640607 (A B : ℤ) (w : Fin 2 → ℤ) :
    (fun i ↦ ((w026787 A B w i : ℤ) : ℚ)) = w026787 A B (fun i ↦ (w i : ℚ)) := by
  ext i; fin_cases i <;> simp [w026787]

private lemma w559878 {R : Type} [CommRing R] (A B : ℤ) (c : R) (w : Fin 2 → R) :
    w026787 A B (c • w) = c ^ 4 • w026787 A B w := by
  ext i; fin_cases i <;> simp [w026787] <;> ring

private lemma w639814 (hF : w657579) (hD : w160820 A B ≠ 0)
    (Q : w131508 A B) : w026787 A B Q.xRep ≠ 0 := by
  obtain ⟨t, -, ht⟩ := hF A B hD Q
  intro h
  exact (2 • Q).xRep_ne_zero (by rw [ht, h, smul_zero])

private lemma w212412 (P : w131508 A B) :
    ∃ v : Fin 2 → ℤ, IsCoprime (v 0) (v 1) ∧
      ∃ s : ℚ, s ≠ 0 ∧ (fun i ↦ (v i : ℚ)) = s • P.xRep := by
  match P with
  | 0 =>
    exact ⟨![1, 0], by simpa using isCoprime_one_left, 1, one_ne_zero,
      by ext i; fin_cases i <;> simp⟩
  | .some x y h =>
    refine ⟨![x.num, x.den], ?_, x.den, by exact_mod_cast x.den_nz, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one]
      exact x.reduced
    · ext i; fin_cases i <;> simp [Rat.den_mul_eq_num]

private lemma w035196 {P : w131508 A B} (hP : P ≠ 0) :
    ∃ x : ℚ, P.xRep = ![x, 1] := by
  match P with
  | 0 => exact absurd rfl hP
  | .some x y h => exact ⟨x, rfl⟩

private lemma w912904 (w : Fin 2 → ℤ) : ‖w‖ = max |(w 0 : ℝ)| |(w 1 : ℝ)| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i ↦ ?_
    fin_cases i <;> simp [Int.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 0
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 1

private lemma w647181 (P : w131508 A B) (w : Fin 2 → ℤ)
    (hw : IsCoprime (w 0) (w 1)) (s : ℚ) (hs : s ≠ 0)
    (hws : (fun i ↦ (w i : ℚ)) = s • P.xRep) : P.naiveHeight = Real.log ‖w‖ := by
  have hg : Finset.univ.gcd w = 1 := by
    have hu : IsUnit (Finset.univ.gcd w) :=
      hw.isUnit_of_dvd' (Finset.gcd_dvd (Finset.mem_univ 0)) (Finset.gcd_dvd (Finset.mem_univ 1))
    rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu]
  have hsup : (⨆ i, |w i|) = max |w 0| |w 1| :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl))
  rw [P.naiveHeight_eq_logHeight, ← logHeight_smul_eq_logHeight P.xRep hs, ← hws]
  have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
  rw [show ((↑) : ℤ → ℚ) ∘ w = fun i ↦ (w i : ℚ) from rfl] at this
  rw [this, hsup, w912904]
  push_cast
  rfl

private lemma w653406 (hD : w160820 A B ≠ 0) (hF : w657579)
    (hN : w781043) (P : w131508 A B) (v : Fin 2 → ℤ) (w573381 : IsCoprime (v 0) (v 1))
    (s : ℚ) (hs : s ≠ 0) (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    ∃ g : ℤ, ∃ w : Fin 2 → ℤ, (w026787 A B)^[m] v = g • w ∧ g ≠ 0 ∧ IsCoprime (w 0) (w 1) ∧
      (∃ r : ℚ, r ≠ 0 ∧ (fun i ↦ (w i : ℚ)) = r • ((2 ^ m) • P).xRep) ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ w116991 p ((2 ^ i) • P)) → ¬ (p : ℤ) ∣ g := by
  induction m with
  | zero =>
    refine ⟨1, v, by simp, one_ne_zero, w573381, ⟨s, hs, by simpa using hvs⟩, fun p hp _ _ h ↦ ?_⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  | succ m ih =>
    obtain ⟨g, w, w731111, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := ih
    obtain ⟨t, ht, w717004⟩ := hF A B hD ((2 ^ m) • P)
    have hcast : ∀ i, ((w026787 A B w i : ℤ) : ℚ) = r ^ 4 * w026787 A B ((2 ^ m) • P).xRep i := by
      intro i
      have := congrFun (w640607 A B w) i
      rw [this, hwr, w559878, Pi.smul_apply, smul_eq_mul]
    have hu : w026787 A B w ≠ 0 := by
      intro h0
      apply w639814 hF hD ((2 ^ m) • P)
      ext i
      have := hcast i
      rw [h0] at this
      simpa [pow_ne_zero 4 hr] using this.symm
    set u := w026787 A B w with w428303
    have hpos : 0 < Int.gcd (u 0) (u 1) := by
      rw [Int.gcd_pos_iff]
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hu
      ext i; fin_cases i <;> simp [hcon.1, hcon.2]
    set h := Int.gcd (u 0) (u 1) with hh
    have hdvd : ∀ i, (h : ℤ) ∣ u i := by
      intro i; fin_cases i
      · exact Int.gcd_dvd_left ..
      · exact Int.gcd_dvd_right ..
    have w767044 : (h : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨g ^ 4 * h, fun i ↦ u i / h, ?_,
      mul_ne_zero (pow_ne_zero _ hg0) (by exact_mod_cast hpos.ne'), ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', w731111, w559878]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, Int.mul_ediv_cancel' (hdvd i)]
    · exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hpos)
    · refine ⟨(h : ℚ)⁻¹ * r ^ 4 * t⁻¹, by simp [w767044, hr, ht], ?_⟩
      have h2 : (2 ^ (m + 1)) • P = 2 • (2 ^ m) • P := by rw [pow_succ', mul_smul]
      rw [h2, w717004]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Int.cast_div (hdvd i) w767044, hcast i, Int.cast_natCast]
      field_simp
    · intro p hp w729210 w523213 hpg
      have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases w903077.dvd_or_dvd hpg with h1 | h1
      · exact hgp p hp w729210 w523213 (w903077.dvd_of_dvd_pow h1)
      · refine hN A B hD p hp w729210 ((2 ^ m) • P) (w523213 m) (w 0) (w 1) hw ⟨r, ?_⟩ ?_
        · rw [← hwr]; ext i; fin_cases i <;> rfl
        · rw [show ![w 0, w 1] = w by ext i; fin_cases i <;> rfl]
          exact h1

private lemma w795696 (hD : w160820 A B ≠ 0) (hF : w657579) (hN : w781043)
    (P : w131508 A B) (v : Fin 2 → ℤ) (w573381 : IsCoprime (v 0) (v 1)) (s : ℚ) (hs : s ≠ 0)
    (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    Int.gcd ((w026787 A B)^[m] v 0) ((w026787 A B)^[m] v 1) ≠ 0 ∧
    Real.log ‖(w026787 A B)^[m] v‖ =
      Real.log (Int.gcd ((w026787 A B)^[m] v 0) ((w026787 A B)^[m] v 1) : ℝ) +
        ((2 ^ m) • P).naiveHeight ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ w116991 p ((2 ^ i) • P)) →
      padicValNat p (Int.gcd ((w026787 A B)^[m] v 0) ((w026787 A B)^[m] v 1)) = 0 := by
  obtain ⟨g, w, w731111, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := w653406 hD hF hN P v w573381 s hs hvs m
  have hc : Int.gcd ((w026787 A B)^[m] v 0) ((w026787 A B)^[m] v 1) = g.natAbs := by
    rw [w731111, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one.mp hw, mul_one]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact not_isCoprime_zero_zero hw
  rw [hc]
  refine ⟨Int.natAbs_ne_zero.mpr hg0, ?_, fun p hp w729210 w523213 ↦ padicValNat.eq_zero_of_not_dvd ?_⟩
  · rw [w731111, norm_smul, Real.log_mul (norm_ne_zero_iff.mpr hg0) (norm_ne_zero_iff.mpr hw0),
      w647181 _ w hw r hr hwr, Int.norm_eq_abs]
    simp
  · intro hdvd
    exact hgp p hp w729210 w523213 (Int.natCast_dvd.mpr hdvd)

private lemma w167075 {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) (hp : ∀ p ∈ S, p.Prime) :
    Real.log n = ∑ p ∈ S, (padicValNat p n : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun p hpS ↦ by rw [Nat.factorization_def n (hp p hpS)]
  · intro p hpS hpn
    rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hpn (Nat.mem_primeFactors.mpr
      ⟨hp p hpS, hd, hn⟩)]
    simp

private lemma w142959 (j : ℕ) :
    ((4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 : ℕ) : ℝ) =
      (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 := by
  have hq : 1 ≤ 4 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
    Nat.cast_sub hq]
  push_cast
  ring

private lemma w125377 (A B : ℤ) : Real.log 2 ≤ w444119 A B :=
  Real.log_le_log two_pos (le_max_right _ _)

private lemma w835196 (A B : ℤ) :
    Real.log ((4 * w160820 A B).natAbs : ℝ) ≤ 8 * w444119 A B := by
  set X : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 with hX
  have w513829 : w444119 A B = Real.log X := rfl
  have h1 : |(A : ℝ) ^ 3| ≤ X := by
    rw [abs_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX2 : 2 ≤ X := le_max_right _ _
  have hM : ((4 * w160820 A B).natAbs : ℝ) ≤ 2 ^ 7 * X := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast [w160820]
    obtain ⟨w984677, h1b⟩ := abs_le.mp h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (B : ℝ)]
  rcases eq_or_ne (4 * w160820 A B).natAbs 0 with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
    have := w125377 A B
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hpos : (0 : ℝ) < (4 * w160820 A B).natAbs := by exact_mod_cast Nat.pos_of_ne_zero h0
  calc Real.log ((4 * w160820 A B).natAbs : ℝ) ≤ Real.log (2 ^ 7 * X) := Real.log_le_log hpos hM
    _ = 7 * Real.log 2 + w444119 A B := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, w513829]; push_cast; ring
    _ ≤ 8 * w444119 A B := by linarith [w125377 A B]

private lemma w355891 (A B : ℤ) (j : ℕ) :
    Real.log ((4 ^ j).factorial : ℝ) ≤ 2 * 4 ^ j * j * w444119 A B := by
  have hf : ((4 ^ j).factorial : ℝ) ≤ ((4 : ℝ) ^ j) ^ (4 ^ j) := by
    exact_mod_cast Nat.factorial_le_pow (4 ^ j)
  have hpos : (0 : ℝ) < (4 ^ j).factorial := by exact_mod_cast Nat.factorial_pos _
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have w513829 := w125377 A B
  calc Real.log ((4 ^ j).factorial : ℝ) ≤ Real.log (((4 : ℝ) ^ j) ^ (4 ^ j)) :=
        Real.log_le_log hpos hf
    _ = 4 ^ j * j * (2 * Real.log 2) := by
      rw [Real.log_pow, Real.log_pow, h4]; push_cast; ring
    _ ≤ 4 ^ j * j * (2 * w444119 A B) := by gcongr
    _ = 2 * 4 ^ j * j * w444119 A B := by ring

private lemma w826415 (C : ℝ) (hC : w003640) (hF : w657579)
    (hN : w781043) (w899486 : w789631 C) (hL : w550305)
    (w449987 : w941190) (hDiv : w759418) :
    w664018 (26 + 3 * C) := by
  intro A B hD j hj P hP hinj T hT
  choose v w599306 s hs hvs using fun b ↦ w212412 (P b)
  have w961853 : ∀ b, v b ≠ 0 := fun b h0 ↦ not_isCoprime_zero_zero (by simpa [h0] using w599306 b)
  have hnp : ∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1 := by
    intro b b' hbb' heq
    apply hbb'
    apply hinj
    obtain ⟨x, hx⟩ := w035196 (hP b)
    obtain ⟨x', hx'⟩ := w035196 (hP b')
    have e0 := congrFun (hvs b) 0
    have e1 := congrFun (hvs b) 1
    have w235375 := congrFun (hvs b') 0
    have w791086 := congrFun (hvs b') 1
    simp only [hx, hx', Pi.smul_apply, smul_eq_mul] at e0 e1 w235375 w791086
    simp at e0 e1 w235375 w791086
    have hq : ((v b 0 * v b' 1 : ℤ) : ℚ) = ((v b' 0 * v b 1 : ℤ) : ℚ) := by rw [heq]
    push_cast at hq
    rw [e0, e1, w235375, w791086] at hq
    have hxx : x = x' :=
      mul_left_cancel₀ (mul_ne_zero (hs b) (hs b')) (by linear_combination hq)
    show (P b).xRep = (P b').xRep
    rw [hx, hx', hxx]
  have key : ∀ m, j ≤ m →
      ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
        Real.log ((4 ^ j).factorial : ℝ) +
          3 * j * 4 ^ j * Real.log ((4 * w160820 A B).natAbs : ℝ) +
          3 * j * 4 ^ j * C * w444119 A B +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) := by
    intro m hjm
    have hcf := fun b ↦ w795696 hD hF hN (P b) (v b) (w599306 b) (s b) (hs b) (hvs b) m
    set c : (Fin j → Fin 4) → ℕ :=
      fun b ↦ Int.gcd ((w026787 A B)^[m] (v b) 0) ((w026787 A B)^[m] (v b) 1) with hc
    have w557112 := w449987 A B hD j v w961853 hnp
    have w974735 := w899486 A B hD j m v hjm w961853
    have w800715 := fun p hp ↦ hL A B hD p hp j m v hjm w599306 w557112
    set w725573 := (w103294 A B j v).det with w437969
    set α : ℝ := ((4 : ℝ) ^ j - 1) / 4 ^ m with hα
    set nn : ℝ := (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 with hnn
    set N := w725573.natAbs with w902749
    set M := (4 * w160820 A B).natAbs with w357003
    have w646646 : M ≠ 0 := by simp [M, hD]
    have w595136 : N ≠ 0 := Int.natAbs_ne_zero.mpr w557112
    set S : Finset ℕ := N.primeFactors ∪ M.primeFactors ∪ T ∪
      Finset.univ.biUnion (fun b ↦ (c b).primeFactors) with hS
    have hSp : ∀ p ∈ S, p.Prime := by
      intro p hp
      simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ((h | h) | h) | ⟨b, h⟩
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
      · exact (hT p h).1
      · exact Nat.prime_of_mem_primeFactors h
    have hTS : T ⊆ S := fun p hp ↦ by simp [S, hp]
    have w160814 := w167075 w595136 (fun p hp ↦ by simp [S, hp]) hSp
    have w104236 := w167075 w646646 (fun p hp ↦ by simp [S, hp]) hSp
    have hlc : ∀ b, Real.log (c b) = ∑ p ∈ S, (padicValNat p (c b) : ℝ) * Real.log p :=
      fun b ↦ w167075 (hcf b).1 (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hp⟩)) hSp
    have hcard : (Finset.univ : Finset (Fin j → Fin 4)).card = 4 ^ j := by simp
    have w472461 : ∀ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) ≤ (padicValNat p N : ℝ) := by
      intro p hpS
      have hp := hSp p hpS
      have hM' : (0 : ℝ) ≤ 3 * j * 4 ^ j * (padicValNat p M : ℝ) := by positivity
      by_cases hpT : p ∈ T
      · obtain ⟨-, w729210, w105227, w523213⟩ := hT p hpT
        have hz : ∀ b, padicValNat p (c b) = 0 := fun b ↦ (hcf b).2.2 p hp w729210 (w523213 b)
        have w157548 := hDiv A B hD p hp w729210 w105227 j hj v
        have := Fact.mk hp
        have he : 4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 ≤ padicValNat p N := by
          rw [← padicValNat_dvd_iff_le w595136]
          have := Int.natAbs_dvd_natAbs.mpr w157548
          simpa [Int.natAbs_pow] using this
        have w681963 : nn ≤ (padicValNat p N : ℝ) := by
          rw [hnn, ← w142959]; exact_mod_cast he
        simp only [hpT, ↓reduceIte, hz, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
        linarith
      · have h1 := w800715 p hp
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at h1
        simp only [hpT, ↓reduceIte, zero_add]
        have e1 : (padicValInt p w725573 : ℝ) = padicValNat p N := rfl
        have e2 : (padicValInt p (4 * w160820 A B) : ℝ) = padicValNat p M := rfl
        rw [e1, e2] at h1
        push_cast at h1
        linarith
    have w800614 : ∀ p ∈ S, 0 ≤ Real.log p := fun p _ ↦ Real.log_natCast_nonneg p
    have hsum := Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (w472461 p hp) (w800614 p hp)
    have w926895 : ∑ p ∈ S, (if p ∈ T then nn else 0) * Real.log p = nn * ∑ p ∈ T, Real.log p := by
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS, Finset.mul_sum]
    have E2 : ∑ p ∈ S, (∑ b, α * (padicValNat p (c b) : ℝ)) * Real.log p =
        ∑ b, α * Real.log (c b) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hlc b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have w209888 : ∑ p ∈ S, (3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        3 * j * 4 ^ j * Real.log M := by
      rw [w104236, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hsplit : ∑ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        nn * ∑ p ∈ T, Real.log p + ∑ b, α * Real.log (c b) - 3 * j * 4 ^ j * Real.log M := by
      rw [← w926895, ← E2, ← w209888, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsplit, ← w160814] at hsum
    have w336709 : Real.log |(w725573 : ℝ)| = Real.log N := by
      rw [w902749, Nat.cast_natAbs, Int.cast_abs]
    have w608183 : ∑ b, (α * Real.log ‖(w026787 A B)^[m] (v b)‖ + 3 * j * C * w444119 A B) =
        ∑ b, α * Real.log (c b) +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) +
          3 * j * 4 ^ j * C * w444119 A B := by
      have hk : ∑ _b : Fin j → Fin 4, 3 * (j : ℝ) * C * w444119 A B =
          3 * j * 4 ^ j * C * w444119 A B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      rw [← hk, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [(hcf b).2.1, hα]
      ring
    rw [w336709, w608183] at w974735
    linarith
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin j → Fin 4))
    fun b _ ↦ (hC A B hD (P b)).const_mul ((4 : ℝ) ^ j - 1)
  have hfin := ge_of_tendsto (hlim.const_add (Real.log ((4 ^ j).factorial : ℝ) +
      3 * j * 4 ^ j * Real.log ((4 * w160820 A B).natAbs : ℝ) +
      3 * j * 4 ^ j * C * w444119 A B)) (eventually_atTop.2 ⟨j, key⟩)
  rw [← Finset.mul_sum] at hfin
  have hM := w835196 A B
  have hM' : 3 * (j : ℝ) * 4 ^ j * Real.log ((4 * w160820 A B).natAbs : ℝ) ≤
      3 * j * 4 ^ j * (8 * w444119 A B) :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  have w618006 := w355891 A B j
  linarith

theorem w029883 : w128735 := by
  intro hC hF _ hU hL w449987 hDiv hN
  have h := w826415 _ hC hF hN hU hL w449987 hDiv
  have e : ((w768326 : ℕ) : ℝ) = 26 + 3 * (w240736 : ℝ) := by
    norm_num [w768326, w240736]
  rw [e]
  exact h

end w387988
