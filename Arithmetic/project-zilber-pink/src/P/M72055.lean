module
public import P.M67128
public import P.M51302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

namespace w368653

open Classical in
def w628546 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) : OnePoint K :=
  if (g 0 0 : K) = 0 then OnePoint.infty else ((-(g 0 1 : K) / (g 0 0 : K) : K) : OnePoint K)

theorem w559758 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) :
    w377981 g (w904492.v749107 (w628546 (K := K) g)) = 0 := by
  unfold w628546
  split_ifs with h
  · simp [w904492.v749107, w377981, h]
  · simp only [w904492.v749107, w377981]
    simp only [OnePoint.elim_some]
    field_simp
    ring

theorem w689313 {K : Type} [Field K] {g h : Matrix (Fin 2) (Fin 2) ℤ} {x : K × K}
    (hx : x ≠ 0) (hg : w377981 g x = 0) (hh : w377981 h x = 0) :
    ((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : K) = 0 := by
  unfold w377981 at hg hh
  push_cast
  have h1 : ((g 0 0 : K) * h 0 1 - g 0 1 * h 0 0) * x.1 = 0 := by
    linear_combination (h 0 1 : K) * hg - (g 0 1 : K) * hh
  have h2 : ((g 0 0 : K) * h 0 1 - g 0 1 * h 0 0) * x.2 = 0 := by
    linear_combination (g 0 0 : K) * hh - (h 0 0 : K) * hg
  by_contra w713276
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left w713276
  · exact (mul_eq_zero.1 h2).resolve_left w713276

theorem w229613 {k : ℕ} {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) :
    Function.Injective fun v => w628546 (K := ℚ) (w858857 v) := by
  intro v w hvw
  by_contra w713276
  apply hap w713276
  have hw : w377981 (w858857 w) (w904492.v749107 (w628546 (K := ℚ) (w858857 v))) = 0 := by
    rw [show w628546 (K := ℚ) (w858857 v) = w628546 (w858857 w) from hvw]
    exact w559758 (w858857 w)
  exact_mod_cast w689313 (w904492.w420380 _) (w559758 (w858857 v)) hw

theorem w956802 {K : Type} [Field K] {M : w322504.{0} K} {z : M.F} {R : ℕ} (h : w322661 z 1 R) :
    w904492.w327685 z R :=
  ⟨fun a => by simpa using h.1 a, h.2.1, h.2.2 _ (by linarith)⟩

theorem w260403 {L : Type*} [w694147 L] (hm : v296260 L = 1) {z : w560912 L} {R : ℝ} (h : w032032 z R) :
    0 ≤ R := by
  by_contra hR
  push Not at hR
  have e : (⊥ : L) = ⊤ := (h.2 (-R) (by linarith)).symm.trans h.1
  have w573381 := hm
  rw [v296260, ← e, w694147.val_bot] at w573381
  norm_num at w573381

theorem w197660 (ω : v052466) {N : ℤ} (hN : N ≠ 0) :
    ω.w953472 (Real.log |N| / ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ N := by
  classical
  have hsum : ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0) * Real.log (P : ℕ) ≤ Real.log |N| := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hpos : ∀ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N), ((P : ℕ) : ℝ) ≠ 0 :=
      fun P _ => by exact_mod_cast P.2.ne_zero
    rw [← Real.log_prod hpos]
    have hdvd : (∏ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N), (P : ℕ)) ∣ N.natAbs := by
      have w102701 := Finset.prod_image (s := ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N))
        (f := fun p : ℕ => p) (g := fun P : Nat.Primes => (P : ℕ)) (fun P _ Q _ h => Subtype.ext h)
      simp only at w102701
      rw [← w102701]
      refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
      · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp
        exact P.2.prime
      · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hp
        exact Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hN) hdvd
    apply Real.log_le_log
    · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
    · have habs : ((N.natAbs : ℕ) : ℝ) = |(N : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]
      exact_mod_cast hle
  have key := ω.w965994 (fun P => if ((P : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0)
    (fun P => by split_ifs <;> norm_num) one_pos hsum
  refine v052466.w953472.mono ω key (by rw [one_mul]) fun P _ h => ?_
  intro hd
  simp [hd] at h

theorem w921558 {S δ Λ X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (hX : X ≤ 10 ^ 5 * S ^ 7) : X / Λ ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : X / Λ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 :=
    calc X / Λ ≤ 10 ^ 5 * S ^ 7 / Λ := by gcongr
      _ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 := by gcongr
  have w390162 : (3 * 10 ^ 5 : ℝ) ≤ S ^ 12 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 12)
  have h2 : 10 ^ 5 * S ^ 7 / S ^ 20 ≤ 1 / S / 3 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right w390162 (le_of_lt (pow_pos hS0 8))
    calc 10 ^ 5 * S ^ 7 * (S * 3) = 3 * 10 ^ 5 * S ^ 8 := by ring
      _ ≤ S ^ 12 * S ^ 8 := this
      _ = 1 * S ^ 20 := by ring
  linarith [div_le_div_of_nonneg_right hδ (by norm_num : (0 : ℝ) ≤ 3)]

theorem w983261 {t : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (h : v232916 t ≤ H) (i j : Fin 2) :
    |(t i j : ℝ)| ≤ H := by
  have h1 : (t i j).natAbs ≤ v232916 t := by
    unfold v232916
    exact Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  have h2 : |(t i j : ℝ)| = ((t i j).natAbs : ℝ) := by simp [Nat.cast_natAbs, Int.cast_abs]
  rw [h2]
  exact_mod_cast h1.trans h

theorem w210682 {t : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (h : v232916 t ≤ H) {i j : Fin 2}
    (w713276 : t i j ≠ 0) : Real.log |(t i j : ℝ)| ≤ Real.log H :=
  Real.log_le_log (abs_pos.2 (by exact_mod_cast w713276)) (w983261 h i j)

theorem w618930 {g h : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (hH : 1 ≤ H) (hg : v232916 g ≤ H)
    (hh : v232916 h ≤ H) (w713276 : g 0 0 * h 0 1 - g 0 1 * h 0 0 ≠ 0) :
    Real.log |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ 1 + 2 * Real.log H := by
  have w152520 : (0 : ℝ) < H := by exact_mod_cast hH
  have hb : |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ 2 * (H : ℝ) ^ 2 := by
    push_cast
    have e1 := w983261 hg 0 0
    have e2 := w983261 hh 0 1
    have w694113 := w983261 hg 0 1
    have w033666 := w983261 hh 0 0
    calc |(g 0 0 : ℝ) * h 0 1 - g 0 1 * h 0 0| ≤ |(g 0 0 : ℝ) * h 0 1| + |(g 0 1 : ℝ) * h 0 0| :=
          abs_sub _ _
      _ = |(g 0 0 : ℝ)| * |(h 0 1 : ℝ)| + |(g 0 1 : ℝ)| * |(h 0 0 : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ H * H + H * H := by gcongr
      _ = 2 * (H : ℝ) ^ 2 := by ring
  calc Real.log |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ Real.log (2 * (H : ℝ) ^ 2) :=
        Real.log_le_log (abs_pos.2 (by exact_mod_cast w713276)) hb
    _ = Real.log 2 + 2 * Real.log H := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
    _ ≤ 1 + 2 * Real.log H := by linarith [Real.log_two_lt_d9]

theorem w287696 {S δ Λ k R X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (ha0 : 0 < k * R) (ha : k * R ≤ S) (hX : X ≤ 5000 * S ^ 3) :
    2 * k * R * X / (δ ^ 2 / (4 * k * R) * Λ) ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e : 2 * k * R * X / (δ ^ 2 / (4 * k * R) * Λ) = 2 * (k * R) * X * (4 * (k * R) / δ ^ 2) / Λ := by
    field_simp
  rw [e]
  apply w921558 hS hδ hΛ
  have w749463 : 1 ≤ S * δ := by
    rw [div_le_iff₀ hS0] at hδ
    linarith
  have hc0 : 0 ≤ 4 * (k * R) / δ ^ 2 := by positivity
  have hc : 4 * (k * R) / δ ^ 2 ≤ 4 * S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ (S * δ) ^ 2 := one_le_pow₀ w749463
    nlinarith
  have hb : 2 * (k * R) * X ≤ 10 ^ 4 * S ^ 4 := by
    have h1 : 2 * (k * R) * X ≤ 2 * (k * R) * (5000 * S ^ 3) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have h2 : 2 * (k * R) * (5000 * S ^ 3) ≤ 2 * S * (5000 * S ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  calc 2 * (k * R) * X * (4 * (k * R) / δ ^ 2) ≤ 10 ^ 4 * S ^ 4 * (4 * (k * R) / δ ^ 2) :=
        mul_le_mul_of_nonneg_right hb hc0
    _ ≤ 10 ^ 4 * S ^ 4 * (4 * S ^ 3) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 * 10 ^ 4 * S ^ 7 := by ring
    _ ≤ 10 ^ 5 * S ^ 7 := by nlinarith [pow_pos hS0 7]

end w368653

end w883580
