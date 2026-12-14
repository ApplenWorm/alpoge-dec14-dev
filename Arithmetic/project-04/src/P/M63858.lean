module
public import P.M19468

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def w151638 (f : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq, HahnSeries.mem_support] at hn ⊢
    exact right_ne_zero_of_mul hn

private theorem w526548 (f : LaurentSeries ℂ) (n : ℤ) : (w151638 f).coeff n = n * f.coeff n :=
  rfl

private theorem w011842 (f : LaurentSeries ℂ) : (w151638 f).support ⊆ f.support :=
  fun n hn => by
    rw [HahnSeries.mem_support, w526548] at hn
    exact (HahnSeries.mem_support _ _).2 (right_ne_zero_of_mul hn)

private theorem w519153 (f g : LaurentSeries ℂ) : w151638 (f + g) = w151638 f + w151638 g := by
  ext n
  simp only [w526548, HahnSeries.coeff_add, mul_add]

private theorem w311372 (c : ℂ) (f : LaurentSeries ℂ) (n : ℤ) :
    (algebraMap ℂ (LaurentSeries ℂ) c * f).coeff n = c * f.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem w545421 (c : ℂ) (f : LaurentSeries ℂ) :
    w151638 (algebraMap ℂ (LaurentSeries ℂ) c * f) = algebraMap ℂ (LaurentSeries ℂ) c * w151638 f := by
  ext n
  rw [w526548, w311372, w311372, w526548]
  ring

private theorem w297438 : w151638 1 = 0 := by
  ext n
  rw [w526548, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h <;> simp [h]

private theorem w881745 (f g : LaurentSeries ℂ) :
    w151638 (f * g) = w151638 f * g + f * w151638 g := by
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' f.isPWO_support (w011842 f),
    HahnSeries.coeff_mul_right' g.isPWO_support (w011842 g), w526548,
    HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w842588 hij => ?_
  obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  rw [w526548, w526548, ← hsum]
  push_cast
  ring

private theorem w186142 (f : LaurentSeries ℂ) : (w151638 f).coeff 0 = 0 := by
  simp [w526548]

private theorem w187121 (J : LaurentSeries ℂ) (n : ℕ) :
    J * w151638 (J ^ n) = (n : LaurentSeries ℂ) * (J ^ n * w151638 J) := by
  induction n with
  | zero => simp [w297438]
  | succ n ih =>
    rw [pow_succ, w881745]
    push_cast
    linear_combination J * ih

private theorem w765655 (k : ℕ) (x : LaurentSeries ℂ) (n : ℤ) :
    ((k : LaurentSeries ℂ) * x).coeff n = k * x.coeff n := by
  rw [← nsmul_eq_mul, HahnSeries.coeff_smul, nsmul_eq_mul]

private theorem w383726 {J : LaurentSeries ℂ} (w513829 : J ≠ 0) (k a : ℕ) :
    (J ^ k * w151638 (J ^ a)).coeff 0 = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [w297438]
  have key : ((k + a : ℕ) : LaurentSeries ℂ) * (J ^ k * w151638 (J ^ a)) =
      (a : LaurentSeries ℂ) * w151638 (J ^ (k + a)) := by
    refine mul_left_cancel₀ w513829 ?_
    linear_combination ((k + a : ℕ) : LaurentSeries ℂ) * J ^ k * w187121 J a -
      (a : LaurentSeries ℂ) * w187121 J (k + a)
  have := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) key
  simp only [w765655, w186142, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (by omega : k + a ≠ 0))

private theorem w671087 {J : LaurentSeries ℂ} (w513829 : J ≠ 0)
    (P : Polynomial ℂ) (k : ℕ) : (J ^ k * w151638 (Polynomial.aeval J P)).coeff 0 = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, w519153, mul_add, HahnSeries.coeff_add, hP, hQ, add_zero]
  | monomial a c =>
    rw [Polynomial.aeval_monomial, w545421, mul_left_comm, w311372,
      w383726 w513829, mul_zero]

private theorem w548430 {x : LaurentSeries ℂ} {a n : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hn : n ∈ x.support) : a ≤ n := by
  by_contra h
  exact (HahnSeries.mem_support _ _).1 hn (hx n (not_le.1 h))

private theorem w913292 {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) {n : ℤ} (hn : n < a + b) : (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun w842588 hij => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
  have := w548430 hx h1
  have := w548430 hy h2
  omega

private theorem w212113 {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun w842588 hij w713276 => ?_) (fun hab => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
    have := w548430 hx h1
    have := w548430 hy h2
    exact absurd (Prod.ext (by omega) (by omega)) w713276
  · by_cases ha : x.coeff a = 0
    · rw [ha, zero_mul]
    by_cases hb : y.coeff b = 0
    · rw [hb, mul_zero]
    exact absurd (Finset.mem_antidiagonal.2 ⟨(HahnSeries.mem_support _ _).2 ha,
      (HahnSeries.mem_support _ _).2 hb, rfl⟩) hab

private theorem v692861 {J : LaurentSeries ℂ} (w513829 : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (a : ℕ) :
    (J ^ a).coeff (-(a : ℤ)) = 1 ∧ ∀ n < -(a : ℤ), (J ^ a).coeff n = 0 := by
  induction a with
  | zero =>
    refine ⟨by simp, fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs with h0
    · exact absurd h0 (by omega)
    · rfl
  | succ a ih =>
    rw [pow_succ]
    refine ⟨?_, fun n hn => w913292 ih.2 hJ' (by omega)⟩
    have e : -((a + 1 : ℕ) : ℤ) = -(a : ℤ) + -1 := by push_cast; ring
    rw [e, w212113 ih.2 hJ', ih.1, w513829, one_mul]

private theorem w559036 (J : LaurentSeries ℂ) (a : ℕ) (c : ℂ) (n : ℤ) :
    (w151638 (Polynomial.aeval J (Polynomial.monomial a c))).coeff n = c * (n * (J ^ a).coeff n) := by
  rw [Polynomial.aeval_monomial, w526548, w311372]
  ring

private theorem w716661 {J : LaurentSeries ℂ} (w513829 : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (N : ℕ) :
    ∀ h : LaurentSeries ℂ, (∀ k : ℕ, (J ^ k * h).coeff 0 = 0) → (∀ n < -(N : ℤ), h.coeff n = 0) →
      ∃ P : Polynomial ℂ, w151638 (Polynomial.aeval J P) = h := by
  have w632629 : J ≠ 0 := fun h0 => by simp [h0] at w513829
  induction N with
  | zero =>
    intro h hh w800715
    refine ⟨0, ?_⟩
    rw [map_zero]
    by_contra w713276
    have hne' : h ≠ 0 := fun h0 => w713276 (by
      rw [h0]; ext n; rw [w526548, HahnSeries.coeff_zero, mul_zero])
    have hm : h.coeff h.order ≠ 0 :=
      HahnSeries.leadingCoeff_eq (x := h) ▸ HahnSeries.leadingCoeff_ne_zero.2 hne'
    have h0 : h.coeff 0 = 0 := by simpa using hh 0
    have hpos : 0 < h.order := by
      rcases lt_trichotomy h.order 0 with h1 | h1 | h1
      · exact absurd (w800715 _ (by simpa using h1)) hm
      · exact absurd (h1 ▸ h0) hm
      · exact h1
    have key := w212113 (y := h) (b := h.order) (v692861 w513829 hJ' h.order.toNat).2
      (fun m hm' => HahnSeries.coeff_eq_zero_of_lt_order hm')
    rw [(v692861 w513829 hJ' h.order.toNat).1, one_mul, Int.toNat_of_nonneg hpos.le,
      neg_add_cancel] at key
    exact hm (key ▸ hh h.order.toNat)
  | succ N ih =>
    intro h hh w800715
    obtain ⟨c, hc⟩ : ∃ c, h.coeff (-((N + 1 : ℕ) : ℤ)) = c := ⟨_, rfl⟩
    set Q : Polynomial ℂ := Polynomial.monomial (N + 1) (-(c / (N + 1)))
    obtain ⟨P, hP⟩ := ih (h - w151638 (Polynomial.aeval J Q))
      (fun k => by
        rw [mul_sub, HahnSeries.coeff_sub, hh, w671087 w632629, sub_zero])
      (fun n hn => by
        rw [HahnSeries.coeff_sub, w559036]
        rcases lt_or_eq_of_le (show n ≤ -((N + 1 : ℕ) : ℤ) by omega) with h1 | h1
        · rw [w800715 n h1, (v692861 w513829 hJ' (N + 1)).2 n h1]
          ring
        · rw [h1, hc, (v692861 w513829 hJ' (N + 1)).1]
          have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
          push_cast
          field_simp
          ring)
    exact ⟨P + Q, by rw [map_add, w519153, hP, sub_add_cancel]⟩

theorem w947258 {J h : LaurentSeries ℂ} (w513829 : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (hh : ∀ k : ℕ, (J ^ k * h).coeff 0 = 0) :
    ∃ P : Polynomial ℂ, ∀ n : ℤ, h.coeff n = n * (Polynomial.aeval J P).coeff n := by
  obtain ⟨P, hP⟩ := w716661 w513829 hJ' (-h.order).toNat h hh
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  exact ⟨P, fun n => by rw [← hP, w526548]⟩

end w387988
