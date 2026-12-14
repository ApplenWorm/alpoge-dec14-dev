module

public import P.M88766
public import Mathlib.Analysis.Complex.ExponentialBounds
public import P.M05791

@[expose] public section

noncomputable section

open scoped BigOperators

namespace w920300

open w117248

variable {G : Type*} [Group G] [Fintype G]

def v758983 (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) : G → ℝ → ℝ := fun τ u =>
  if L ≤ ⌊u / η'⌋ * η' ∧ (⌊u / η'⌋ + 1) * η' ≤ 2 * L then
    n - max (F τ (⌊u / η'⌋ * η' - L)) (F τ ((⌊u / η'⌋ + 1) * η' - L))
  else 0

def w548596 (η' : ℝ) : ℕ := ⌊Real.log 2 / η'⌋₊

def w151171 (η' L : ℝ) : ℕ := ⌈L / (η' * w548596 η')⌉₊ + 1

def w383082 (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ) : G → ℝ → ℝ := fun τ u =>
  if ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ) = i then v758983 η' L n F τ u else 0

private theorem w843565 {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ} (hη : 0 < η') (τ : G) (k : ℤ) :
    v758983 η' L n F τ ((k : ℝ) * η') = if L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L then
      (n : ℝ) - max (F τ ((k : ℝ) * η' - L)) (F τ (((k : ℝ) + 1) * η' - L)) else 0 := by
  simp only [v758983, w268847 hη]

section Block

variable {η' l L : ℝ} {n J : ℕ} {F : G → ℝ → ℝ}

theorem w842339 (hFn : ∀ τ u, F τ u ≤ n) (τ : G) (u : ℝ) : 0 ≤ v758983 η' L n F τ u := by
  simp only [v758983]
  split_ifs
  · exact sub_nonneg.2 (max_le (hFn τ _) (hFn τ _))
  · exact le_rfl

theorem w287663 (hF0 : ∀ τ u, 0 ≤ F τ u) (τ : G) (u : ℝ) : v758983 η' L n F τ u ≤ n := by
  simp only [v758983]
  split_ifs
  · exact sub_le_self _ ((hF0 τ _).trans (le_max_left _ _))
  · exact Nat.cast_nonneg n

theorem w693939 (hη : 0 < η') (τ : G) {u : ℝ} (hu : u < L ∨ 2 * L ≤ u) : v758983 η' L n F τ u = 0 := by
  simp only [v758983]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  obtain ⟨c1, c2⟩ := w138201 hη u
  rcases hu with hu | hu <;> linarith

theorem w248416 (hη : 0 < η') (τ : G) : w425501 η' (v758983 η' L n F τ) := by
  intro u
  simp only [v758983, w000130 hη]

theorem w458102 (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n) (w804405 : ∀ τ u, ∃ m : ℕ, F τ u = m)
    (τ : G) (u : ℝ) : ∃ m : ℕ, v758983 η' L n F τ u = m := by
  simp only [v758983]
  split_ifs
  · obtain ⟨m1, hm1⟩ := w804405 τ (⌊u / η'⌋ * η' - L)
    obtain ⟨w066881, w304552⟩ := w804405 τ ((⌊u / η'⌋ + 1) * η' - L)
    have h1 : (m1 : ℝ) ≤ n := by rw [← hm1]; exact hFn τ _
    have h2 : (w066881 : ℝ) ≤ n := by rw [← w304552]; exact hFn τ _
    have hmax : max m1 w066881 ≤ n := max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
    refine ⟨n - max m1 w066881, ?_⟩
    rw [hm1, w304552, Nat.cast_sub hmax, Nat.cast_max]
  · exact ⟨0, by simp⟩

theorem w484274 (hη : 0 < η') (hFn : ∀ τ u, F τ u ≤ n) (w744766 : ∀ τ, w425501 η' (F τ)) (τ : G) (u : ℝ) :
    F τ u + v758983 η' L n F τ (u + L) ≤ n := by
  simp only [v758983]
  split_ifs with h
  · obtain ⟨c1, c2⟩ := w138201 hη (u + L)
    have hs := w175772 hη (w744766 τ) (a := (⌊(u + L) / η'⌋ : ℝ) * η' - L) (u := u)
      (by linarith) (by linarith)
    have e : (⌊(u + L) / η'⌋ : ℝ) * η' - L + η' = ((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L := by ring
    rw [e] at hs
    rcases hs with hs | hs
    · rw [hs]
      linarith [le_max_left (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
    · rw [hs]
      linarith [le_max_right (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
  · rw [add_zero]
    exact hFn τ u

private theorem w347645 (hη : 0 < η') (hl : 0 ≤ l) (w717807 : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (w744766 : ∀ τ, w425501 η' (F τ))
    (w513829 : ∀ τ, w812168 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    (n : ℝ) * L - (∫ u in (0 : ℝ)..l, F τ u) - n * η' * (J + 4) ≤ ∫ u in L..2 * L, v758983 η' L n F τ u := by
  have w735763 := w513829 τ
  unfold w812168 at w735763
  obtain ⟨w442744, w504469⟩ : ∃ w442744 : Finset ℤ, w442744 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← w504469] at w735763
  obtain ⟨B, w332491⟩ : ∃ B : Finset ℤ,
      B = insert ⌊L / η'⌋ (insert ⌊2 * L / η'⌋ (w442744.image (· - ⌊-L / η'⌋))) := ⟨_, rfl⟩
  have hBc : (B.card : ℝ) ≤ J + 4 := by
    have h1 : B.card ≤ w442744.card + 2 := by
      rw [w332491]
      exact w966599 _ _ _ _
    have h2 : B.card ≤ J + 4 := by omega
    exact_mod_cast h2
  have w115941 : Measurable (F τ) := w626400 (w744766 τ)
  have w967351 : IntervalIntegrable (fun u => F τ (u - L)) MeasureTheory.volume L (2 * L) :=
    w718148 (w115941.comp (measurable_id.sub_const L)) n
      (fun u => by show |F τ (u - L)| ≤ n; rw [abs_of_nonneg (hF0 τ _)]; exact hFn τ _) _ _
  have ib : IntervalIntegrable (fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      MeasureTheory.volume L (2 * L) :=
    w718148 (w626400 (η' := η') (f := fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      (fun u => by simp only [w000130 hη])) 1 (fun u => by split_ifs <;> norm_num) _ _
  have w530770 : IntervalIntegrable (v758983 η' L n F τ) MeasureTheory.volume L (2 * L) :=
    w718148 (w626400 (w248416 hη τ)) n
      (fun u => by rw [abs_of_nonneg (w842339 hFn τ u)]; exact w287663 hF0 τ u) _ _
  have w167635 : ∀ u ∈ Set.Icc L (2 * L),
      ((n : ℝ) - F τ (u - L)) - n * (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ v758983 η' L n F τ u := by
    intro u hu
    by_cases hk : ⌊u / η'⌋ ∈ B
    · rw [if_pos hk, mul_one]
      linarith [hF0 τ (u - L), w842339 (η' := η') (L := L) hFn τ u]
    · rw [if_neg hk, mul_zero, sub_zero]
      rw [w332491] at hk
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hk
      obtain ⟨w578897, w053627, w809222⟩ := hk
      obtain ⟨c1, c2⟩ := w138201 hη u
      have lo : ⌊L / η'⌋ ≤ ⌊u / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.1 hη.le)
      have hi : ⌊u / η'⌋ ≤ ⌊2 * L / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.2 hη.le)
      have lo' : ⌊L / η'⌋ + 1 ≤ ⌊u / η'⌋ := by omega
      have hi' : ⌊u / η'⌋ + 1 ≤ ⌊2 * L / η'⌋ := by omega
      obtain ⟨w596686, w800731⟩ := w198703 hη lo' hi'
      have hnj : F τ ((⌊u / η'⌋ : ℝ) * η' - L) = F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L) := by
        by_contra w713276
        refine w809222 (⌊u / η'⌋ + ⌊-L / η'⌋) ?_ (by ring)
        rw [w504469]
        exact w095290 hη hFs τ (w901428 hη (w744766 τ) L _ w713276)
      simp only [v758983]
      rw [if_pos ⟨w596686, w800731⟩]
      rcases w175772 hη (w744766 τ) (a := (⌊u / η'⌋ : ℝ) * η' - L) (u := u - L)
        (by linarith) (by linarith) with h | h
      · have w978027 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, ← hnj, max_self]
        linarith
      · have e : (⌊u / η'⌋ : ℝ) * η' - L + η' = ((⌊u / η'⌋ : ℝ) + 1) * η' - L := by ring
        rw [e] at h
        have w978027 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, hnj, max_self]
        linarith
  have hmono := intervalIntegral.integral_mono_on (by linarith : L ≤ 2 * L)
    ((intervalIntegrable_const.sub w967351).sub (ib.const_mul (n : ℝ))) w530770 w167635
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub w967351) (ib.const_mul (n : ℝ)),
    intervalIntegral.integral_sub intervalIntegrable_const w967351, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hshift : ∫ u in L..2 * L, F τ (u - L) = ∫ u in (0 : ℝ)..l, F τ u :=
    w738436 (w744766 τ) (M := n) (fun u => by rw [abs_of_nonneg (hF0 τ u)]; exact hFn τ u)
      (fun u hu => hFs τ u (Or.inr hu)) w717807
  have w741401 := w259480 hη (by linarith : L ≤ 2 * L) B
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlast : (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤
      n * η' * (J + 4) := by
    calc (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ n * (η' * B.card) :=
          mul_le_mul_of_nonneg_left w741401 hn
      _ ≤ n * (η' * (J + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBc hη.le) hn
      _ = n * η' * (J + 4) := by ring
  rw [hshift] at hmono
  linarith

theorem w701451 (hη : 0 < η') (hl : 0 ≤ l) (w717807 : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (w744766 : ∀ τ, w425501 η' (F τ))
    (w513829 : ∀ τ, w812168 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) :
    (Fintype.card G : ℝ) * n * L - v296260 l F - Fintype.card G * n * η' * (J + 4) ≤
      ∑ τ : G, ∫ u in L..2 * L, v758983 η' L n F τ u := by
  have hs := Finset.sum_le_sum (fun τ (_ : τ ∈ Finset.univ) =>
    w347645 hη hl w717807 hF0 hFn hFs w744766 w513829 τ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold v296260
  linarith

theorem w633632 (hη : 0 < η') (hl : 0 ≤ l) (w717807 : l ≤ L) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0)
    (w744766 : ∀ τ, w425501 η' (F τ)) (w513829 : ∀ τ, w812168 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    w812168 η' (v758983 η' L n F τ) (⌊L / η'⌋ - 1) (⌈2 * L / η'⌉ + 1) ≤ 2 * J + 4 := by
  have w735763 := w513829 τ
  unfold w812168 at w735763 ⊢
  obtain ⟨w442744, w504469⟩ : ∃ w442744 : Finset ℤ, w442744 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← w504469] at w735763
  refine (Finset.card_le_card (t := w442744.image (· - ⌊-L / η'⌋) ∪ w442744.image (· - ⌊-L / η'⌋ - 1) ∪
    {⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1}) ?_).trans ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, hk⟩ := hk
    have e := w843565 (L := L) (n := n) (F := F) hη τ (k + 1)
    push_cast at e
    rw [w843565 hη τ k, e] at hk
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hk with h1 h2 h2
    · by_cases hAB : F τ ((k : ℝ) * η' - L) = F τ (((k : ℝ) + 1) * η' - L)
      · have hBC : F τ (((k : ℝ) + 1) * η' - L) ≠ F τ (((k : ℝ) + 1 + 1) * η' - L) := by
          intro hBC
          apply hk
          rw [hAB, hBC]
        have hj := w901428 hη (w744766 τ) L (k + 1) (by push_cast; exact hBC)
        exact Or.inl (Or.inr ⟨k + 1 + ⌊-L / η'⌋, by rw [w504469]; exact w095290 hη hFs τ hj, by ring⟩)
      · exact Or.inl (Or.inl ⟨k + ⌊-L / η'⌋, by
          rw [w504469]; exact w095290 hη hFs τ (w901428 hη (w744766 τ) L k hAB), by ring⟩)
    · have := w471378 hη h1 h2
      right; right; omega
    · have := w784183 hη h1 h2
      right; left; omega
    · exact absurd rfl hk
  · have h1 := Finset.card_union_le (w442744.image (· - ⌊-L / η'⌋) ∪ w442744.image (· - ⌊-L / η'⌋ - 1))
      ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ)
    have h2 := Finset.card_union_le (w442744.image (· - ⌊-L / η'⌋)) (w442744.image (· - ⌊-L / η'⌋ - 1))
    have h3 := Finset.card_image_le (s := w442744) (f := (· - ⌊-L / η'⌋))
    have h4 := Finset.card_image_le (s := w442744) (f := (· - ⌊-L / η'⌋ - 1))
    have h5 : ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    omega

end Block

theorem w519570 {η' : ℝ} (hη : 0 < η') (w387727 : η' ≤ 1 / 10) :
    0 < w548596 η' ∧ η' * w548596 η' ≤ Real.log 2 := by
  have w463900 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1 : 1 ≤ Real.log 2 / η' := by rw [le_div_iff₀ hη]; linarith
  refine ⟨Nat.floor_pos.2 h1, ?_⟩
  have h2 : (w548596 η' : ℝ) ≤ Real.log 2 / η' := Nat.floor_le (le_trans zero_le_one h1)
  calc η' * (w548596 η' : ℝ) ≤ η' * (Real.log 2 / η') := mul_le_mul_of_nonneg_left h2 hη.le
    _ = Real.log 2 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hη.ne']

theorem w672787 {η' L : ℝ} (hη : 0 < η') (w387727 : η' ≤ 1 / 10) (hL : 2 ≤ L) :
    (w151171 η' L : ℝ) ≤ 3 * L := by
  obtain ⟨hW, -⟩ := w519570 hη w387727
  have w463900 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hWl : Real.log 2 / η' < (w548596 η' : ℝ) + 1 := Nat.lt_floor_add_one _
  have w017661 : (59 : ℝ) / 100 ≤ η' * w548596 η' := by
    have := (div_lt_iff₀ hη).1 hWl
    nlinarith
  have hc := Nat.ceil_lt_add_one
    (div_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ η' * w548596 η'))
  have hq : L / (η' * w548596 η') ≤ L / (59 / 100) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) w017661
  unfold w151171
  push_cast
  have : L / (59 / 100) = 100 / 59 * L := by ring
  linarith

section w828779

variable {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ}

theorem w771981 (hη : 0 < η') (w387727 : η' ≤ 1 / 10) (hL : 0 ≤ L) (τ : G) (u : ℝ) :
    ∑ i ∈ Finset.range (w151171 η' L), w383082 η' L n F i τ u = v758983 η' L n F τ u := by
  by_cases hp : v758983 η' L n F τ u = 0
  · rw [hp]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    unfold w383082
    split_ifs
    · exact hp
    · rfl
  · obtain ⟨hW, -⟩ := w519570 hη w387727
    have w660186 : L ≤ (⌊u / η'⌋ : ℝ) * η' ∧ ((⌊u / η'⌋ : ℝ) + 1) * η' ≤ 2 * L := by
      by_contra hc
      exact hp (by simp only [v758983]; rw [if_neg hc])
    have w937041 : (0 : ℤ) < (w548596 η' : ℤ) := by exact_mod_cast hW
    have hWr : (0 : ℝ) < (w548596 η' : ℝ) := by exact_mod_cast hW
    have w960916 : ⌈L / η'⌉ ≤ ⌊u / η'⌋ := Int.ceil_le.2 ((div_le_iff₀ hη).2 w660186.1)
    have w190203 : 0 ≤ (⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ) := Int.ediv_nonneg (by omega) w937041.le
    have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (w548596 η' : ℤ)
    have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) w937041.ne'
    have hqW : (w548596 η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ) : ℤ) : ℝ) ≤ L / η' := by
      have h1 : (w548596 η' : ℤ) * ((⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ)) ≤ ⌊u / η'⌋ - ⌈L / η'⌉ := by
        linarith
      have w860464 : (w548596 η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ) : ℤ) : ℝ) ≤
          (⌊u / η'⌋ : ℝ) - ⌈L / η'⌉ := by exact_mod_cast h1
      have h2 : L / η' ≤ (⌈L / η'⌉ : ℝ) := Int.le_ceil _
      have h3 : (⌊u / η'⌋ : ℝ) + 1 ≤ 2 * L / η' := (le_div_iff₀ hη).2 w660186.2
      have h4 : 2 * L / η' = 2 * (L / η') := by ring
      linarith
    have w890949 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ) : ℤ) : ℝ) ≤ L / (η' * w548596 η') := by
      rw [← div_div, le_div_iff₀ hWr, mul_comm]
      exact hqW
    have hmem : ((⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ)).toNat ∈ Finset.range (w151171 η' L) := by
      rw [Finset.mem_range]
      unfold w151171
      have h5 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ)).toNat : ℝ) ≤ ⌈L / (η' * w548596 η')⌉₊ := by
        have w911673 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ)).toNat : ℝ) =
            (((⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg w190203
        rw [w911673]
        exact w890949.trans (Nat.le_ceil _)
      have h7 : ((⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ)).toNat ≤ ⌈L / (η' * w548596 η')⌉₊ := by
        exact_mod_cast h5
      omega
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · unfold w383082
      rw [if_pos ⟨w960916, (Int.toNat_of_nonneg w190203).symm⟩]
    · intro i _ hi
      unfold w383082
      rw [if_neg]
      rintro ⟨-, h⟩
      apply hi
      rw [h]
      simp

theorem w063188 (hη : 0 < η') (i : ℕ) (τ : G) : w425501 η' (w383082 η' L n F i τ) := by
  intro u
  simp only [w383082, v758983, w000130 hη]

theorem w319466 (hη : 0 < η') (w387727 : η' ≤ 1 / 10) (i : ℕ) (τ : G) {u : ℝ}
    (hu : u < (⌈L / η'⌉ + i * w548596 η') * η' ∨ (⌈L / η'⌉ + (i + 1) * w548596 η') * η' ≤ u) :
    w383082 η' L n F i τ u = 0 := by
  obtain ⟨hW, -⟩ := w519570 hη w387727
  unfold w383082
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have w937041 : (0 : ℤ) < (w548596 η' : ℤ) := by exact_mod_cast hW
  have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (w548596 η' : ℤ)
  have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) w937041.ne'
  have w694113 := Int.emod_lt_of_pos (⌊u / η'⌋ - ⌈L / η'⌉) w937041
  rw [h2] at e1
  have hm : (w548596 η' : ℤ) * (i : ℤ) = (i : ℤ) * (w548596 η' : ℤ) := mul_comm _ _
  have lo : ⌈L / η'⌉ + (i : ℤ) * (w548596 η' : ℤ) ≤ ⌊u / η'⌋ := by linarith
  have hi : ⌊u / η'⌋ + 1 ≤ ⌈L / η'⌉ + ((i : ℤ) + 1) * (w548596 η' : ℤ) := by linarith
  have lo' : ((⌈L / η'⌉ : ℝ) + (i : ℝ) * (w548596 η' : ℝ)) ≤ ⌊u / η'⌋ := by exact_mod_cast lo
  have hi' : (⌊u / η'⌋ : ℝ) + 1 ≤ (⌈L / η'⌉ : ℝ) + ((i : ℝ) + 1) * (w548596 η' : ℝ) := by
    exact_mod_cast hi
  obtain ⟨c1, c2⟩ := w138201 hη u
  rcases hu with hu | hu
  · have := mul_le_mul_of_nonneg_right lo' hη.le
    linarith
  · have := mul_le_mul_of_nonneg_right hi' hη.le
    linarith

theorem w562420 {i i' : ℕ} (hi : i ≠ i') (τ : G) (u : ℝ) :
    w383082 η' L n F i τ u = 0 ∨ w383082 η' L n F i' τ u = 0 := by
  unfold w383082
  by_cases h : ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (w548596 η' : ℤ) = i
  · right
    rw [if_neg]
    rintro ⟨-, h'⟩
    exact hi (by exact_mod_cast h.2.symm.trans h')
  · left
    rw [if_neg h]

end w828779

end w920300
