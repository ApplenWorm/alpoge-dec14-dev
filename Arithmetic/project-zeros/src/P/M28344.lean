module

public import P.M15869
public import P.M57892
public import P.M86766
public import P.M15813
public import P.M52287
public import P.M48806
public import P.M04575

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

theorem w546349 {A : v746865} (d : v622112 A) {k : ℕ} (hk : 1 ≤ k) (E : v746865.w494126 A k) (h₀ : E.w932892 (0, 1))
    {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit} (hW : w827872 E s W) {m : ℕ}
    (hm : ∀ v, w904492.w327685 (E.z v) (m * s v)) :
    d.D (E.v892529 (0, 1)) ≤ ∑ v, d.D (E.z v) + 60 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
      80 * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) := by
  classical
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have w917250 : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, w904492.w327685 (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.v892529 (0, 1) with hF
  have w461042 : A.w152852 F := w066382 E
  have w768789 : w904492.w327685 F (m * sg) := w390988 E h₀ hm
  set g : ℤ → ℝ := fun j => d.deg (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => d.deg (w868010 E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => d.deg (w868010 E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with w512847
  set w : ℤ → ℝ := fun j => w322504.w553964 (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set w494742 := Real.log (24 * (sg : ℝ)) with w940824
  have w431676 : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := w101022 d E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - 12 * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - 36 * sg * w494742 ≤
      a (n + 1) := fun n => w947080 d hk E h₀ hW n
  have hD : d.D F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := w040759 d w461042 w768789
  have w031928 : ∑ t ∈ Finset.range (2 * m + 4), ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
      ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    have h1 : ∀ t : ℕ, ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
        ∑ i ∈ Finset.range sg, g (-((m : ℤ) + 3) * sg + t * sg + i) := by
      intro t
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, w086091, w313639, w460794]
    symm
    apply w390710
    · push_cast; nlinarith
    · push_cast; nlinarith
    · intro x hx
      exact w474286 d w768789 x (by push_cast at hx ⊢; omega)
  have w230187 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, d.D (E.z v) := by
    simp only [w512847]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [w040759 d (E.fin v) (hm v), neg_neg]
    set w600593 : ℤ → ℝ := fun x => d.deg ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        d.deg ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), w600593 (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ => w600593 (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hfv]
      congr 2
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      ring
    rw [Finset.sum_congr rfl fun t _ => hrefl t, w086091, w313639, w460794]
    symm
    apply w390710
    · push_cast; omega
    · push_cast; nlinarith [hW.pos v]
    · intro x hx
      exact w474286 d (hm v) x (by push_cast at hx ⊢; omega)
  have w427663 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) =
      a (-(m : ℤ)) - b ((m + 3 : ℕ) : ℤ) +
        ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t : ℕ => a (-(m : ℤ) + t)),
      Finset.sum_range_succ (fun t : ℕ => b (-(m : ℤ) + t))]
    have e1 : ∀ t : ℕ, a (-(m : ℤ) + (t + 1 : ℕ)) = a (-(m : ℤ) + t + 1) := by
      intro t; congr 1; push_cast; ring
    have e2 : b (-(m : ℤ) + ((2 * m + 3 : ℕ) : ℤ)) = b ((m + 3 : ℕ) : ℤ) := by congr 1; push_cast; ring
    simp only [e1, e2, Nat.cast_zero, add_zero]
    ring
  have ha0 : a (-(m : ℤ)) = 0 := by
    simp only [ha]
    rw [w709819 E hm, d.w379882]
  have w055743 : b ((m + 3 : ℕ) : ℤ) ≤ 0 := d.nonpos _ (w683103 E s _ _)
  have w735190 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * c1 ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← w031928]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := w431676 (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have w104920 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (36 * sg * w494742) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        12 * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - 36 * sg * w494742 ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have w623079 : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h := w454272 w (fun j => w322504.w847496 _) (fun j => ?_) (-(m : ℤ) - 3) (2 * m + 3)
    · calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
            apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
        _ ≤ 5 := h
    · calc w j ≤ w322504.w553964 (⊤ : A.M.Sub Unit) := w322504.w168669 le_top
        _ = 1 := by rw [w113337.w038050 A Unit]; simp
  have hL2 : 0 ≤ L2 := by
    rcases Nat.eq_zero_or_pos E.H with h | h
    · simp [hL2, h]
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ E.H := by exact_mod_cast h
      linarith
  have w940824 : 0 ≤ w494742 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast w917250
    linarith
  have hc1 : c1 ≤ 4 * sg * w494742 := w441875 w917250
  have w163748 : 0 ≤ (sg : ℝ) * w494742 := mul_nonneg (Nat.cast_nonneg _) w940824
  have w403374 : ((2 * m + 4 : ℕ) : ℝ) * c1 ≤ ((2 * m + 4 : ℕ) : ℝ) * (4 * sg * w494742) :=
    mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg _)
  have w839396 : 12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ 12 * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left w623079 (by positivity)
  rw [hD]
  push_cast at w403374 w735190 w104920 ⊢
  nlinarith [w735190, w104920, w427663, ha0, w055743, w230187, w403374, w839396, w163748]

end w883580
