module
public import P.M07751
public import P.M48164
public import P.M48366
public import P.M66865
public import P.M72227
public import P.M01645
public import P.M10057
public import P.M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w012809

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560

def w597917 (sc : w816080) : w816080 :=
  { sc with
    τ := sc.τ / sc.T
    w282656 := div_pos sc.w282656 (by linarith [sc.w487912])
    w840497 := (div_le_self sc.w282656.le (by linarith [sc.w487912])).trans sc.w840497 }

theorem w843835 {w : w883580.w178017} {sc : w816080} (w890153 : w648824.w841544 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q w397086 : ℕ} [NeZero Q] [NeZero w397086]
    {s : ℕ → ℝ → ℝ≥0} (J : σ → w.w514595 sc Q s) (ζ : w551197 w sc w397086 s)
    (w884245 : (w397086 : ℝ) * sc.T ^ 10 ≤ Q) (w119461 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q) {ξ : w889322 w (∀ _ : σ, ZMod Q)}
    {yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {ε : ℝ}
    (w800729 : v359527.v922859 sc (sc.τ / sc.T) ξ yp ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {A δ : ℝ} (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) {B : w131897 → σ → ZMod Q} {Z : w131897 → σ → ZMod w397086} (w182151 : w369767 fun o => (B o, Z o))
    (hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : w131897 → σ → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      w530770 (yp P E) (w851296 (w.core P).W' B) ≤
        A * w530770 (Cone.v896483 (w.sys P h7) sc.n (fun _ => s) E) (w851296 (w.core P).W' B) +
          δ * w225675 (w851296 (w.core P).W' B)) :
    w530770 (ξ.Y fun o => w961946 (B o) (Z o)) (w851296 w.A.tow058570 B) ≤
      (ε + δ + A * Real.sqrt (Fintype.card σ) / sc.T) * Real.sqrt (Fintype.card σ * Real.log Q) +
        1000 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  have hT : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have w823810 : 0 ≤ Real.log Q := Real.log_nonneg w146387
  have w595136 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have w707094 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt w404670.le
  have w659897 : (10 : ℝ) ≤ Real.sqrt sc.T := by
    have h := Real.sqrt_le_sqrt hT
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have w941848 : Real.sqrt sc.T ≤ sc.T / 10 := by nlinarith
  have hN : (Fintype.card σ : ℝ) ≤ Real.sqrt sc.T := hσ.trans hrp
  have hL : Real.log Q ≤ Real.sqrt sc.T := w119461.trans hrp
  have w955620 : w369767 B := ((w250976 (E := B) (E' := Z)).1 w182151).1
  have w222776 : Loc B := w955620.1
  have hH : H B = Fintype.card σ * Real.log Q := by
    rw [w293663 w955620, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  have hHT : H B ≤ sc.T := by
    rw [hH, ← w707094]
    exact mul_le_mul hN hL w823810 (Real.sqrt_nonneg _)
  have w143865 : 0 ≤ w225675 (w851296 w.A.tow058570 B) := w603083 _
  have w484146 : w225675 (w851296 w.A.tow058570 B) = Real.sqrt (Fintype.card σ * Real.log Q) := by
    have h2 : w225675 (w851296 w.A.tow058570 B) ^ 2 = H B := w761826 w222776
    rw [← hH, ← h2, Real.sqrt_sq w143865]
  have w046396 : 10 * (w597917 sc).Y ^ (w597917 sc).n ≤ (w597917 sc).τ * Q := by
    show 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q
    rw [div_mul_eq_mul_div, le_div_iff₀ w404670]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY w404670, mul_pos sc.w282656 w332728]
  have hres : ∀ α, ∃ J' : w.w514595 (w597917 sc) Q s, J'.Y = (J α).Y := fun α =>
    w178017.w514595.v746314 w (J α) rfl rfl rfl rfl le_rfl le_rfl le_rfl
      (div_le_self sc.w282656.le (by linarith)) w046396
  choose J' hJ' using hres
  obtain ⟨X, hX⟩ : ∃ X : σ → w131897 → ZMod Q, X = fun α o => w961946 (B o) (Z o) α := ⟨_, rfl⟩
  have w815779 : w369767 fun o α => X α o := by
    have h := w990366.w027765.w686590 w182151 (fun z α => ((z α).val : ZMod Q))
    rw [hX]
    exact h
  have hq' : ∀ _α : σ, (Fintype.card σ : ℝ) * (10 * (w597917 sc).Y ^ (w597917 sc).n / Q) ≤ (w597917 sc).τ / 4 := by
    intro _
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q) ≤ sc.τ / sc.T / 4
    have h1 : 10 * sc.Y ^ sc.n / Q ≤ sc.τ / sc.T ^ 2 := by
      rw [div_le_div_iff₀ w332728 (by positivity)]
      linarith
    have h2 : (Fintype.card σ : ℝ) * (sc.τ / sc.T ^ 2) ≤ sc.τ / sc.T / 4 := by
      rw [show sc.τ / sc.T / 4 = (sc.T / 4) * (sc.τ / sc.T ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) (by have := sc.w282656; positivity)
    exact (mul_le_mul_of_nonneg_left h1 w595136).trans h2
  have hN' : 10 * (Fintype.card σ : ℝ) ≤ (w597917 sc).T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have w472162 : 0 ≤ (ε + δ) * w225675 (w851296 w.A.tow058570 B) := by positivity
  have key := w920300.v476208.w188667 w (sc := w597917 sc) (q := fun _ => Q) (s := fun _ => s) J' (B := X) w815779 hq'
    hN' w222776 hHT (ξ.Y fun o => w961946 (B o) (Z o)) hA w472162 ?_
  swap
  · refine v052466.w953472.mono sc.ω (w800729 _ (by rw [hX] at w815779; exact w815779)) hε ?_
    intro P w572634 w520351 E w904687 w748464
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P w572634
    have hd : dist (w.A.w420401 P (ξ.Y fun o => w961946 (B o) (Z o))) ((w.core P).v133105 (yp P fun o α => E α o)) ≤ ε :=
      w520351 (fun o α => E α o) w904687 fun α => by rw [hX] at w748464; exact w748464 α
    have hyp := hP P w572634 h7 (fun o α => E α o) w904687
    have hrf : w.A.w420401 P (w851296 w.A.tow058570 B) = w851296 (w.A.res P) B := w405871 P w222776
    have w683593 : w225675 (w851296 (w.A.res P) B) = w225675 (w851296 w.A.tow058570 B) := by
      rw [← hrf, v746865.w466093]
    have w858299 : w225675 (w851296 (w.core P).W' B) = w225675 (w851296 w.A.tow058570 B) := by
      have h1 : w225675 (w851296 (w.core P).W' B) ^ 2 = H B := w761826 w222776
      have h2 : w225675 (w851296 w.A.tow058570 B) ^ 2 = H B := w761826 w222776
      rw [← Real.sqrt_sq (w603083 (w851296 (w.core P).W' B)), ← Real.sqrt_sq w143865, h1, h2]
    have w234599 : (w381257 Finset.univ fun α => w.v439092 P sc.n s (E α)) =
        (w.core P).v133105 (v896483 (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) := by
      simp only [w178017.v439092, dif_pos h7, v896483, w883580.w544622]
    have hi1 : w530770 ((w.core P).v133105 (yp P fun o α => E α o)) (w851296 (w.A.res P) B) =
        w530770 (yp P fun o α => E α o) (w851296 (w.core P).W' B) := by
      rw [← (w.core P).w740514 w222776, ((w.core P).w870966 _ _).1]
    have w264240 : w530770 (w381257 Finset.univ fun α => w.v439092 P sc.n s (E α)) (w851296 (w.A.res P) B) =
        w530770 (v896483 (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) (w851296 (w.core P).W' B) := by
      rw [w234599, ← (w.core P).w740514 w222776, ((w.core P).w870966 _ _).1]
    have L := w903466.w000746 (w851296 (w.A.res P) B) (w.A.w420401 P (ξ.Y fun o => w961946 (B o) (Z o)))
      ((w.core P).v133105 (yp P fun o α => E α o))
    rw [w903466.w044525 (w851296 (w.A.res P) B), w903466.w044525 (w851296 (w.A.res P) B)] at L
    have L' := sub_le_iff_le_add'.mp L
    rw [w683593] at L'
    have m := mul_le_mul_of_nonneg_left hd w143865
    show w530770 (w.A.w420401 P (ξ.Y fun o => w961946 (B o) (Z o))) (w851296 (w.A.res P) B) ≤
      A * w530770 (w381257 Finset.univ fun α => w.v439092 P sc.n s (E α)) (w851296 (w.A.res P) B) +
        (ε + δ) * w225675 (w851296 w.A.tow058570 B)
    rw [w264240]
    rw [hi1] at L'
    rw [w858299] at hyp
    nlinarith [L', hyp, m]
  have w363308 : w.v377735 J' X = w.v377735 (q := fun _ => Q) (a := fun _ => s) J
      (fun α o => B o α + ((Z o α).val : ZMod Q)) := by
    simp only [w178017.v377735, hJ', hX]
    rfl
  have w261472 : Real.log Q ≤ sc.T / 2 := by linarith
  have hpp := w990366.w226583 w884245 w261472 J ζ w182151
  rw [w363308] at key
  have hm := mul_le_mul_of_nonneg_left hpp hA
  have he : (w597917 sc).e = sc.e := rfl
  have w414016 : (w597917 sc).T = sc.T := rfl
  rw [he, w414016] at key
  rw [w484146] at key hm
  have w157548 : A * (Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q)) =
      A * Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q) := by ring
  nlinarith [key, hm, w157548]

end w920300.v468098.w012809
