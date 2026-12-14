module

public import P.M48366
public import P.M77547
public import P.M58996
public import P.M01645
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w585457

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {sc : w816080}

theorem w213588 {Γ Δ : Type} [Fintype Γ] {D : w131897 → Γ} {β : w131897 → Δ} (hD : Loc D) (hβ : Loc β)
    (f : Δ → Γ) :
    H D ≤ H β + Real.binEntropy (v780494 fun o => D o ≠ f (β o)) +
      (v780494 fun o => D o ≠ f (β o)) * Real.log (Fintype.card Γ) := by
  have h1 := w838518 hD hβ f Finset.univ fun _ => Finset.mem_univ _
  have h2 : H D ≤ H (v908891 D β) := w899499 (hD.v908891 hβ) fun o o' h => congrArg Prod.fst h
  rw [Finset.card_univ] at h1
  linarith

theorem w988134 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    (w350689 : ∀ m μ, a m μ ≤ 1) {E E' : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) (w745764 : w369767 E') :
    dist (w.v439092 P n a E) (w.v439092 P n a E') ≤ 4 * √(H fun o => E o - E' o) := by
  unfold w178017.v439092
  split_ifs with h7
  · rw [(w.core P).w188693.dist_eq]
    have hm := w883580.Cone.w575372 (w.sys P h7) ha (ϱ := 1) (fun μ _ => w350689 0 μ) hE w745764
    simpa using hm
  · rw [dist_self]; positivity

theorem w101486 {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α)) (w350689 : ∀ α m μ, a α m μ ≤ 1)
    {E E' : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) (w745764 : w369767 fun o α => E' α o) :
    dist (w381257 Finset.univ fun α => w.v439092 P n (a α) (E α))
        (w381257 Finset.univ fun α => w.v439092 P n (a α) (E' α)) ≤
      4 * √(H fun o => (fun α => E α o) - fun α => E' α o) := by
  have w266278 : ∀ F : σ → w131897 → ZMod ((P : ℕ) ^ n), (w381257 Finset.univ fun α => w.v439092 P n (a α) (F α)) =
      (w.core P).v133105 (w883580.Cone.v896483 (w.sys P hP) n a fun o α => F α o) := fun F => by
    unfold w883580.Cone.v896483
    simp only [w178017.v439092, dif_pos hP]
    exact (w357961.w080701.w910652.w297091 _ _ _ _).symm
  rw [w266278 E, w266278 E', (w.core P).w188693.dist_eq]
  have hm := w883580.Cone.w979182 (w.sys P hP) ha (ϱ := 1) (fun α μ _ => w350689 α 0 μ) hE w745764
  simpa using hm

theorem w804160 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    {X X' : w131897 → ∀ α, ZMod (Q α)} (hX : Loc X) (hX' : Loc X') {τ S : ℝ} (w551961 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hpr : v780494 (fun o => X o ≠ X' o) ≤ τ) (hS : ∑ α, Real.log (Q α) ≤ S) :
    √(H fun o => if X o = X' o then none else some (X o, X' o)) ≤ 2 * w001460 τ S := by
  classical
  have hβ : Loc fun o => if X o = X' o then none else some (X o, X' o) :=
    (hX.v908891 hX').comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have w298629 : (v780494 fun o => (if X o = X' o then none else some (X o, X' o)) ≠ none) = v780494 fun o => X o ≠ X' o :=
    w063112.w262259 fun o => by split_ifs with h <;> simp [h]
  have w307765 : ∀ α, (Q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α)
  have w301569 : ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∏ α, (Q α : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  have w826553 : Real.log ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∑ α, Real.log (Q α) := by
    rw [w301569, Real.log_prod fun α _ => w307765 α]
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have hc1 : (1 : ℝ) ≤ ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have w866558 : Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) ≤ 1 + 2 * S := by
    rw [Fintype.card_option, Fintype.card_prod]
    push_cast
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hc] at w826553 hc1 ⊢
    have hc0 : 0 < c := by linarith
    have h1 : Real.log (c * c + 1) ≤ Real.log (2 * (c * c)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (mul_pos hc0 hc0).ne', Real.log_mul hc0.ne' hc0.ne', w826553] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have hF := w304879 hβ none
  rw [w298629] at hF
  have hp0 := w063112.w814336 fun o => X o ≠ X' o
  have hb := w423174 hp0 (w063112.w019106 _)
  have hr : (v780494 fun o => X o ≠ X' o) ^ ((3 : ℝ) / 4) ≤ τ ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hp0 hpr (by norm_num)
  have w262360 : 0 ≤ Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) :=
    Real.log_natCast_nonneg _
  have hpL : (v780494 fun o => X o ≠ X' o) * Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)))))
      ≤ τ + 2 * (τ * S) :=
    calc _ ≤ τ * (1 + 2 * S) := mul_le_mul hpr w866558 w262360 w551961
      _ = τ + 2 * (τ * S) := by ring
  have w822509 : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    rcases w551961.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
  have w053627 : w001460 τ S ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by
    unfold w001460; rw [Real.sq_sqrt (by positivity)]
  have h4 : (2 * w001460 τ S) ^ 2 = 4 * w001460 τ S ^ 2 := by ring
  have hle : H (fun o => if X o = X' o then none else some (X o, X' o)) ≤ (2 * w001460 τ S) ^ 2 := by
    have w341115 : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg w551961 _
    have w438600 : 0 ≤ τ * S := mul_nonneg w551961 hS0
    rw [h4, w053627]; linarith
  calc _ ≤ √((2 * w001460 τ S) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * w001460 τ S := Real.sqrt_sq (by unfold w001460; positivity)

end w920300.w648824.w585457
