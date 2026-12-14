module

public import P.M88747
public import P.M37078

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w322504

theorem w913720 {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have w595136 : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have hs : D / r < √N :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt w595136.le])
  have hD : D < √N * r := (div_lt_iff₀ hr).1 hs
  have e := Real.mul_self_sqrt w595136.le
  have := h N (by exact_mod_cast w595136)
  nlinarith [mul_lt_mul_of_pos_left hD (Real.sqrt_pos.2 w595136)]
section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

theorem w058320 {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, w225675 (z i) = c)
    (h : ∀ N, w530770 (w502595 z N) (z N) = 0) (N : ℕ) : w225675 (w502595 z N) = c * √N := by
  induction N with
  | zero => simp [w502595, w225675]
  | succ n ih =>
    have e : w225675 (w502595 z (n + 1)) ^ 2 = (c * √(n + 1 : ℕ)) ^ 2 := by
      rw [w502595, w909958, ih, h, hn, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
    exact (pow_left_inj₀ (w603083 _) (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).1 e
theorem w848504.w502595 {𝒦 : Set X} (h : w848504 𝒦) {z : ℕ → X} {N : ℕ}
    (hz : ∀ i < N, z i ∈ 𝒦) : w502595 z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ n ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz n (by omega))
variable [MulAction w328301 X] [IsIsometricSMul w328301 X] [SMulCommClass w328301 ℝ≥0 X]
theorem w896056 {x : X} (g : ℕ → w328301)
    (h : ∀ N, w530770 (w502595 (fun i => g i • x) N) (g N • x) = 0) : w521195 x := fun p hp => by
  have hn : ∀ i, w225675 (g i • x) = w225675 x := fun i => by
    rw [w225675, w225675, ← dist_smul (g i) x 0, w834850]
  have e : ∀ i, w530770 p (g i • x) = w530770 x p := fun i => by rw [w044525, ← w446982 (g i) x p, hp]
  refine w913720 (D := w225675 x * w225675 p) fun N _ => ?_
  have h₁ := w172238 p (fun i => g i • x) N
  have h₂ := w248048 p (w502595 (fun i => g i • x) N)
  rw [w058320 (w603083 x) hn h N] at h₂
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  nlinarith [le_abs_self (w530770 p (w502595 (fun i => g i • x) N))]
theorem w103891 {I σ J} (h : w986132 ∅ I σ J) {x : X} (hN : w521195 x)
    (hx : w964890 I x) {N : ℕ} (pos : 0 < N) :
    w225675 (w502595 (fun i => σ i • x) N) ≤ w225675 x * √N := by
  have hm := w858491 h (u := x) (by simpa using hx) pos
  rw [w222082 hx, (w999140 x).1 hN, ← w225675, w114542, w889675] at hm
  have w595136 : (0 : ℝ) < N := by exact_mod_cast pos
  push_cast at hm
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) w595136] at hm
  rw [← Real.sqrt_sq (w603083 x), ← Real.sqrt_mul (sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
end Cone

variable {K : Type} [Field K] {W : w058570 K} {ι : Type} [Fintype ι]

theorem w842465 {x : W.M.F} (h : w521195 x) : x.v463997 = 0 := by
  have e : ∀ c : ℝ, w530770 x ((0 : W.M.F).v933416 c) = c * x.v463997 := fun c => by
    rw [w560912.w744319]; simp
  have inv : ∀ c : ℝ, w610132 ((0 : W.M.F).v933416 c) := fun c g => by
    rw [W.v050755, W.w136304, W.w396783]
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [e] at h₁ h₂
  linarith
theorem w744132 (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, w600593 (z i) S ≤ w600593 (w502595 z N) S := by
  have w869891 : w600593 (0 : W.M.F) S = 0 := by
    cases isEmpty_or_nonempty ι
    · simp [w600593, w940207]
    · rw [w800084, w196176.1 ((w899375 ι 0).trans (w196176.2 rfl)), w087532,
        mul_zero]
  induction N with
  | zero => rw [Finset.sum_range_zero]; exact w869891.symm.le
  | succ n ih =>
    rw [Finset.sum_range_succ, w502595]
    linarith [w663292 (w502595 z n) (z n) S]
theorem w963509 (g : w328301) (x : W.M.F) (S : W.M.Sub ι) :
    w600593 (g • x) ((W.act.hom g).app ι S) = w600593 x S := by
  have e : w454197 (g • x) ((W.act.hom g).app ι S) = w454197 x S := funext fun a => by
    rw [w454197, w454197, w760627, ← v747052.Hom.w048967, ← v747052.Hom.w102243, W.w610832, W.w610832]
  simp only [w600593, e]
theorem w731240 {I : Finset v642603} {x : w142571 v642603} (h : x.w892331 I) : w964890 I (W.F x) :=
  w622954 h
theorem w262953 {I : Finset v642603} {S : W.M.Sub ι} (hS : v747052.v968609 (w516530 W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : w328301) J, Renaming g.1 J → Disjoint I' J →
      (W.act.hom g).app ι S = S := by
  have key : ∃ I', Disjoint I I' ∧ v747052.v968609 (w127576 w142571.v818032 W.F I') ι S := by
    induction hS with
    | gen hU => obtain ⟨I', hd, hU⟩ := hU; exact ⟨I', hd, .gen hU⟩
    | bot => exact ⟨∅, Finset.disjoint_empty_right _, .bot _⟩
    | inf _ _ a b | sup _ _ a b =>
      obtain ⟨I₁, d₁, a⟩ := a
      obtain ⟨I₂, d₂, b⟩ := b
      refine ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, ?_⟩
      constructor
      exacts [a.mono fun _ hU => .gen (w345894 (by simp) hU),
        b.mono fun _ hU => .gen (w345894 (by simp) hU)]
    | map t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.map t⟩
    | comap t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.comap t⟩
  obtain ⟨I', hd, hw⟩ := key
  exact ⟨I', hd, fun g J hg w513829 => v747052.Hom.w559839 (W.act.hom g) (ψ := v747052.Hom.v011996 _)
    (fun U hU => w607968 hg w513829.symm hU) hw⟩
theorem w595654 {I : Finset v642603} {x : W.M.F} (hN : w521195 x) (hx : w964890 I x) {S : W.M.Sub ι}
    (hS : v747052.v968609 (w516530 W I) ι S) : w600593 x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := w262953 hS
  obtain ⟨σ, J, hc, w513829⟩ := w235487 (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, hfv⟩ := w737147 S
  have e : ∀ i, w600593 (σ i • x) S = w600593 x S := fun i => by
    rw [← w963509 (σ i) x S, fix (σ i) _ (hc.w800454 i).renaming.1
      (Finset.disjoint_union_right.2 ⟨hd.symm, (w513829 i).symm⟩)]
  refine w913720 (D := C * w225675 x) fun N w595136 => ?_
  have h₁ := w744132 (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  linarith [hfv (w502595 (fun i => σ i • x) N),
    mul_le_mul_of_nonneg_left (w103891 hc hN hx w595136) hC]
theorem w810014 {I : Finset v642603} {x : W.M.F} (hN : w521195 x) (hx : w964890 I x)
    (ind : ∀ U ∈ w516530 W I, w530770 (w560912.v777704 U) x = 0) {S : W.M.Sub ι}
    (hS : v747052.v968609 (w516530 W I) ι S) : w600593 x S = 0 :=
  w741735 (w842465 hN) (fun _ _ _ hS' => w595654 hN hx hS')
    (fun U hU => (w511144 x U).trans (ind U hU)) hS
theorem w730136 {I : Finset v642603} {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x)
    (ind : ∀ U ∈ w516530 W I, w530770 (w560912.v777704 U) x = 0) (hy : w117804 W I y) : w530770 x y = 0 :=
  w598640 (w842465 hN) (fun _ hS => w810014 hN hx ind hS) hy
theorem w338052 {U : W.M.Sub Unit} {x : W.M.F}
    (h : ∀ a, w553964 (U ⊓ x.step a) = w553964 U * w553964 (x.step a)) :
    w530770 (w560912.v777704 U) x = w553964 U * x.v463997 := by
  have e : ∀ a, w454197 x U a = w553964 U * w454197 x (⊤ : W.M.Sub Unit) a := fun a => by
    simp only [w454197, v747052.Sub.w972527, top_inf_eq, h, w322504.w038050, Fintype.card_unit, Nat.cast_one,
      one_mul, W.mass]
    split_ifs <;> ring
  have e' : w600593 x U = w553964 U * w600593 x (⊤ : W.M.Sub Unit) := by simp only [w600593, e, integral_const_mul]
  rw [← w511144, e', w471941]
  simp
end w357961.w080701
