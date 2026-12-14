module
public import P.M91613
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892.w515944
open NumberField Height Module w439130.V.w618655

variable {G : ℕ → ℕ}

theorem w496146 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (w174552 G hG).2.2.2.1 i j b b' hij hb

theorem w967015 {G' : ℕ → ℕ} (w513829 : v383889 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h1 := (w174552 G w513829.1).2.2.2.2.2.2.2.2.1 1 (by norm_num) b
  rw [pow_one] at h1
  have h2 : w126701 G b ≤ G' b := by simpa using w513829.2 b
  exact ((w496146 w513829.1 hi le_rfl).trans h1).trans h2

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {m m' : ℕ} (h : w854558 m y x)
    (hm : m ≤ m') : w854558 m' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hm, hb.2.trans (Nat.pow_le_pow_right two_pos hm)⟩, he⟩

private theorem v578396 (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ 2 ^ x ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (w174552 G hG).2.2.2.2.1 i b x y hx hy
  exact ⟨h1, h2, h3, h4⟩

private theorem lift (hG : w767388 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (w496146 hG hij le_rfl)

private theorem small (hG : w767388 G) {b x : ℕ} (hx : x ≤ b ∨ x ≤ 10 ^ 9) : x ≤ G^[3] b := by
  rcases hx with hx | hx
  · exact hx.trans (w496146 hG (i := 0) (by norm_num) le_rfl)
  · have := (w174552 G hG).2.2.2.2.2.1 b
    omega

theorem w717705 (hG : w767388 G) {g r n P : ℕ} (hr : r + 1 ≤ g) (hn : n ≤ g) (hP : P ≤ G^[3] g) :
    (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[20] g := by
  have a1 : r + 1 ≤ G^[3] g := small hG (Or.inl hr)
  have one : 1 ≤ G^[3] g := small hG (Or.inr (by norm_num))
  have a2 : r + 2 ≤ G^[4] g := (v578396 hG a1 one).1
  have a3 : 2 ^ (r + 1) ≤ G^[4] g := (v578396 hG a1 one).2.2.2
  have w560602 : n ≤ G^[4] g := lift hG (small hG (Or.inl hn)) (by norm_num)
  have w531508 : P + 1 ≤ G^[4] g := (v578396 hG hP one).1
  have w747348 : (r + 2) ^ n ≤ G^[5] g := (v578396 hG a2 w560602).2.2.1
  have w583709 : (r + 1) * 2 ^ (r + 1) ≤ G^[5] g := (v578396 hG (lift hG a1 (by norm_num)) a3).2.1
  have w462446 : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n ≤ G^[6] g := (v578396 hG w583709 w747348).2.1
  have w810668 : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[7] g :=
    (v578396 hG w462446 (lift hG w531508 (by norm_num))).2.1
  exact lift hG w810668 (by norm_num)

theorem w121140 (hG : w767388 G) {g n : ℕ} (hn : n ≤ g) : 4 * (n * g) ≤ G^[5] g := by
  have a : n * g ≤ G^[4] g := (v578396 hG (small hG (Or.inl hn)) (small hG (Or.inl le_rfl))).2.1
  exact (v578396 hG (lift hG (small hG (Or.inr (by norm_num))) (by norm_num)) a).2.1

theorem w503642 (hG : w767388 G) {g n d : ℕ} (hn : n ≤ g) :
    2 * (d * (n * (g + 1 + g))) ≤ G^[8] (g + d) := by
  have hg : g ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hd : d ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hn' : n ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have one : 1 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have two : 2 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have c1 : g + 1 ≤ G^[4] (g + d) := (v578396 hG hg one).1
  have c2 : g + 1 + g ≤ G^[5] (g + d) := (v578396 hG c1 (lift hG hg (by norm_num))).1
  have w915672 : n * (g + 1 + g) ≤ G^[6] (g + d) := (v578396 hG (lift hG hn' (by norm_num)) c2).2.1
  have w905775 : d * (n * (g + 1 + g)) ≤ G^[7] (g + d) := (v578396 hG (lift hG hd (by norm_num)) w915672).2.1
  exact (v578396 hG (lift hG two (by norm_num)) w905775).2.1

theorem w445353 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    Real.log (w789654 w c) = ∑ j, Real.posLog (w (c j)) := by
  unfold w789654
  rw [Real.log_prod fun j _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  exact Finset.sum_congr rfl fun j _ => (Real.posLog_eq_log_max_one (apply_nonneg w _)).symm

theorem w134139 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (w789654 v.1 c) +
      ∑ᶠ w : FinitePlace F, Real.log (w789654 w.1 c) = ∑ j, logHeight₁ (c j) := by
  simp_rw [w445353, Finset.mul_sum]
  have hfin : ∀ j ∈ (Finset.univ : Finset γ),
      (Function.support fun w : FinitePlace F => Real.posLog (w.1 (c j))).Finite := by
    intro j _
    by_cases hc : c j = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      simp [hc]
    · refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw h1 => hw ?_
      have w860464 : w (c j) = 1 := h1
      simp [FinitePlace.coe_apply] at w860464 ⊢
      simp [w860464]
  rw [finsum_sum_comm _ _ hfin, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [NumberField.logHeight₁_eq]
  rfl

end w387988.w430892.w515944
