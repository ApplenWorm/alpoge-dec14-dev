module

public import P.M25581
public import P.M52607
import P.M42158
import P.M94734
import P.M85479

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v155653

theorem w953472.w171364 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ
    → w353565 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 <
        ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : w953472 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ w953472 (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (w353565 C₀ J)
  set good := Finset.univ.filter fun p : w353565 C₀ J => (𝔼 θ, f θ p) ≤ B
  have e₁ : (𝔼 θ, (f₀ θ + m) / τ) ≤ (B₀ + m) / τ := by
    rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    gcongr
  have e₂ : (𝔼 θ, (∑ p ∈ good, f θ p) / good.card) ≤ B := by
    rw [← Finset.expect_div, Finset.expect_sum_comm]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB0 ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    ((Finset.expect_add_distrib ..).trans_le (add_le_add e₁ e₂))
  have u₀ : 0 ≤ (f₀ θ + m) / τ := div_nonneg (by linarith [h₀ θ]) hτ.le
  have v₀ : 0 ≤ (∑ p ∈ good, f θ p) / good.card :=
    div_nonneg (Finset.sum_nonneg fun p _ => h θ p) (Nat.cast_nonneg _)
  refine ⟨θ, ?_, ?_⟩
  · have : (f₀ θ + m) / τ ≤ B + (B₀ + m) / τ := by linarith
    rw [div_le_iff₀ hτ, add_mul, div_mul_cancel₀ _ hτ.ne'] at this
    linarith
  set M := B + (B₀ + m) / τ
  have M₀ : 0 ≤ M := by linarith
  have w573381 : ∑ p ∈ good, f θ p ≤ M / ε * (ε * good.card) := by
    rw [show M / ε * (ε * good.card) = M * good.card by field_simp]
    rcases (Nat.cast_nonneg (α := ℝ) good.card).eq_or_lt with h₁ | h₁
    · rw [← h₁, Nat.cast_eq_zero.1 h₁.symm |> Finset.card_eq_zero.1]
      simp
    · rw [← div_le_iff₀ h₁]
      linarith
  have card := w816080.w013898 good (f θ) (fun p _ => h θ p) (div_nonneg M₀ hε.le)
    (by positivity) w573381
  refine ((w953472.w370394 (Q := fun p => p ∈ good → f θ p ≤ M / ε) (good.filter fun p => M / ε < f
      θ p)
    (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)).v873474
        hB).mono
    le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
  gcongr
  exact w353565.v728609 good
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem w175397 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : w852595 s n C₀ j) (G : A.M.F), v010282 d 𝒮 B G (s.w485201 a) (s.lam ^ c) → dist G (w831599 B.Y G) ≤ 3 *
        s.w485201 a := by
  filter_upwards [w052452 hA h₀ 1, w742222 n (C₀ := C₀) (by omega), w323743.hat, w759494 h₀,
      w861565 2 1,
    w687751 1 c, w163605 1, w028810 4, w639933 1 a, w705811] with s w305471 w104601 hat w716020 hl w513829 hJ₁ ht w109547
        ⟨_, anti, _⟩
    𝒮 j hj B G hG
  have hY := (w250976.1 (B.w405995 (s.w361384 _ _ _) (s.w361384 _ _ _))).2.1
  have w387513 := w104601 _ B.Y ((Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)) hY
  have e₁ : s.w485201 a ≤ 1 / 4 := (anti ha).trans (by rw [Sc.w485201, pow_one, inv_eq_one_div]; gcongr)
  have hR : s.t + 1 ≤ s.lam ^ 1 := by rw [pow_one] at hl ⊢; linarith
  have hB : s.lam ^ c ≤ s.J ^ 3 := by linarith [le_self_pow₀ hJ₁ (show 3 ≠ 0 by norm_num)]
  refine w200806 B.Y G fun g hg => ?_
  have keep : w205776 g (w136914 B.Y) = w136914 B.Y := by rw [show w205776 g (w136914 B.Y) = w136914 (w205776 g B.Y) from rfl, hg]
  have L := keep ▸ hG.lift.g (fun p => ((𝒮 p).T.w907751 j hj.le).eqv) (hY.1.comp fun x => (x.val :
      ℤ)) g
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((L.v873474 hG.lift).v873474 (w305471 _ _ _ _ (hG.rat.g hA g) hG.rat hR
      hB)).w284972
    (by linarith) w716020
  obtain ⟨E, hE⟩ := hat w387513 p
  linarith [dist_triangle_right (A.w420401 p.1 (g • G)) (A.w420401 p.1 G) ((𝒮 p).v133105 ((𝒮 p).T.G j E)), h₁
      E hE,
    h₂ E hE]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem w102475 {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G
    z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.v463997 = 0) (hG : G.v463997 = 0) (w793224 : dist y (w831599 B.X y) ≤ κ)
    (w937673 : dist G (w831599 B.Y G) ≤ ε) (off : ∃ I, w964890 I G ∧ v558972 q B.w688841 ∉ I) (hz : dist z₀ (y ⊞₂ ϱ •
        G) ≤ κ)
    (pos : w530770 z₀ (w831599 B.Y G) ≤ w530770 u (w831599 B.Y G)) (hu : |u.v463997| ≤ κ) (hκ : κ ≤ 1) (hm : w225675 y + ϱ *
        w225675 G + 1 ≤ m) :
    w225675 (w831599 B.X u) ^ 2 ≤ w225675 y ^ 2 - (w225675 z₀ ^ 2 - w225675 u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  obtain ⟨-, -, ind⟩ := w250976.1 (B.w405995 hq hq')
  obtain ⟨I, hI, w764872⟩ := off
  have w568087 : 0 ≤ κ := (abs_nonneg _).trans hu
  have w150348 : (0 : ℝ) ≤ ϱ := ϱ.2
  have w766565 := w140289 (X := A.M.F) B.X
  have w234395 := w140289 (X := A.M.F) B.Y
  have c₀ := w070370 (X := A.M.F)
  set g := w831599 B.Y G
  have w188252 : v050344 B.Y g := (w304560 w234395.1 w234395.2 G).1
  have w605533 : w530770 G g = w225675 g ^ 2 := (w304560 w234395.1 w234395.2 G).2.1
  have hN : w521195 (w831599 B.X y) := w755866 A.prod (w457976 B.X hy)
  have i₀ : w530770 (w831599 B.X y) g = 0 := by
    simpa using (w986775 ind hN (x' := 0) (y := 0) (fun p _ => (w468558 p).le)
        (by simpa using hN)
      (w348128 B.X y) w766565.1.zero w234395.1.zero w188252).2.1
  have i₁ : w530770 (w831599 B.X y) G = 0 :=
    w450247 (Finset.disjoint_singleton_left.2 w764872) hN (w390182 (w542097 q B.w688841) y) hI
  have split : w225675 (w831599 B.X u) ^ 2 + w225675 (w831599 B.Y u) ^ 2 ≤ w225675 u ^ 2 + w225675 (w962033 u) ^ 2 :=
    v224196 c₀.1 c₀.2 w766565.1 w766565.2 w234395.1 w234395.2 (fun v w573381 => by
      change w831599 B.X v ∈ _
      rw [w821894 ind w573381]
      exact (w304560 c₀.1 c₀.2 v).1) u
  have p₀ : w225675 (w962033 u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (w603083 _) ((w188791 u).trans hu) 2
  have w683885 := w603083 g
  have d₁ := w000746 g (y ⊞₂ ϱ • G) z₀
  have d₂ := w000746 g (w831599 B.X y) y
  have d₃ := w828581 g y (ϱ • G)
  rw [w659468, w044525 g G, w605533] at d₃
  rw [dist_comm] at d₁ d₂
  have low : (ϱ : ℝ) * w225675 g ^ 2 - 2 * κ * w225675 g ≤ w530770 u g := by
    linarith [w044525 g z₀, w044525 g (w831599 B.X y), mul_le_mul_of_nonneg_left hz w683885,
      mul_le_mul_of_nonneg_left w793224 w683885]
  have sq : (ϱ : ℝ) ^ 2 * w225675 g ^ 2 - 2 * (2 * κ) * ϱ * w225675 g ≤ w225675 (w831599 B.Y u) ^ 2 :=
    w638849 w234395.1 w234395.2 w188252 w150348 (by linarith) low
  have w853133 : (ϱ : ℝ) ^ 2 * w225675 g ^ 2 = ϱ ^ 2 * w225675 G ^ 2 - ϱ ^ 2 * dist G g ^ 2 := by
    rw [show w225675 g ^ 2 = w225675 G ^ 2 - dist G g ^ 2 from w508567 w234395.1 w234395.2 G]
    ring
  have w851052 := w909958 y (ϱ • G)
  rw [w889675, w659468] at w851052
  have w117510 : w530770 y G ≤ κ * w225675 G := by
    linarith [w000746 G y (w831599 B.X y), w044525 G y, w044525 G (w831599 B.X y),
      mul_le_mul_of_nonneg_left w793224 (w603083 G)]
  have w858843 : w225675 (y ⊞₂ ϱ • G) ≤ w225675 y + ϱ * w225675 G := (w342624 y _).trans_eq (by rw [w889675])
  have w150855 := pow_le_pow_left₀ (w603083 _)
    (show w225675 z₀ ≤ w225675 (y ⊞₂ ϱ • G) + κ by linarith [w572884 z₀ (y ⊞₂ ϱ • G)]) 2
  have w366172 : (ϱ : ℝ) * w225675 g ≤ ϱ * w225675 G := mul_le_mul_of_nonneg_left (w336074 w234395.1 w234395.2 G) w150348
  have m₁ : 1 ≤ m := by linarith [w603083 y, mul_nonneg w150348 (w603083 G)]
  have t₁ : ϱ * w225675 G ≤ m := by linarith [w603083 y]
  nlinarith [mul_le_mul_of_nonneg_left (w366172.trans t₁) w568087, mul_le_mul_of_nonneg_left t₁ w568087,
    mul_le_mul_of_nonneg_left (w858843.trans (show w225675 y + ϱ * w225675 G ≤ m by linarith)) w568087,
        mul_le_mul_of_nonneg_left (hκ.trans m₁) w568087,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg w937673 2) (sq_nonneg (ϱ : ℝ)),
    mul_le_mul_of_nonneg_left w117510 (by positivity : (0 : ℝ) ≤ 2 * ϱ), mul_nonneg w568087
        (zero_le_one.trans m₁)]
omit hA in
private theorem w112552 : ∀ᶠ s : Sc in v620471, ∀ (r : ℕ) (z : Fin (s.w253057 C₀ + 1) → A.M.F)
    (err : w353565 C₀ s.J → (Fin (2 * r) → Fin (s.w253057 C₀ + 1)) → ℝ), (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 →
    (∀ i, w322661 (z i) (s.w456816 16) (r * s.w456816 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.w456816 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (w748927 ℚ ∘ σ) ∧
      w225675 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ 0) ^ 2 -
        (𝔼 i, w530770 (z i) (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ (w748927 ℚ i))) ≤ 1 ∧
      w953472 (s.w109547 1) fun p => err p σ ≤ 1 ∧ Function.Injective (w748927 (w637941 p.1) ∘ σ) ∧
        ∀ v, w748927 (w637941 p.1) (σ v) ≠ 0 := by
  filter_upwards [w180059 h₀, w194841 100, w705811] with s sizes hl ⟨_, _, i₀, _⟩ r z err hr
      hz e₀ e₁
  obtain ⟨-, -, w641148, prim⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : ∀ k : ℕ, s.lam ^ k * x ^ k = 1 := fun k => by
    rw [hx, ← mul_pow, mul_inv_cancel₀ l₀.ne', one_pow]
  have x₁ : x ≤ 1 / 100 := by rw [hx, inv_eq_one_div]; gcongr
  have w456816 : (s.w456816 16 : ℝ) = x ^ 16 := by rw [hx]; exact w314219 l₀.le 16
  have w706265 : (r : ℝ) * x ^ 20 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg x₀.le 4)
    rw [w456816, xl] at this
    linarith [show (r : ℝ) * x ^ 20 = r * x ^ 16 * x ^ 4 by ring]
  have sq₁ : ((r : ℝ) * x ^ 20) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) w706265
  have x₂ := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 10 by norm_num)
  have w887548 := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 12 by norm_num)
  have w351761 : x ^ 2 ≤ x / 100 := by nlinarith
  have small : (r : ℝ) * (s.w456816 16 : ℝ) ^ 2 ≤ x ^ 12 := by
    rw [w456816]; nlinarith [pow_pos x₀ 12, show (r : ℝ) * (x ^ 16) ^ 2 = r * x ^ 20 * x ^ 12 by ring]
  have r₁ : (r : ℝ) ≤ r ^ 2 ∧ (r : ℝ) ^ 2 ≤ r ^ 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h
      constructor <;> nlinarith
  have hν := w632234 (ν := w748927 ℚ) (ι := Fin (s.w253057 C₀ + 1)) fun i j h =>
    Fin.ext (by simpa [w748927] using h)
  rw [Fintype.card_fin, Nat.cast_succ] at hν
  have N₀ : (0 : ℝ) < s.w253057 C₀ + 1 := by positivity
  have w741417 : 0 < s.w456816 16 := by rw [← NNReal.coe_pos, w456816]; positivity
  have lo := w417896 A.mass w741417 hν (by rw [mul_one_div, div_le_one N₀]; exact w641148) hz
  have w236842 := w936444.w494879 hν (r := r)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : (Fin (2 * r) → Fin (s.w253057 C₀ + 1)) → ℝ, ∀ σ, f₀ σ =
      w225675 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ 0) ^ 2 -
        (𝔼 i, w530770 (z i) (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ (w748927 ℚ i))) +
        w180564 A.mass (w748927 ℚ) (s.w456816 16) r z σ + w936444.w757149 (w748927 ℚ) σ := ⟨_, fun _ => rfl⟩
  have w843214 : ∀ σ : Fin (2 * r) → Fin (s.w253057 C₀ + 1), 0 ≤ w936444.w757149 (w748927 ℚ) σ := fun σ => by
    unfold w936444.w757149; split_ifs <;> norm_num
  have w257386 := fun σ => w624974 A.mass (ν := w748927 ℚ) (ϑ := s.w456816 16) (r := r) (z := z) σ
  have low : ∀ σ, -((r : ℝ) * s.w456816 16) ^ 2 ≤ f₀ σ := fun σ => by
    have : (𝔼 i, w530770 (z i) (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ (w748927 ℚ i))) ≤
        ((r : ℝ) * s.w456816 16) * ((r : ℝ) * s.w456816 16) :=
      Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans ((w248048 _ _).trans
        (mul_le_mul ((hz i).2.w847700 A.mass).1 (w936444.w722616 A.mass σ _) (w603083 _)
            (by positivity)))
    rw [hf₀]
    nlinarith [sq_nonneg (w225675 (w784210 A.mass (w748927 ℚ) (s.w456816 16) r z σ 0)), w257386 σ, w843214 σ]
  have w039939 : (𝔼 σ, f₀ σ) ≤ 1 / 8 := by
    simp only [hf₀, Finset.expect_add_distrib] at lo ⊢
    have : 2 * (r : ℝ) ^ 2 * (1 / (s.w253057 C₀ + 1)) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_iff₀ N₀]; linarith [r₁.2]
    linarith [pow_le_of_le_one x₀.le (show x ≤ 1 by linarith) (show 12 ≠ 0 by norm_num)]
  have mean : w953472 0 fun p => (𝔼 σ, (err p σ + 2 * w798795 (w748927 (w637941 p.1)) σ)) ≤ 6 * x ^ 12 :=
    w953472.v586705 le_rfl fun p => by
    have P₀ : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
    have hP : 16 * (r : ℝ) ^ 2 ≤ (p.1 : ℕ) * x ^ 12 := by
      have := mul_le_mul_of_nonneg_right (prim p).1 (pow_nonneg x₀.le 52)
      rw [mul_assoc, xl] at this
      refine le_of_mul_le_mul_right ?_ (pow_pos x₀ 40)
      linarith [show (r : ℝ) ^ 2 * x ^ 40 = (r * x ^ 20) ^ 2 by ring]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    refine add_le_add (e₁ p) (mul_le_mul_of_nonneg_left ((w707761 (ν := w748927 (w637941 p.1))
      (w419716 (p.1 : ℕ) p.1.2.pos (by have := (prim p).2; omega)) (2 * r)).trans
      (?_ : _ ≤ x ^ 12 / 2)) zero_le_two) |>.trans (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ P₀ two_pos]
    push_cast
    linarith [r₁.1]
  obtain ⟨σ, w645331, hσ⟩ := w953472.w171364 f₀ (fun σ p => err p σ + 2 * w798795 (w748927 (w637941 p.1)) σ) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg zero_le_two (w297544 σ))) w039939 (i₀ 1)
        (pow_pos l₀ 10)
    (by positivity) mean
  rw [show s.lam ^ 10 * (6 * x ^ 12) = 6 * x ^ 2 by linear_combination (6 * x ^ 2) * xl 10] at w645331
  have good : Function.Injective (w748927 ℚ ∘ σ) := by
    by_contra h
    have : f₀ σ = 1 := by
      rw [hf₀]; simp [w936444.w798093 A.mass h, w936444.w250438 A.mass h, w936444.w757149, h]
    linarith
  refine ⟨σ, good, by linarith [hf₀ σ, w257386 σ, w843214 σ], hσ.mono (add_zero _).le fun p hp => ?_⟩
  have hp' : err p σ + 2 * w798795 (w748927 (w637941 p.1)) σ ≤ 1 := hp.trans (by
    rw [show s.w109547 1 = x by rw [hx]; exact pow_one _, div_le_one x₀, w456816,
      div_eq_mul_one_div _ (s.lam ^ 10), show 1 / s.lam ^ 10 = x ^ 10 by
      rw [hx, inv_pow, one_div]]
    nlinarith [mul_le_of_le_one_left (sq_nonneg x) sq₁, show ((r : ℝ) * x ^ 16) ^ 2 * x ^ 10 =
      (r * x ^ 20) ^ 2 * x ^ 2 by ring])
  have := w297544 (ν := w748927 (w637941 p.1)) σ
  exact ⟨by linarith [e₀ p σ], w791526 (ν := w748927 (w637941 p.1)) (by linarith [e₀ p σ])⟩
set_option maxHeartbeats 800000 in
theorem w744846 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j :
    ℕ), j < n →
    ∀ (B : w852595 s n C₀ j) (G y : A.M.F) (R D ε : ℝ), v010282 d 𝒮 B G (s.w485201 a) (s.lam ^ c) → v750023 d 𝒮
        B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → w225675 y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ v750023 d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.w485201
        a') ∧
      w225675 y' ^ 2 ≤ w225675 y ^ 2 - Ψ + s.w485201 a' * s.lam ^ 2 ∧ w492574 B y G (s.w485201 a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := w907836 hA h₀ c
  obtain ⟨C₂, proj⟩ := w625418 (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 42 + 1, ?_⟩
  filter_upwards [label, proj, w112552 h₀, w371382 n h₀ a', w823862 hA h₀, w175397 hA h₀
      (a' + 1) c
    (by omega), w180059 h₀, w028810 40, w861565 200 1, w687751 1 (C₁ + C₂ + 42), w163605 4, w639933 6 a',
    w825825 (a' + 1), w739528 40 0 a', w705811] with s label proj nodes loc w084097 w305471 sizes ht
        hl w513829 w108430 hti one hE
    ⟨e₀, anti, i₀, w991420⟩ 𝒮 j hj B G y R D ε hG hy hR hD hε hny
  rw [pow_one] at hl
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : x * s.lam = 1 := by rw [hx, inv_mul_cancel₀ l₀.ne']
  have w420966 : ∀ k, s.w109547 k = x ^ k := fun k => by rw [hx]; rfl
  have x₈ : x ≤ 1 / 8000 := by
    linarith [mul_le_mul_of_nonneg_left (show 8000 ≤ s.lam by linarith) x₀.le]
  have x₁ : ∀ k, k ≠ 0 → x ^ k ≤ x := fun k => pow_le_of_le_one x₀.le (by linarith)
  have x₃ : x ^ 16 ≤ x ^ 2 / 8000 := by
    linarith [pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 3 ≤ 16 by norm_num),
      mul_le_mul_of_nonneg_right x₈ (sq_nonneg x)]
  have w351761 := mul_le_mul_of_nonneg_left x₈ x₀.le
  have w190512 : 40 * s.w485201 (a' + 1) ≤ s.w485201 a' := by simpa using hE
  have w827325 := mul_le_mul_of_nonneg_right hti l₀.le
  rw [w420966, pow_one, mul_assoc, xl] at w827325
  have w857491 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ (by linarith) h
  have lt : 160 ≤ s.lam * s.t := by nlinarith
  have w123991 : (w999028 s.v066965 s.lam : ℝ) ≤ 2 * s.lam := w521046 l₀.le (by linarith)
  have t₁ : s.w109547 1 ≤ 1 / 8000 := by rw [w420966, pow_one]; exact x₈
  have w272175 : s.w109547 16 ≤ s.w109547 1 := w991420 (by norm_num)
  have w244480 : s.w109547 21 ≤ s.w109547 1 := w991420 (by norm_num)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have w013770 : (r : ℝ) * s.w456816 16 ≤ s.lam ^ 4 := by
    have : s.lam ^ 3 * 5 ≤ s.lam ^ 4 := by
      rw [show s.lam ^ 4 = s.lam ^ 3 * s.lam by ring]; gcongr; linarith
    nlinarith [hz.high, one_le_pow₀ (n := 3) (show 1 ≤ s.lam by linarith), w857491 (show 2 ≤ 3
        by norm_num)]
  obtain ⟨b, hb, w113447⟩ := (hy.shadow.v873474 hG.lift).v873474 hz.red
  have pick : ∀ p : w353565 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (e : (Fin (2 * r) → Fin (s.w253057 C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ e σ) ∧ (𝔼 σ, e σ) ≤ 5 * r * (s.w456816 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ b →
      w032032 u (R + 2 * s.lam * s.t) ∧ w681938 (𝒮 p).T j (ε * s.lam + s.w485201 a' * s.lam) (w963006 B.X (w831599
          B.X u)) ∧
        ∀ σ, Function.Injective (w748927 (w637941 p.1) ∘ σ) →
          dist (w784210 (A.res p.1).mass (w748927 _) (s.w456816 16) r (fun i => B.g (i + 1) • A.w420401 p.1 z₀)
              σ 0)
            ((𝒮 p).v133105 u) ≤ √(e σ) + (ε * s.lam + w999028 s.v066965 s.lam * s.w485201 (a' + 1) + 3 * s.w109547 16) +
                1) := fun p => by
    by_cases hp : p.1.1 ∈ b
    · exact ⟨0, 0, fun _ => le_rfl,
        by simp only [Pi.zero_apply, Finset.expect_const_zero]; positivity,
        fun h => (h hp).elim⟩
    obtain ⟨⟨⟨yo, sh, w510753, d⟩, lift⟩, red⟩ := w113447 p hp
    have n₁ := w572884 ((𝒮 p).v133105 (yo B.X)) (A.w420401 p.1 y)
    rw [((𝒮 p).w839020 _).2, (w194888 p.1 y).2, dist_comm] at n₁
    obtain ⟨u, e, e₀, e₁, h⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + w999028 s.v066965 s.lam * s.w485201 (a' + 1) + 3 * s.w109547 16) r _ sh w510753
      (by nlinarith [mul_le_mul_of_nonneg_right hε l₀.le,
            mul_nonneg (sub_nonneg.2 ht) (mul_nonneg (by linarith : (0 : ℝ) ≤ s.t) l₀.le)])
      hz.low w013770 ((w570184 p.1).2 hz.w484530) fun E hE => by
        rw [w379801.w046540, w379801.w460046]
        have box := w933315 (A.w420401 p.1 y) (w999028 s.v066965 s.lam • A.w420401 p.1 G) ((𝒮 p).v133105 (yo B.X))
          (w999028 s.v066965 s.lam • (𝒮 p).v133105 ((𝒮 p).T.G j E))
        rw [w903466.v039638] at box
        exact ((dist_triangle _ _ _).trans (add_le_add red (box.trans (add_le_add d
          (mul_le_mul_of_nonneg_left (lift E hE) (NNReal.coe_nonneg _)))))).trans_eq (by ring)
    exact ⟨u, e, e₀, e₁, fun _ => h⟩
  choose u err w052785 e₁' sh using pick
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err w013770 (fun i => (w840213
      _).2 hz.w484530)
    w052785 e₁'
  have hC₁ := w857491 (show C₁ ≤ C₁ + C₂ + 42 by omega)
  have h₄₂ := w857491 (show 42 ≤ C₁ + C₂ + 42 by omega)
  obtain ⟨fin, w638341, fib⟩ := w084097 r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.w484530 w013770
      (by nlinarith [hz.ht]) inj
  have w741417 : 0 < s.w456816 16 := by rw [← NNReal.coe_pos, w314219 l₀.le]; exact i₀ 16
  have w850081 := w592073 A.mass (z := fun i : Fin (s.w253057 C₀ + 1) => B.g (i + 1) • z₀) w741417 inj z₀
      hz.w484530
    (fun i a => by
      have e := congrArg w560912.v463997 (w814567 (B.g (i + 1)) z₀ a)
      rwa [w058570.v050755 (y := w560912.v777704 (z₀.step a)), w058570.w882102, w560912.w489059,
          w560912.w489059] at e) 0
  have hpos := w537885 A.mass (z := fun i : Fin (s.w253057 C₀ + 1) => B.g (i + 1) • z₀) w741417 inj z₀ (w831599
      B.Y G)
    hz.w484530 (fun i a => by conv_lhs => rw [w814567, ← w348128 B.Y G _ (B.w188252 (i + 1)), w446982]) 0
  have w573381 := IsRat.w219048 hA fin (w498170 A.mass σ 0)
  have w381964 := w627883 (w748927 ℚ) (s.w456816 16) r (fun i : Fin (s.w253057 C₀ + 1) => B.g (i + 1)) z₀ σ
  dsimp only at w381964
  set ξ := w784210 A.mass (w748927 ℚ) (s.w456816 16) r (fun i : Fin (s.w253057 C₀ + 1) => B.g (i + 1) • z₀) σ
  have m₀ : |(ξ 0).v463997| ≤ 2 * s.w109547 16 := by rw [w850081]; exact hz.mean
  have nu : w225675 (ξ 0) ≤ s.lam ^ 4 := (w936444.w722616 A.mass σ 0).trans w013770
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = 𝔼 i : Fin (s.w253057 C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (w748927 ℚ i)) ^ 2 :=
      ⟨_, rfl⟩
  obtain ⟨w, hw, w167091, hwP⟩ := proj 𝒮 B.X _ _ _ u
    (w250976.1 (B.w405995 (s.w361384 _ _ _) (s.w361384 _ _ _))).1.1 w573381 (by
      have : s.lam ^ 4 * 2 ≤ s.lam ^ 5 := by
        rw [show s.lam ^ 5 = s.lam ^ 4 * s.lam by ring]; gcongr; linarith
      linarith [w857491 (show 5 ≤ 16 by norm_num), one_le_pow₀ (n := 4) (show 1 ≤ s.lam by linarith)])
    (by nlinarith [hz.ht])
  refine ⟨w, Ψ, hΨ ▸ Finset.expect_nonneg fun i _ => sq_nonneg _, ⟨hw.mono (by linarith [hz.high])
      ?_,
    (v767560.w655158 ((w140289 B.X).1.w014900 (w140289 B.X).2) w (w348128 B.X _)).trans
      (w167091.trans (w991420 (by norm_num))), ?_⟩, ?_, ?_⟩
  · linarith [hz.ht, w857491 (show C₂ ≤ C₁ + C₂ + 42 by omega), pow_succ s.lam (C₁ + C₂ + 42),
      mul_le_mul_of_nonneg_left (show 3 ≤ s.lam by linarith) (pow_nonneg l₀.le (C₁ + C₂ + 42))]
  · refine ((w953472.v873474 ⟨b, hb, sh⟩ hwP).v873474 (good.v873474 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨⟨⟨w510753, w988505, w305471⟩, hw'⟩, ⟨w487514, w449928, nz⟩, w659846⟩ := hp
    have w723876 : w963006 B.X (w831599 B.X (u p)) B.X = w831599 B.X (u p) := by
      unfold w963006
      split_ifs with h
      exacts [w348128 B.X (u p) _ h.choose_spec, rfl]
    refine ⟨w963006 B.X (w831599 B.X (u p)), by rw [add_mul]; exact w988505,
      by rw [w723876]; exact (w032032.w831599 B.X w510753).mono (by nlinarith), ?_⟩
    rw [w723876]
    have d₂ := w659846 w449928 0 fun v h => nz v (by rw [← h, Nat.cast_zero])
    simp only [Nat.cast_zero] at d₂
    have := (dist_triangle4 _ _ _ _).trans (add_le_add_three ((w586893 p.1 (ξ 0).w219048 (ξ 0)).trans
      ((w979750 _).trans_le m₀)) d₂ (w305471 σ w449928))
    linarith [Real.sqrt_le_one.mpr w487514, mul_le_mul_of_nonneg_right w123991 (e₀ (a' + 1)).le,
      mul_le_mul_of_nonneg_left w190512 l₀.le]
  ·
    have w043592 := (hG.rat.range.w847700 A.mass).1
    have w250974 := w102475 B (s.w361384 _ _ _) (s.w361384 _ _ _) hy.rat.mean hG.rat.mean hy.w194650
      (w305471 𝒮 j hj B G hG) hG.off (hz.w305471.trans (by rw [w420966, w420966]; linarith [sq_nonneg x])) hpos
      (by rw [w850081, w420966]; exact hz.mean.trans (by rw [w420966]; linarith [sq_nonneg x]))
          (by rw [w420966]; linarith) le_rfl
    have w479669 : w225675 w ≤ w225675 (w831599 B.X (ξ 0)) + 3 * s.w109547 16 := by
      linarith [w572884 w (w831599 B.X (ξ 0)), dist_triangle w (w831599 B.X (ξ 0).w219048) (w831599 B.X (ξ
          0)),
        (w646289 B.X (ξ 0).w219048 (ξ 0)).trans_eq (w979750 (ξ 0))]
    have w974855 : w225675 (w831599 B.X (ξ 0)) ≤ s.lam ^ 4 := (w336074 (w140289 B.X).1 (w140289 B.X).2
        _).trans nu
    have T₁ := mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) w123991 2)
      (show (3 * s.w485201 (a' + 1)) ^ 2 ≤ s.w485201 (a' + 1) / 4 by
        nlinarith [e₀ (a' + 1), anti (Nat.zero_le a'), show s.w485201 0 = 1 from pow_zero _]) (sq_nonneg
            _) (by positivity)
    have m₁ : w225675 y + w999028 s.v066965 s.lam * w225675 G + 1 ≤ 4 * s.t * s.lam + 2 * s.lam + 1 := by
      linarith [mul_le_mul w123991 w043592 (w603083 G) (by linarith : (0 : ℝ) ≤ 2 * s.lam)]
    have T₂ : 20 * s.w109547 2 * (w225675 y + w999028 s.v066965 s.lam * w225675 G + 1) ≤ 1 := by
      rw [w420966]
      have e : x ^ 2 * (4 * s.t * s.lam + 2 * s.lam + 1) = 4 * (x * s.t) + 2 * x + x ^ 2 := by
        linear_combination (4 * s.t * x + 2 * x) * xl
      linarith [mul_le_mul_of_nonneg_left m₁ (sq_nonneg x), mul_le_mul_of_nonneg_left hl x₀.le]
    have T₃ : s.w109547 16 * w225675 (w831599 B.X (ξ 0)) ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left w974855 (pow_nonneg x₀.le 16)
      rw [show x ^ 16 * s.lam ^ 4 = x ^ 12 * (x * s.lam) ^ 4 by ring, xl, one_pow, mul_one, ← w420966]
          at this
      linarith [x₁ 12 (by norm_num)]
    have w259427 := mul_le_mul one (show 1 ≤ s.lam by linarith) zero_le_one (by linarith)
    have w846047 : s.w109547 16 ^ 2 ≤ 1 := pow_le_one₀ (by rw [w420966]; positivity) (by linarith)
    linarith [pow_le_pow_left₀ (w603083 _) w479669 2, mul_le_mul_of_nonneg_right w190512 (sq_nonneg
        s.lam),
      show Ψ ≤ w225675 z₀ ^ 2 - w225675 (ξ 0) ^ 2 + 2 by rw [hΨ, w381964]; linarith [Q₁]]
  · refine (hz.red.v873474 (good.v873474 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨red, ⟨-, w449928, -⟩, w659846⟩ := hp
    obtain ⟨w361913, -, -, prim⟩ := sizes r w013770
    have := w245455 p.1 (k := 2 * r) ((Nat.cast_le (α := ℝ)).1 (by
      push_cast; linarith [(prim p).1, w857491 (show 20 ≤ 52 by norm_num)])) (prim p).2 B.g_add z₀ ξ _
      (w748927 (w637941 p.1) ∘ σ) (w659846 w449928)
    rw [← hΨ] at this
    refine (dist_triangle4 _ (B.g p.1 • A.w420401 p.1 z₀) (A.w420401 p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.w420401 p.1 z₀)]
    linarith
end w357961.w080701
