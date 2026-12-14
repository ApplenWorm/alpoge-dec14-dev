module
public import P.M89751
public import P.M43911

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870
open w439130.w056610 w439130.w534333 Real

namespace w438568

variable {a : ℕ} {G G' : ℕ → ℕ}

theorem w169921 (hS : v155653 a G G') {g j s : ℕ} (hs : G'^[(j + 1) * G' g] g ≤ s) :
    G^[2 * (j + 1) * G g] g ≤ s ∧ G (G g) ≤ s ∧ 2 * (j + 1) * g ≤ s ∧ 1 ≤ G g := by
  have hG := hS.1
  have h1 : G g ≤ G' g := by simpa using hS.le (i := 1) (by norm_num) (le_refl g)
  have h2 : g ≤ G g := by have := hG.v707039 g; omega
  have hpos : 1 ≤ G g := by have := hG.v707039 g; omega
  have h3 : 2 * (j + 1) * G g ≤ 99 * ((j + 1) * G' g) :=
    calc 2 * (j + 1) * G g = 2 * ((j + 1) * G g) := by ring
      _ ≤ 99 * ((j + 1) * G' g) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h1)
  have w378092 : G^[2 * (j + 1) * G g] g ≤ s := (hS.w324033 h3 g).trans hs
  refine ⟨w378092, ?_, ?_, hpos⟩
  · have h4 : G^[2] g ≤ G^[2 * (j + 1) * G g] g :=
      hG.w496146 (Nat.le_mul_of_pos_right _ hpos |>.trans' (by omega)) le_rfl
    exact h4.trans w378092
  · exact (Nat.mul_le_mul_left (2 * (j + 1)) h2).trans
      ((Nat.le_add_left _ _).trans ((hG.w877084 _ g).trans w378092))

theorem w183499 (hG : w733139 a G) {g s : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : w790775 a P T) (hP : w260337 g P T) (hs : G (G g) ≤ s) {F : Type} [Field F] {z : v294081 P.K F}
    (hz : w845992 s (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ s := le_trans (by have := hG.v707039 g; have := hG.v707039 (G g); omega) hs
  have hx : ∀ b, P.x b ∈ z.A := fun b =>
    hz _ (v875870.w753611.w968506 hg (hP.2.2.1 b))
  have hq : w913216 g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    nlinarith
  have ha : w854558 (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot g (Fin (P.M + 1)) P.x _ hcard hP.2.2.1 hq
  have h0 : z.val (aeval P.x (P.g j)) ≠ 0 := left_ne_zero_of_mul_eq_one (hG.v422543 hT.1.1 hs hz ha hj)
  rwa [(w637777.w958761 z P.x hx (P.g j)).2] at h0

end w438568

open w438568 in
theorem w647340 : w438568 := by
  intro hPL hC a G G' hS w572634 w786050 g j s N E P T m k r f hT w768197 hD hf w029106 hs F _ _ z hz
  have hG := hS.1
  obtain ⟨w378092, w017262, hjs, w417284⟩ := w169921 hS hs
  have w391614 : G g ≤ s := le_trans (by have := hG.v707039 (G g); omega) w017262
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ + 1 = 2 * (j + 1) * G g :=
    ⟨_, Nat.sub_add_cancel (Nat.mul_pos (by omega) w417284 : 0 < 2 * (j + 1) * G g)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : w877358 F → ℝ := fun w => log (⨆ i, w.norm (z.val (f i)))
  set a2 : w877358 F → ℝ := fun w => log (⨆ b, w.norm (z.val (P.x b)))
  set c : w877358 F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : w877358 F → ℝ := fun w => w921011 P (z.val ∘ P.x) w
  set B : w877358 F → ℝ := fun w => log (w.bound N)
  have hloc : ∀ w : w877358 F, ∃ u, w012146 s P T u ∧ a1 w - k * a2 w ≤
      m * (log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) + mt w) + (m + 1) * B w +
        c w / ((j₁ : ℝ) + 1) :=
    fun w => w786050 g j₁ s N E P T m k r f hT w768197 hD hf w029106 (by rw [hj₁]; exact w378092) F z w hz
  obtain ⟨-, w062919⟩ := w572634 g P T m k r f hT w768197 hD
  obtain ⟨hcf, hcs⟩ := w062919 F z (v875870.w753611.w584223 w391614 hz.w630204)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have w350689 : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := w675116.w069423 hPL (z.val ∘ f)
  have w158765 : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) :=
    w675116.w069423 hPL (z.val ∘ P.x)
  have w460024 : mt.support.Finite :=
    w675116.w713309 hC P _ (w183499 hG hT w768197.1 w017262 hz.w630204)
  have w486041 : ∑ᶠ w, mt w = finrank ℚ F * P.w372658 (z.val ∘ P.x) := w675116.w810898 hC P _
  have hBf : B.support.Finite := w675116.w874163 hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine v875870.w753611.v831672 hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, w637777.w557432 z (one_mem _)]
    exact map_one z.φ
  have w587115 : 0 ≤ log ((N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have w430589 : S.Finite := (((w350689.1.union w158765.1).union hcf).union w460024).union hBf
  have w333658 : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ w430589.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← w675116.w741434 w430589 fun w hw => (w333658 w hw).1]
    exact w350689.2
  have e2 : ∑ w ∈ w430589.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← w675116.w741434 w430589 fun w hw => (w333658 w hw).2.1]
    exact w158765.2
  have w694113 : ∑ w ∈ w430589.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← w675116.w741434 w430589 fun w hw => (w333658 w hw).2.2.1]
    exact hcs'
  have w033666 : ∑ w ∈ w430589.toFinset, mt w = finrank ℚ F * P.w372658 (z.val ∘ P.x) := by
    rw [← w675116.w741434 w430589 fun w hw => (w333658 w hw).2.2.2.1]
    exact w486041
  have w574061 : ∑ w ∈ w430589.toFinset, B w = 2 * finrank ℚ F * log ((N : ℕ) : ℝ) := by
    rw [← w675116.w741434 w430589 fun w hw => (w333658 w hw).2.2.2.2]
    exact hN N
  set w810378 := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set w525304 := P.w372658 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have w513829 : (j₁ : ℝ) + 1 = 2 * ((j : ℝ) + 1) * G g := by exact_mod_cast hj₁
  have w914767 : (0 : ℝ) < G g := by exact_mod_cast w417284
  have w937357 : (∑ w ∈ w430589.toFinset, c w) / ((j₁ : ℝ) + 1) ≤ (d + X) / (2 * ((j : ℝ) + 1)) := by
    rw [w513829, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ w ∈ w430589.toFinset, c w) * (2 * ((j : ℝ) + 1)) ≤ G g * (d + X) * (2 * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right w694113 (by positivity)
      _ = (d + X) * (2 * ((j : ℝ) + 1) * G g) := by ring
  have hh : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
    rw [← add_div, div_eq_div_iff (by positivity) hj0.ne']
    ring
  have w653761 : 1 / (2 * ((j : ℝ) + 1)) * X + 1 / (2 * ((j : ℝ) + 1)) * X = 1 / ((j : ℝ) + 1) * X := by
    rw [← add_mul, hh]
  have he1 : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith
  have hed : 1 / (2 * ((j : ℝ) + 1)) * d ≤ d := mul_le_of_le_one_left hd.le he1
  have w938372 : (d + X) / (2 * ((j : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) * d + 1 / (2 * ((j : ℝ) + 1)) * X := by
    ring
  have w490760 : 0 ≤ d * log ((N : ℕ) : ℝ) := mul_nonneg hd.le w587115
  have heX : 0 ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_nonneg (by positivity) hX
  have w660390 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | w155656
  ·
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ w430589.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ w430589.toFinset, (B w + c w / ((j₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        simp only [hm0, zero_mul, zero_add, one_mul] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, w574061] at hsum
    have key : w810378 ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ hd]
    calc w810378 ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := key
      _ = (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + (2 * log ((N : ℕ) : ℝ) + 1) * d := by rw [w660390]; ring
      _ = _ := by rw [hm0]; ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast w155656
    have hM : (0 : ℝ) < m := by linarith
    set ℓ : w877358 F → ℝ := fun w => (a1 w - k * a2 w - c w / ((j₁ : ℝ) + 1)) / m - mt w with w798715
    have w122429 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := w333658 w hw
      simp only [w798715, h1, h2, h3, h4]
      ring
    have w107070 : ℓ.support.Finite := w430589.subset fun w hw => by
      by_contra hn
      exact hw (w122429 w hn)
    have hbound : ∀ w : w877358 F, ∃ u, w012146 s P T u ∧
        ℓ w ≤ log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) + log (w.bound (N * N)) := by
      intro w
      obtain ⟨u, hu, hw⟩ := hloc w
      refine ⟨u, hu, ?_⟩
      obtain ⟨hB1, w536209, -⟩ := hb w N N
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have w808111 : log (w.bound (N * N)) = 2 * B w := by
        rw [w536209, Real.log_mul (by linarith) (by linarith)]
        ring
      have w132369 : B w * 1 ≤ B w * m := mul_le_mul_of_nonneg_left hM1 hB0
      rw [w808111]
      simp only [w798715]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := hz.frames (N * N) ℓ w107070 hbound
    rw [w675116.w741434 w430589 w122429] at hl
    have hsplit : ∑ w ∈ w430589.toFinset, ℓ w =
        (w810378 - k * X - (∑ w ∈ w430589.toFinset, c w) / ((j₁ : ℝ) + 1)) / m - d * w525304 := by
      rw [← e1, ← e2, ← w033666]
      simp only [w798715, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hNN : log (((N * N : ℕ+) : ℕ) : ℝ) = 2 * log ((N : ℕ) : ℝ) := by
      have w595136 : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul w595136 w595136]
      ring
    rw [hsplit, hNN] at hl
    have w087246 : w810378 - k * X - (∑ w ∈ w430589.toFinset, c w) / ((j₁ : ℝ) + 1) ≤
        (d * w525304 + 1 / ((s : ℝ) + 1) * X + E + 2 * d * (2 * log ((N : ℕ) : ℝ))) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((s : ℝ) + 1) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (j + 1) * g : ℕ) : ℝ) ≤ s := by exact_mod_cast hjs
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := w768197.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1))]
    have w817308 : (m : ℝ) / ((s : ℝ) + 1) * X ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have w290392 : 1 / ((s : ℝ) + 1) * X * m = (m : ℝ) / ((s : ℝ) + 1) * X := by ring
    have hmN : 0 ≤ (m : ℝ) * (d * log ((N : ℕ) : ℝ)) := mul_nonneg hM.le w490760
    have key : w810378 ≤ m * w525304 * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E +
        (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by
      linarith
    have w426862 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc w810378 ≤ m * w525304 * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E + (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := key
      _ = m * w525304 * d + (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + m * E / d * d +
          (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by rw [w660390, w426862]
      _ = _ := by ring

end w439130.w777336
