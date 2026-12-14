import P.M64888
import P.M18947

noncomputable section

namespace w439130.w618655

open w893729 w893729.v010040
open Module w902588 NumberField w848704
open scoped Classical

private theorem w735430 {V M w608293 χ L f d w751243 η A' W V₀ w119390 w056814 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (w539986 : 0 ≤ w751243) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (w752705 : W ≤ a * (H + 1)) (w626069 : w119390 ≤ w056814)
    (e1 : w751243 * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (w694113 : ε₂ * (ε₁ + w751243) * a ≤ ε / 3) (w033666 : ε₂ * w751243 * d ≤ ε)
    (h : V ≤ M * ((w608293 + χ * L) / f + w751243 * η) + A' + (V₀ + ε₂ * (H + 1) + w119390) + ε₂ * (η + w751243 * (W + L + 1))) :
    V ≤ V₀ + M * ((w608293 + (χ + ε) * L) / f + ε * H) +
      (M * (w751243 * ε₁ * (a + 1)) + A' + ε₂ + w056814 + ε₂ * (ε₁ + w751243) * (a + 1)) := by
  have w646646 : 0 ≤ M := by linarith
  have w747348 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have w583709 : w751243 * η ≤ ε / 3 * H + w751243 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left w747348 w539986
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have w462446 : M * (w751243 * η) ≤ M * (ε / 3 * H + w751243 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left w583709 w646646
  have w810668 : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have w623347 : ε₂ * (η + w751243 * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + w751243) * (a + 1) := by
    have c1 : w751243 * (W + 1) ≤ w751243 * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) w539986
    have c2 : ε₂ * (η + w751243 * (W + 1)) ≤ ε₂ * ((ε₁ + w751243) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have w915672 := mul_le_mul_of_nonneg_right w694113 hH
    have w905775 : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have w355749 : ε₂ * w751243 * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * w751243 ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans w033666
    have c2 : ε₂ * w751243 * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have w331617 : (w608293 + (χ + ε) * L) / f = (w608293 + χ * L) / f + ε * L / f := by ring
  rw [w331617]
  nlinarith

private theorem small {α : Type} [v074912 α] {x : α → ℝ} {y : α → w639696} (hx : w733139 x) (hy : w733139 y) :
    ∃ e : α → ℝ, w733139 (fun a => v874003 (e a)) ∧ ∀ a, 0 < (y a).val → 0 < e a ∧ e a * x a ≤ (y a).val / 3 :=
  ⟨fun a => (y a).val / (3 * (|x a| + 1)), hy.w874928 (by fun_prop) fun a => by linarith [abs_nonneg (x a)],
    fun a h => ⟨by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self (x a)]⟩⟩

theorem w332759 : w489486 := by
  intro pl ch ⟨c₁, t₁, w097175⟩ ⟨c₂, c₃, t₂, t₃, core⟩ ⟨cN, w929975, A, w975862, w563421, t₄, ar⟩
  obtain ⟨f₁, u₁, v₁⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × w639696) (y := fun p => p.2.2.2.2.2)
    (x := fun p => c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * |w929975 (p.1, p.2.1)|) (by fun_prop) (by fun_prop)
  have w₁ : w733139 f₁ := u₁.w443212
  obtain ⟨f₂, w188269, v₂⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × w639696) (y := fun p => p.2.2.2.2.2)
    (x := fun p => (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * |w929975 (p.1, p.2.1)| +
      c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * p.2.2.2.1 + 1) (by fun_prop) (by fun_prop)
  have w₂ : w733139 f₂ := w188269.w443212
  have w₃ : w733139 fun p : ℕ × ℕ × ℕ × ℕ × ℕ × w639696 => A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, v874003 (f₁ p)), v874003 (f₂ p)) :=
    t₄.comp (.v908891 (by fun_prop) (.v908891 (by fun_prop) (.v908891 (by fun_prop) (.v908891 (by fun_prop) (.v908891
      (w396559.v284890 (f := fun q : (ℕ × ℕ × ℕ × ℕ × ℕ × w639696) × ℕ => c₁ (q.1.2.2.2.1, q.2, v874003 (f₁ q.1)))
        (t₁.comp (.v908891 (by fun_prop) (.v908891 (by fun_prop) (u₁.comp (by fun_prop))))) (by fun_prop)) w188269)))))
  refine ⟨cN, w929975, fun p => p.2.2.2.2.1 * (p.2.2.2.2.1 - 1) / 2 *
      (c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * f₁ p * (|w929975 (p.1, p.2.1)| + 1)) +
      c₃ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1, p.2.2.2.2.1) + f₂ p + A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, v874003 (f₁ p)), v874003 (f₂ p)) +
      f₂ p * (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * (|w929975 (p.1, p.2.1)| + 1), w975862, w563421,
    .w896357 (.w896357 (by fun_prop) w₃) (by fun_prop), fun g n hg => ?_⟩
  obtain ⟨n₀, n₁, N₀, A₀, w240417, eA, h₀, h₁, hodd, w870350⟩ := ar g n hg
  refine ⟨N₀, A₀, w240417, eA, fun J d m ε hm hε => ⟨_, rfl, ?_⟩⟩
  obtain ⟨w751243, w164545, w539986, w359813⟩ := core g d N₀ J hg
  obtain ⟨A', w062442, hc⟩ := w359813 m hm
  obtain ⟨p1, e1⟩ := v₁ (g, n, J, d, m, v874003 ε) hε
  obtain ⟨p2, e2⟩ := v₂ (g, n, J, d, m, v874003 ε) hε
  dsimp only at e1 e2 ⊢
  rw [← w240417, ← eA, ← w164545] at e1 e2 ⊢
  rw [← w062442]
  generalize f₁ (g, n, J, d, m, v874003 ε) = ε₁ at p1 e1 e2 ⊢
  generalize f₂ (g, n, J, d, m, v874003 ε) = ε₂ at p2 e2 ⊢
  obtain ⟨a, w986238⟩ : ∃ a, a = ∑ s ∈ Finset.range (N₀ + 1), c₁ (d, s, v874003 ε₁) := ⟨_, rfl⟩
  rw [← w986238]
  choose P w512847 hP using fun s => w097175 d s ε₁ p1
  clear w240417 eA w164545 w062442 v₁ v₂ w₃ core ar
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, w387345, hV, w495259⟩ := w870350 F K C hgen
  refine ⟨Y, s, b, V, ⟨w387345.branch, ⟨w387345.branch.inj, w387345.ne, w387345.w050415⟩, w387345.rat.1, w387345.card⟩, w387345.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli w217862 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [w217862, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, w477261, hmo⟩ := hP s F hd b ⟨w387345.branch.inj, w387345.ne, w387345.w050415⟩
  have ha : ∀ j, w467944 (p.2 j) ≤ a := fun j => (w512847 s p hp j).trans (w986238 ▸ Finset.single_le_sum
    (f := fun s => c₁ (d, s, v874003 ε₁)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by have := w387345.card; omega)))
  have w055743 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := w477261.1; omega)
    (by positivity) w387345 hmo (w495259 J m hm r p.1 a p.2 u ha w477261 ε₂ p2) hR w217862 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w304552 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have x1 : 0 ≤ ε₂ * (w751243 * d) := by positivity
  have w838305 : 0 ≤ ε₂ * ((ε₁ + w751243) * |A₀|) := by positivity
  have fin := w735430 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 w539986 hH hε p1 p2 rfl w387345.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end w439130.w618655
