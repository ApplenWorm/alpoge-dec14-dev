import P.M49162

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704
open scoped Classical

private theorem v578396 {V M w608293 χ L f d w751243 η A' W V₀ w119390 w056814 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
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

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem w789272 : w517584 := by
  intro pl w097175 ch core ar g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, w870350⟩ := ar g n hg
  refine ⟨N₀, A₀, fun d m ε hm hε => ?_⟩
  obtain ⟨w751243, w539986, w359813⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := w751243 * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + w751243) * |A₀| + w751243 * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => w097175 d s ε₁ p1
  obtain ⟨A', hc⟩ := w359813 m hm
  refine ⟨m * (m - 1) / 2 * (w751243 * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + w751243) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, w387345, hV, w495259⟩ := w870350 F K C hgen
  refine ⟨Y, s, b, V, ⟨w387345.branch, ⟨w387345.branch.inj, w387345.ne, w387345.w050415⟩, w387345.rat.1, w387345.card⟩, w387345.height, hV, ?_⟩
  intro E _ _ _ X R N f γ γ' hFE hX hR hli w217862 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [w217862, ((ch K X).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, w477261, hmo⟩ := hP s F hd b ⟨w387345.branch.inj, w387345.ne, w387345.w050415⟩
  have w055743 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := w477261.1; omega)
    (by positivity) hX w387345 hmo (w495259 m hm r p.1 p.2 u w477261 ε₂ p2) hR w217862 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w304552 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have w626069 : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := w387345.card; omega))
  have x1 : 0 ≤ ε₂ * (w751243 * d) := by positivity
  have w838305 : 0 ≤ ε₂ * ((ε₁ + w751243) * |A₀|) := by positivity
  have fin := v578396 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 w539986 hH hε p1 p2 rfl w387345.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) w626069 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end w439130.w893729.v010040
