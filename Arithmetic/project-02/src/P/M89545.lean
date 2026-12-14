import P.M40020

noncomputable section

open Filter Topology

namespace w439130.w705092.Order

variable {ι : Type}

private lemma w505895 {o : ι → ι → ℝ} (h : w595562 o) {κ : Type} [Fintype κ]
    (x : κ → ι) (u : κ → ℂ) (hu : ∑ a, u a = 0) :
    4 * Real.pi * |∑ a, ∑ b, o (x a) (x b) * (u a).re * (u b).im| ≤ (∑ a, ‖u a‖) ^ 2 := by
  let e := Fintype.equivFin κ
  have key := h _ (x ∘ e.symm) (u ∘ e.symm) (by
    simpa [Function.comp_apply] using (e.symm.sum_comp u).trans hu)
  have h1 : ∑ i, ‖(u ∘ e.symm) i‖ = ∑ a, ‖u a‖ := e.symm.sum_comp (fun a => ‖u a‖)
  have h2 : ∑ i, ∑ j, o ((x ∘ e.symm) i) ((x ∘ e.symm) j) * ((u ∘ e.symm) i).re * ((u ∘ e.symm) j).im =
      ∑ a, ∑ b, o (x a) (x b) * (u a).re * (u b).im := by
    rw [← e.symm.sum_comp (fun a => ∑ b, o (x a) (x b) * (u a).re * (u b).im)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact e.symm.sum_comp (fun b => o (x (e.symm i)) (x b) * (u (e.symm i)).re * (u b).im)
  rwa [h1, h2] at key

private lemma w607388 {o : ι → ι → ℝ} (h : w595562 o) (v : ι → ℂ) (A : Finset ι)
    (i₀ : ι) (w : ℂ) (hw : w + ∑ i ∈ A, v i = 0) :
    4 * Real.pi * |o i₀ i₀ * w.re * w.im + ∑ j ∈ A, o i₀ j * w.re * (v j).im +
      ∑ i ∈ A, (o i i₀ * (v i).re * w.im + ∑ j ∈ A, o i j * (v i).re * (v j).im)| ≤
      (‖w‖ + ∑ i ∈ A, ‖v i‖) ^ 2 := by
  have key := w505895 h (κ := Option A) (fun a => a.elim i₀ fun i => i.1)
    (fun a => a.elim w fun i => v i.1) (by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      rw [Finset.sum_coe_sort A v]
      exact hw)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at key
  rw [Finset.sum_coe_sort A (fun i => ‖v i‖)] at key
  convert key using 4
  · rw [Finset.sum_coe_sort A (fun j => o i₀ j * w.re * (v j).im)]
  · rw [← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_coe_sort A (fun j => o i.1 j * (v i.1).re * (v j).im)]

theorem w656741 : w145668 := by
  classical
  intro ι o v M l hM ho hA w573381
  have hl : 0 ≤ l := by simpa using hA ∅
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa [tsum_empty] using hl
  have w646646 : 0 ≤ M := (abs_nonneg _).trans (hM i₀ i₀)
  have w220495 : ∀ i j (z z' : ℂ), |o i j * z.re * z'.im| ≤ M * ‖z‖ * ‖z'‖ := fun i j z z' => by
    rw [abs_mul, abs_mul]
    gcongr
    · exact hM i j
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z'
  have hsum : ∀ A : Finset ι, ∑ i ∈ A, ‖v i‖ ≤ √l := fun A =>
    (le_abs_self _).trans (Real.abs_le_sqrt (hA A))
  have ha : Summable fun i => ‖v i‖ := summable_of_sum_le (fun i => norm_nonneg _) hsum
  set f : ι × ι → ℝ := fun p => o p.1 p.2 * (v p.1).re * (v p.2).im with w059655
  have hf : Summable f := by
    refine Summable.of_norm_bounded
      ((ha.mul_of_nonneg ha (fun i => norm_nonneg _) (fun i => norm_nonneg _)).mul_left M) fun p => ?_
    rw [Real.norm_eq_abs, ← mul_assoc]
    exact w220495 _ _ _ _
  have hT : ∑' i, ∑' j, o i j * (v i).re * (v j).im = ∑' p, f p := hf.tsum_prod.symm
  have w728137 : Tendsto (fun A : Finset ι => A ×ˢ A) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun A B hAB => Finset.product_subset_product hAB hAB)
      (fun p => ⟨{p.1, p.2}, by simp [Finset.mem_product]⟩)
  have hD : Tendsto (fun A : Finset ι => ∑ i ∈ A, ∑ j ∈ A, f (i, j)) atTop (𝓝 (∑' p, f p)) := by
    have := (hf.hasSum : Tendsto (fun s : Finset (ι × ι) => ∑ p ∈ s, f p) atTop _).comp w728137
    simpa [Function.comp_def, Finset.sum_product] using this
  have hw : Tendsto (fun A : Finset ι => ‖∑ i ∈ A, v i‖) atTop (𝓝 0) := by
    simpa using (w573381 : Tendsto (fun A : Finset ι => ∑ i ∈ A, v i) atTop _).norm
  let φ : ℝ → ℝ := fun s => (s + √l) ^ 2 + 4 * Real.pi * (M * s ^ 2 + 2 * M * s * √l)
  have hφ : Tendsto (fun A : Finset ι => φ ‖∑ i ∈ A, v i‖) atTop (𝓝 l) := by
    have hc : Continuous φ := by fun_prop
    have := (hc.tendsto 0).comp hw
    simpa [φ, Function.comp_def, Real.sq_sqrt hl] using this
  have hbound : ∀ A : Finset ι, 4 * Real.pi * |∑ i ∈ A, ∑ j ∈ A, f (i, j)| ≤ φ ‖∑ i ∈ A, v i‖ := by
    intro A
    set w : ℂ := -∑ i ∈ A, v i with w032782
    have hs : ‖∑ i ∈ A, v i‖ = ‖w‖ := by rw [w032782, norm_neg]
    have key := w607388 ho v A i₀ w (by rw [w032782]; ring)
    rw [Finset.sum_add_distrib, ← add_assoc] at key
    set D := ∑ i ∈ A, ∑ j ∈ A, o i j * (v i).re * (v j).im
    set E := o i₀ i₀ * w.re * w.im + ∑ j ∈ A, o i₀ j * w.re * (v j).im +
      ∑ i ∈ A, o i i₀ * (v i).re * w.im
    have hS := hsum A
    have hE : |E| ≤ M * ‖w‖ ^ 2 + 2 * M * ‖w‖ * √l := by
      have h1 : |∑ j ∈ A, o i₀ j * w.re * (v j).im| ≤ M * ‖w‖ * √l := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ A, |o i₀ j * w.re * (v j).im| ≤ ∑ j ∈ A, M * ‖w‖ * ‖v j‖ :=
              Finset.sum_le_sum fun j _ => w220495 _ _ _ _
          _ = M * ‖w‖ * ∑ j ∈ A, ‖v j‖ := by rw [Finset.mul_sum]
          _ ≤ M * ‖w‖ * √l := by gcongr
      have h2 : |∑ i ∈ A, o i i₀ * (v i).re * w.im| ≤ M * ‖w‖ * √l := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ A, |o i i₀ * (v i).re * w.im| ≤ ∑ i ∈ A, M * ‖w‖ * ‖v i‖ :=
              Finset.sum_le_sum fun i _ => (w220495 _ _ _ _).trans_eq (by ring)
          _ = M * ‖w‖ * ∑ i ∈ A, ‖v i‖ := by rw [Finset.mul_sum]
          _ ≤ M * ‖w‖ * √l := by gcongr
      have h0 := w220495 i₀ i₀ w w
      calc |E| ≤ |o i₀ i₀ * w.re * w.im| + |∑ j ∈ A, o i₀ j * w.re * (v j).im| +
            |∑ i ∈ A, o i i₀ * (v i).re * w.im| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ M * ‖w‖ * ‖w‖ + M * ‖w‖ * √l + M * ‖w‖ * √l := by gcongr
        _ = M * ‖w‖ ^ 2 + 2 * M * ‖w‖ * √l := by ring
    have hD' : |D| ≤ |E + D| + |E| := by
      calc |D| = |(E + D) + -E| := by ring_nf
        _ ≤ |E + D| + |-E| := abs_add_le _ _
        _ = |E + D| + |E| := by rw [abs_neg]
    have hpi : 0 ≤ 4 * Real.pi := by positivity
    show 4 * Real.pi * |D| ≤ φ ‖∑ i ∈ A, v i‖
    rw [hs]
    calc 4 * Real.pi * |D| ≤ 4 * Real.pi * |E + D| + 4 * Real.pi * |E| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hD' hpi
      _ ≤ (‖w‖ + ∑ i ∈ A, ‖v i‖) ^ 2 + 4 * Real.pi * (M * ‖w‖ ^ 2 + 2 * M * ‖w‖ * √l) := by
          gcongr
      _ ≤ φ ‖w‖ := by
          simp only [φ]
          gcongr
  have hlim := le_of_tendsto_of_tendsto' ((hD.abs).const_mul (4 * Real.pi)) hφ hbound
  rwa [hT]

end w439130.w705092.Order
