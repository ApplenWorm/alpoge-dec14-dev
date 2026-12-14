module
public import P.M92711
public import P.M81457
public import P.M44948
public import P.M37589

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w821227
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {N : w816164 M}

theorem w867866 {C : ℝ≥0} (w819175 : C ≠ 0) {x y : M.F} {e : w033884 (M.Sub Unit)} {c : ℝ}
    (h : w357961.w560388.w623087 x (e • C⁻¹ • y) c) : w357961.w560388.w623087 (C • x) (e • y) (C * c) := by
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast w819175
  have w690237 : C⁻¹ ≠ 0 := inv_ne_zero w819175
  unfold w357961.w560388.w623087 at h ⊢
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := h.1 (a / C)
    rw [w560912.w927538 w819175, w033884.w927538]
    rw [w033884.w927538, w560912.w927538 w690237] at h1
    have e1 : (a / C - c) / ((C⁻¹ : ℝ≥0) : ℝ) = a - C * c := by
      rw [NNReal.coe_inv]; field_simp
    rwa [e1] at h1
  · have h2 := h.2 (a / C)
    rw [w560912.w927538 w819175, w033884.w927538]
    rw [w033884.w927538, w560912.w927538 w690237] at h2
    have e2 : a / C / ((C⁻¹ : ℝ≥0) : ℝ) = a := by rw [NNReal.coe_inv]; field_simp
    have w694113 : (a - C * c) / C = a / C - c := by field_simp
    rw [e2] at h2
    rw [w694113]
    exact h2

theorem w759496 (D : ℕ) (s : (w702044 p)ˣ) :
    ((w920300.w296662.w717125 D s : (w702044 p)ˣ) : w702044 p) ^ p ^ D = s := by
  have h := (iterateFrobeniusEquiv (w702044 p) p D).apply_symm_apply (s : w702044 p)
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
  exact h

theorem w328351 {w : M.F} (hn : w225675 (v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418)) = w225675 w)
    (w974735 : w530770 (w628217.w220534 _ N.up) (v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418)) = w530770 N.up w)
    (hdn : w530770 (w628217.w220534 _ N.w807418) (v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418)) = w530770 N.w807418 w) :
    w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) N.up (v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418)) = -w530770 N.w807418 w ∧
      w628217.v748064 OnePoint.infty N.w807418 (v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418)) = -w530770 N.up w ∧
      (v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418)).v201174 ≤ -w530770 N.up w - w530770 N.w807418 w := by
  set h := v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418) with hh
  have H := w518792 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418)
  rw [← hh] at H
  have w254759 : ((0 : w702044 p) : OnePoint (w702044 p)) ≠ ((1 : w702044 p) : OnePoint (w702044 p)) := by simp
  have w806280 : ((0 : w702044 p) : OnePoint (w702044 p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have w645714 : ((1 : w702044 p) : OnePoint (w702044 p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have w339905 : N.up ⊞₂ N.w807418 = 0 := N.w224517
  have w013774 : N.w807418 ⊞₂ N.up = 0 := N.w224517.symm
  have u0 := w628217.w935685 (ξ := h) (s := ((0 : w702044 p) : OnePoint (w702044 p))) (z := N.up) (z' := N.w807418)
  rw [w339905, w628217.w831344, hdn] at u0
  have w615437 := w628217.w935685 (ξ := h) (s := OnePoint.infty) (z := N.w807418) (z' := N.up)
  rw [w013774, w628217.w831344, w974735] at w615437
  have w702372 := w145365 p w806280 N.up 0 H.fin
  rw [w628217.w831344, w360789, w044525, w974735] at w702372
  have li := w145365 p w806280 0 N.w807418 H.fin
  rw [w628217.w831344, w305512, w044525, hdn] at li
  have c1 := w628217.w863831 (ξ := h) (s := ((1 : w702044 p) : OnePoint (w702044 p))) (z := w)
  have c2 := (le_abs_self _).trans (w248048 w (h.v892529 ((1 : w702044 p) : OnePoint (w702044 p))))
  rw [w628217.w528274, hn] at c2
  have hE := H.eq
  have hsum : w628217.w943908 (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418) h =
      w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) N.up h + w628217.v748064 ((1 : w702044 p) : OnePoint (w702044 p)) w h +
        w628217.v748064 OnePoint.infty N.w807418 h - h.v201174 := by
    classical
    unfold w628217.w943908 w357961.w560388.w592841
    rw [Finset.sum_insert (by simp [w254759, w806280]), Finset.sum_insert (by simp [w645714]), Finset.sum_singleton]
    simp [w357961.w560388.w741632, w254759.symm, w806280.symm, w645714.symm]
    ring
  rw [hsum, hn] at hE
  have hsq : w225675 w ^ 2 = w225675 w * w225675 w := sq _
  refine ⟨by linarith, by linarith, by linarith⟩

theorem w075194 (w523976 : ∀ a, N.up.v008408 {a} = 0) (w070485 : N.up.v463997 = 0)
    (w070265 : N.w807418.v463997 = 0) {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.v286093 p D c y) :
    ∃ ξ : w250134 p M, ξ.w106031 ∧
      (∃ K : ℝ, ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 → ∀ D : ℕ,
        w357961.w560388.w623087 (ξ.v892529 ((s : w702044 p) : OnePoint (w702044 p)))
          (w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹ • y) (K / (p : ℝ) ^ D)) ∧
      w628217.v748064 ((0 : w702044 p) : OnePoint (w702044 p)) N.up ξ = -w530770 N.w807418 y ∧
      w628217.v748064 OnePoint.infty N.w807418 ξ = -w530770 N.up y ∧
      ξ.v201174 ≤ -w530770 N.up y - w530770 N.w807418 y := by
  obtain ⟨C, w163632, w752278⟩ := w056902 w523976 htop hbot hfp
  have w819175 : C ≠ 0 := w163632.ne'
  have w050874 : (C : ℝ) ≠ 0 := by exact_mod_cast w819175
  set h := v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up (C⁻¹ • y) N.w807418) with hh
  have w423081 : ∀ s : OnePoint (w702044 p), h.v892529 s = w915879 N (C⁻¹ • y) s := fun s =>
    w865830 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up (C⁻¹ • y) N.w807418) s
  have w240097 : ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 → ∀ D : ℕ,
      w357961.w560388.w623087 (h.v892529 ((s : w702044 p) : OnePoint (w702044 p)))
        (w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D) := by
    intro s hs D
    have h1 := w752278 D (w920300.w296662.w717125 D s) (by rw [w759496]; exact hs)
    rw [w759496] at h1
    rw [w423081]
    exact h1
  obtain ⟨hn, w974735, hdn⟩ := w833065.w320487 w523976 w070485 w070265 htop hbot w163632 w240097
  obtain ⟨w450000, w492569, w451517⟩ := w328351 hn w974735 hdn
  have H := w518792 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up (C⁻¹ • y) N.w807418)
  rw [← hh] at H
  have hiu : w530770 N.up (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * w530770 N.up y := w659468 _ _ _
  have w759487 : w530770 N.w807418 (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * w530770 N.w807418 y := w659468 _ _ _
  rw [NNReal.coe_inv] at hiu w759487
  refine ⟨C • h, H.fin.smul C, ⟨3 * C, fun s hs D => ?_⟩, ?_, ?_, ?_⟩
  · rw [w628217.w407761]
    have h2 := w867866 w819175 (w240097 s hs D)
    have e : (3 * (C : ℝ)) / (p : ℝ) ^ D = C * (3 / (p : ℝ) ^ D) := by ring
    rw [e]
    exact h2
  · rw [w628217.w148742, w450000, w759487]
    field_simp
  · rw [w628217.w148742, w492569, hiu]
    field_simp
  · have w375690 : (C • h).v201174 = C * h.v201174 := by
      unfold w628217.v201174
      rw [w628217.w366098, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [w375690]
    have w821773 : (0 : ℝ) ≤ C := C.2
    have e : -w530770 N.up y - w530770 N.w807418 y = C * ((C : ℝ)⁻¹ * -w530770 N.up y - (C : ℝ)⁻¹ * w530770 N.w807418 y) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ w821773
    rw [hiu, w759487] at w451517
    linarith

end w920300.w047857.w821227
