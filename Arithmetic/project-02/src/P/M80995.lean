import P.M84505
import P.M07041
import P.M67620

namespace w439130.v240138.w692647
open w563048.V IsLocalRing w749911 w192637
open scoped Classical
namespace w650357
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → v921748 K L}
  {d : Derivation K L L} {C : w385141 K L} {f η w009972 : L}
  [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w502388) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem w355744 (hd : d ≠ 0) (hC : w714403 d C) (ν : w984841 W f Q) (hν : ν.v776336) (ht : ν.w021741) :
    ∃ f' η, w037300 W f' = w037300 W f ∧ w759782 W Q d C f' η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.w961102 K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ w037300 W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.w156835 V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.w482381 K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, w846249⟩ := (h.closure K L W hW f ν.tr).2.1
  have w512593 : η ≠ 0 := fun z => by simpa [z] using (hV V₀ w846249).1
  have d0 := w823926 hd ν.tr
  refine ⟨f', η * η * d f ^ 16, e, ⟨ν', t, fun V hf => ?_⟩, by simp [w512593, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.v259673 V ≤ ν.w156835 V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (w202068 e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, w837436 (mul_ne_zero w512593 w512593) (pow_ne_zero _ d0), w837436 w512593 w512593, ← zpow_natCast, w282975]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, w020195 h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem w182442 (hd : d ≠ 0) (hC : w714403 d C) (H : w759782 W Q d C f w009972) (hη : η ∈ w169090 (16 • (C + ∑ j, v749107 (Q j))))
    (hV : ∀ V ∈ w037300 W f, ∀ t, w492574 K V.V t → η / d t ^ 16 ∈ V.V) (V : v005280 L W) (hf : f ∈ V.V) {t : L}
    (ht : w492574 K V.V t) : η / d t ^ 16 ∈ V.V := by
  by_cases c : w492574 K V.V f
  · exact hV V c t ht
  obtain ⟨ν, w050328, -⟩ := H.w050328
  have ord : ∀ P : v921748 K L, P.1 f ≤ 1 → P.v121985 w009972 = -(16 • (C + ∑ j, v749107 (Q j))) P := fun P hP => by
    have := DFunLike.congr_fun H.div P
    rw [Finsupp.add_apply, w042603, Finsupp.smul_apply 2, show (w269440 K f)⁻ P = (w269440 K f P)⁻ from rfl, w042603,
      negPart_eq_zero.2 ((P.w866371 f).2 hP), smul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨c, -, ⟨-, -, le⟩, g, u0, hu, -⟩ :=
    (h.w961102 K L W hW f m Q ν w050328 d C hd hC).2.2 16 w009972 ⟨H.unit, ord⟩ V.V V.above c hf
  obtain ⟨-, -, -, c0, c1, -⟩ := h.closure K L W hW f ν.tr
  have d0 := pow_ne_zero 16 (w823926 hd ν.tr)
  have q : η / w009972 ∈ V.V := w528226 V.above hf ((c1 _).2 ⟨(c0 _).2 fun P hP => by
    rw [map_div₀, P.w719894 H.ne, ord P hP, neg_neg, div_le_one₀ WithZero.exp_pos]
    exact hη P, fun V' hV' => by
    rw [← div_div_div_cancel_right₀ d0, ← V'.V.valuation_le_one_iff, map_div₀, H.unit V' hV', div_one,
      V'.V.valuation_le_one_iff]
    exact hV V' hV' f hV'⟩)
  have := w471595 g (h.w005433 K L m Q _ c g).2.1 (U := V.V) (fun _ a => le a) (h.derive K L W hW d hd V t ht).2.1
  have := mul_mem (mul_mem q (show _ ∈ V.V from le hu)) (pow_mem this 16)
  obtain ⟨u1, w780697⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ w780697] at this

end w650357
open w650357

theorem w335914 (h : w086028) : w692647.v783589 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht hs d C hd hC η hη hV V t hm
  have g : w502388 := h.tow502388
  obtain ⟨φ, w009972, e, H⟩ := w355744 g hW hd hC ν hs ht
  have hV' : ∀ V ∈ w037300 W φ, ∀ t, w492574 K V.V t → η / d t ^ 16 ∈ V.V := fun V a t b => by
    rw [e] at a
    have := mul_mem (hV V a) (pow_mem ((V.V.valuation_le_one_iff _).1 (w020195 g hW hd V a b).le) 16)
    rwa [div_pow, div_mul_div_cancel₀ (pow_ne_zero 16 (w823926 hd ν.tr))] at this
  rcases V.V.mem_or_inv_mem φ with c | c
  · exact w182442 g hW hd hC H hη hV' V c hm
  · obtain ⟨ν', -⟩ := H.w050328
    exact w182442 g hW hd hC (H.v308409 g hW hd hC) hη ((g.closure K L W hW φ ν'.tr).2.2.1 ▸ hV') V c hm

end w439130.v240138.w692647
