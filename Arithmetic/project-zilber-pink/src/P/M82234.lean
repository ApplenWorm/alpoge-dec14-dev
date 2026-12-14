module
public import P.M03426

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.Order
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w136054 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : w727035 p (w883580.v036057 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨w873038 hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [w890355, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (w924496 f μ).trans (hB μ)

theorem w447364 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) : w849085 n (w398937 n (a 0)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold w398937; split_ifs
    · exact ha.1 0
    · exact measurable_const
  · unfold w398937; split_ifs
    · exact hB 0 μ
    · exact zero_le
  · unfold w398937; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · unfold w398937; simp [show ¬ m < n by omega]

theorem w360345 {v w : ZMod p} (h : v ≠ w) : IsUnit ((w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))) := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · set x : ZMod (p ^ n) := (w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n)) with hx
    have w102701 : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) x = w - v := by
      rw [hx, map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have w107972 : ((x.val : ℕ) : ZMod p) = w - v := by
      rw [← w102701, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hnd : ¬ p ∣ x.val := fun hd =>
      (sub_ne_zero.2 h.symm) (by rw [← w107972]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm

theorem w346842 {E₁ E₂ : w131897 → ZMod (p ^ n)} {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    ∃ (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)),
      w339665 E₁ E₂ w = fun ω => β * w734374 E₁ E₂ v ω + χ * w339665 E₁ E₂ v ω := by
  rcases v with _ | v <;> rcases w with _ | w
  · exact absurd rfl hvw
  · exact ⟨1, (w.val : ZMod (p ^ n)), by funext ω; simp [w339665, w734374]⟩
  · exact ⟨1, 0, by funext ω; simp [w339665, w734374]⟩
  · have w713276 : v ≠ w := fun h => hvw (h ▸ rfl)
    refine ⟨(w360345 (n := n) w713276).unit, 1, ?_⟩
    funext ω
    simp only [w339665, w734374, IsUnit.unit_spec]
    ring

end w883580.Cone.Order
