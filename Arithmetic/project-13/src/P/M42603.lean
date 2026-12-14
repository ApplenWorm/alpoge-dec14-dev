import P.M26685
import P.M98521
import P.M74499
import P.M67426
import P.M41443

namespace w439130.w906888
open w357961 w439130.E

theorem w835421 (w355375 : w829849) :
    w124767 := by
  intro A d n J t 𝔖 hn hT hK w463900 h𝔖 w196254
  have hc := w439130.E.w785088.w196616 d
  have hB := w873140.w479996 hT hK (w873140.w859533 hn hT hK w463900)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.w115822.2.1, Nat.cast_nonneg (α := ℝ) n]
  have w462571 : ∀ k ≤ w969710.v533259 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := w969710.w969671 @w969710.w128317 d hc n J t
      (Q := fun p _ _ _ 𝒥 => w588280 (p := p) 𝒥)
    (fun p η Λ => w355375 p (A.res p) n η Λ hn) hn hT hK w463900
  have hη : 3 * w790156.v066965 t < 1 - 1 / 2 := by
    have : w790156.v066965 t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, w647818, hζ⟩ := w120661 (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.w233750; omega) (by linarith) hη (w462571 _ (by unfold w969710.v533259; omega))
    (by linarith [hB.w144903]) hlifts
  let W : w790156.w178017 d n :=
    ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', w647818, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, w455764, hc₀, -, hζ', -, hκ', w605702⟩ :=
    w584533 (w439130.E.w178017.w727035.w631276 w439130.E.w178017.w727035.w180942)
      (w790156.w178017.w511461 w790156.w178017.w997364)
      (w790156.w178017.w810696 w439130.E.w178017.w734501)
      w790156.w178017.w619912 w790156.w178017.w533961.w093682 W 𝔖 h𝔖 w196254
  refine ⟨S, hnum, by rw [hc₀]; exact hB, w455764, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.w247121 P hP
  rw [hζ', hκ', w605702]
  exact (hζ P hlo hhi).2

theorem w832248 : w561306 := w835421

end w439130.w906888
