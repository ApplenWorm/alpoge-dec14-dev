module
public import P.M11466
import P.M91936

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017)

theorem w878233 {w989778 w201393 w191004 pB Φ yh : w.A.M.F} {R₁ w418024 w469781 B₁ δ E E' w294459 w803620 : ℝ}
    (ν : v746865.v001272 w.A) (hA : IsRat w.d w989778 R₁ w418024) (hB : IsRat w.d w201393 R₁ w469781) (hR : 1 ≤ R₁)
    (w767853 : w.d.w664959 ν w989778 ≤ w294459) (w109544 : w.d.w664959 ν w201393 ≤ w803620) (w143579 : dist w989778 w191004 ≤ E) (w600512 : dist w201393 pB ≤ E)
    (w120671 : Φ.v463997 = 0) (hΦ : w.v090508 Φ R₁ B₁ δ) (hd : dist ((w191004 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh ≤ E')
    (hy0 : yh.v463997 = 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ w294459 + w803620 + 2 * B₁ - 2 * w228578 ν Φ + w228578 ν yh + 10 ^ 6 * R₁ * Real.log (100 * R₁ / δ) +
      (2 * E + E' + 60 * δ) * w606687 ν := by
  have ht := w874321 ν
  obtain ⟨v₁, hv₁, w472085, w697951⟩ := w848870 w hA w120671 hΦ hδ hδ1 hR hR rfl rfl
  obtain ⟨v₂, hv₂, w351747, w012498⟩ := w848870 w hB w120671 hΦ hδ hδ1 hR hR rfl rfl
  have w687976 : w.v090508 v₂ (2 * (R₁ + R₁ + 4)) (w.d.D v₂) 0 :=
    ⟨v₂, ⟨hv₂.fin, hv₂.mean, hv₂.range, le_rfl⟩, (dist_self v₂).le⟩
  have hS₁ : (1 : ℝ) ≤ 2 * (R₁ + R₁ + 4) := by linarith
  obtain ⟨v₃, w738076, w185514, w633497⟩ := w848870 w hv₁ hv₂.mean w687976 hδ hδ1 hS₁ hS₁ rfl rfl
  have h₁ := w697951 ν
  have h₂ := w012498 ν
  have h₃ := w633497 ν
  rw [w662189 w.d ν v₃] at h₃
  rw [w662189 w.d ν v₂] at h₂
  have w049386 : 0 ≤ w.d.D v₃ := w.d.w285291 w738076.fin
  have hd₁ : dist v₁ (w191004 ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := w903466.w933315 w989778 Φ w191004 Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₁ (w989778 ⊞₂ Φ) (w191004 ⊞₂ Φ)]
  have hd₂ : dist v₂ (pB ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := w903466.w933315 w201393 Φ pB Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₂ (w201393 ⊞₂ Φ) (pB ⊞₂ Φ)]
  have hd₃ : dist v₃ yh ≤ 2 * E + E' + 26 * δ := by
    have h12 := w903466.w933315 v₁ v₂ (w191004 ⊞₂ Φ) (pB ⊞₂ Φ)
    linarith [dist_triangle v₃ (v₁ ⊞₂ v₂) ((w191004 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)),
      dist_triangle v₃ ((w191004 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh]
  have hb : w228578 ν v₃ ≤ w228578 ν yh + dist v₃ yh * w606687 ν := by
    have := w799140 ν v₃ yh
    linarith [le_abs_self (w228578 ν v₃ - w228578 ν yh)]
  have hb' : dist v₃ yh * w606687 ν ≤ (2 * E + E' + 26 * δ) * w606687 ν :=
    mul_le_mul_of_nonneg_right hd₃ ht
  set w435135 := Real.log (100 * R₁ / δ) with w859586
  have hR₀ : 0 ≤ R₁ := by linarith
  have w128125 : ∀ S : ℝ, 1 ≤ S → S ≤ 28 * R₁ → 2 * S / δ ≤ 100 * R₁ / δ →
      2000 * S * Real.log (2 * S / δ) ≤ 2000 * (28 * R₁) * w435135 := by
    intro S hS1 hS w749463
    have hpos : 0 < 2 * S / δ := by positivity
    have w823810 : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ]; linarith)
    have w463900 : Real.log (2 * S / δ) ≤ w435135 := Real.log_le_log hpos w749463
    have := mul_le_mul hS w463900 w823810 (by linarith)
    nlinarith
  have hK₁ := w128125 (R₁ + R₁ + 4) (by linarith) (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have w590456 : (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4 : ℝ) ≤ 28 * R₁ := by linarith
  have hK₃ := w128125 (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4) (by linarith) w590456
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have w007632 : 0 ≤ w435135 := Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have w333706 : 0 ≤ R₁ * w435135 := mul_nonneg hR₀ w007632
  have w523957 : 0 ≤ δ * w606687 ν := mul_nonneg hδ.le ht
  nlinarith [h₁, h₂, h₃, w049386, hb, hb', hK₁, hK₃, w333706, w523957]

end w883580
