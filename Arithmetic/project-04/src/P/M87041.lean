module
public import P.M05115
public import P.M35996
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w192557
open w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open Fintype (card)

namespace w547845

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w450958.w586498 h hb, he⟩

theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  simp only [v294081.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem v511997 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  simp only [v294081.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [v294081.val, ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem v122144 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a : K} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, v767216])
  have h1 : z.val a * z.val a⁻¹ = 1 := by rw [← v939105 z ha hi, mul_inv_cancel₀ ha0, v511997]
  exact eq_inv_of_mul_eq_one_right h1

end w547845

open w547845 in
theorem w263221 : w413437 := by
  intro w381350 G hG _ w352265 w758730 E g s γ _ c D τ₀ hc hs hD w242663 F _ z w hz hz₀
  have w839725 : g ≤ G g := (hG.v269580 g).le
  have hτ : card E.τ ≤ G g := hc.1.trans w839725
  let S : Set E.K := {f | f ∈ gen c ∧ w854558 (G g) E.y f}
  have hfin : S.Finite := (w352265 E (G g) hτ).1.subset fun f hf => hf.2
  have : Fintype S := hfin.fintype
  have hle : G^[4] (G g) ≤ G^[12] g := by
    rw [← Function.iterate_succ_apply]
    exact hG.w324033 (by norm_num) le_rfl
  have hmem : ∀ σ : Fin s → E.K, (∀ a, w854558 (G g) E.y (σ a)) →
      w693344 D σ ∈ z.A ∧ (w693344 D σ)⁻¹ ∈ z.A := by
    intro σ hσ
    have h := w758730 E (G g) s D σ hτ (hs.trans w839725) (fun a i => w968506 w839725 (hD a i)) hσ
    exact ⟨hz _ (w968506 hle h.1), hz _ (w968506 hle h.2)⟩
  let j : (Fin s → S) → F := fun σ => z.val (w693344 D (Subtype.val ∘ σ))
  let τ₁ : Fin s → S := fun a => ⟨τ₀ a, w242663 a⟩
  have hj : j ≠ 0 := fun h => hz₀ (congrFun h τ₁)
  obtain ⟨σ, w732630, hσ⟩ := w381350 F S w s (fun f => z.val f.1) j hj
  refine ⟨Subtype.val ∘ σ, fun a => (σ a).2, fun h => w732630 ?_, w732630, ?_⟩
  · change z.val (w693344 D (Subtype.val ∘ σ)) = 0
    rw [h, v767216]
  intro b f hf w596599
  let f₁ : S := ⟨f, hf, w596599⟩
  have w500772 : Function.update (Subtype.val ∘ σ) b f = Subtype.val ∘ Function.update σ b f₁ :=
    (Function.comp_update Subtype.val σ b f₁).symm
  have hm₁ := hmem (Subtype.val ∘ Function.update σ b f₁) fun a => (Function.update σ b f₁ a).2.2
  have hm₀ := hmem (Subtype.val ∘ σ) fun a => (σ a).2.2
  have w107972 : z.val (w025731 D (Subtype.val ∘ σ) b f) = j (Function.update σ b f₁) * (j σ)⁻¹ := by
    rw [w025731, w500772, div_eq_mul_inv, v939105 z hm₁.1 hm₀.2, v122144 z hm₀.1 hm₀.2 w732630]
  have hpos : 0 < w (j σ) := w.pos w732630
  rw [w107972, map_mul, map_inv₀, ← div_eq_mul_inv]
  exact ⟨(div_le_one hpos).2 (hσ b f₁).1, fun h1 h2 => (div_lt_one hpos).2 ((hσ b f₁).2 h1 h2)⟩

end w439130.v262029.w374723.w192557
