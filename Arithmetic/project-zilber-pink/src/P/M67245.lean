module
public import P.M54921
public import P.M40264

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086.v893965
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w043385 (w886607 : w911996 D) (hw : w356041) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : w464998 t lam e S k i₀ n om) {I₀ : Finset v642603} {w651553 w479881 : w131897 → ZMod (p ^ n)} (hU : w369767 (v908891 w651553 w479881))
    {V : Fin 2 → w131897 → ℤ} (hV : ∀ i, DependsOn (V i) (I₀ : Set v642603)) {τ₀ : ℝ} (w059889 : w098394 τ₀ ![w651553, w479881] V)
    {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J] {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ}
    {Lv : Λ → w131897 → ℤ} {η δ ζ ρ : ℝ} (hL : v113175 W n w651553 w479881 I₀ N' η ζ ρ S ν a a' sl Lv) (hcard : N'.card = k)
    (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S) (hnp : n * Real.log p ≤ S) (w601808 : w225675 (w851296 W (w886509 I₀)) + 1 ≤ S)
    (ht : 1 ≤ t) (hζ : ζ ≤ 1) (w396909 : 0 ≤ ζ) (w809222 : 3 ≤ k) (w666504 : k * t ≤ p) (hτ : τ₀ ≤ 1 / 8)
    (w604525 : 8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * τ₀) + 4 * τ₀ * (n * Real.log p)) ≤ δ ^ 2 / 4)
    (hη : 0 ≤ η) (w553653 : δ ^ 2 / 4 + 2 * η + w692662.w759922 S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1) (w522544 : 0 < δ) :
    ∀ᶠ I in atTop, ∀ [Fintype (Lift.w790105 (w886509 I₀) I)],
      Nonempty (w862803 w886607 n w651553 w479881 t lam e S k i₀ om I₀ (Lift.w790105 (w886509 I₀) I) N' ν a a' sl Lv
        (w692662.w759922 S k) (1 / k) δ S η (δ ^ 2 / 4) ζ ρ) := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have w041845 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have w639717 := w432189 w886607 hV w059889 hτ w041845
  have hHN : w355778 w886607 n I₀ ![w651553, w479881] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (w639717 a c ha hc ha' hc' v).mono w604525
  have w145430 : (w883580.Field.v690086.v893965.w553284 N').card = k := by
    classical
    unfold w883580.Field.v690086.v893965.w553284
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact hcard
  have w424746 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := w908323 (w886607 := w886607) hw h hU (N' := w883580.Field.v690086.v893965.w553284 N') (by omega) w424746 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((w883580.Field.v690086.v893965.w553284 N').card : ℝ)⁻¹ + 1 / k) = w692662.w759922 S k := by
    rw [w145430]
    simp [w692662.w759922, one_div]
  rw [eT] at T
  have w472162 : 1 / (k : ℝ) ≤ w692662.w759922 S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 w532320.le
    simp only [w692662.w759922, one_div]
    nlinarith
  have w000881 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.w123375 (Lift.w790105 (w886509 I₀) I)
        (w831599 (w886509 I₀) (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • w457746 W I₀))
        (w831599 (w886509 I₀) (w831599 (w886509 I₀) (w372404 w886607 n (w072119 t lam e om n)
          (w561584 t lam e om n) w651553 w479881 (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • w457746 W I₀)) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.w933342 (w063112.w977788 _) _ (by positivity)
  filter_upwards [w000881] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      w405995 := hU
      T := T
      w472162 := w472162
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      w343787 := w601808
      ht := ht
      hH := hHN
      lifts := hL
      hcard := hcard
      hζ := hζ
      w809222 := w809222
      w666504 := w666504
      hG := fun g hg => hg.1
      hpr := hI
      hη := hη
      w604525 := by positivity
      w553653 := w553653
      hδ1 := hδ1
      w522544 := w522544.le
      w604623 := w424746.le
      w396909 := w396909 }

end w883580.Field.v690086.v893965
