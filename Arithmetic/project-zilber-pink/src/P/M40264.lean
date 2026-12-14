module
public import P.M92251
public import P.M14601
public import P.M77118
public import P.M54326
public import P.M96857

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w524552 (Y N' : ℕ) (i : Fin 2) : w704569 (w545922 Y N' i) (w886509 (w000129 Y N')) := by
  intro a b hab
  have h0 : a (v558972 Y 0) = b (v558972 Y 0) := congrFun hab ⟨v558972 Y 0, by simp [w000129]⟩
  have h1 : a (v558972 N' 1) = b (v558972 N' 1) := congrFun hab ⟨v558972 N' 1, by simp [w000129]⟩
  have h2 : a (v558972 N' 2) = b (v558972 N' 2) := congrFun hab ⟨v558972 N' 2, by simp [w000129]⟩
  fin_cases i <;> simp [w545922, w258373, w752671, w136914, w080701.v724479, h0, h1, h2]

theorem w270177 (w886607 : w911996 D) (hw : w356041) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : w464998 t lam e S k i₀ n om) {Y N' : ℕ} {δ ζ : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (w439650 : Y ≤ p)
    (hQ : p ^ (n + 1) ≤ Y * N') (w237598 : p ^ n ≤ N') (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S)
    (hnp : n * Real.log p ≤ S) (w463900 : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) (ht : 1 ≤ t) (w231329 : 0 < w692662.v259673 Y S) (w980483 : w692662.v259673 Y S ≤ Y)
    (w395747 : (p : ℝ) - Y ≤ ζ * w692662.v259673 Y S) (hζ : ζ ≤ 1) (w396909 : 0 ≤ ζ)
    (w331660 : 4 * w692662.v259673 Y S + k ≤ p) (w809222 : 3 ≤ k) (w666504 : k * t ≤ p)
    (hτ : w692662.w099884 p n N' ≤ 1 / 8) (w355395 : w692662.w752167 S p n Y N' ≤ 1) (w604525 : w692662.w593362 S p n N' ≤ δ ^ 2 / 4)
    (w553653 : δ ^ 2 / 4 + 2 * w692662.w187482 S p n Y N' + w692662.w759922 S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1)
    (w522544 : 0 < δ) :
    ∃ w651553 w479881 : w131897 → ZMod (p ^ n), w098394 (w692662.w099884 p n N') ![w651553, w479881] (w545922 Y N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.w790105 (w886509 (w000129 Y N')) I)],
        Nonempty (w914889 w886607 n w651553 w479881 t lam e S k i₀ om (w000129 Y N') (Lift.w790105 (w886509 (w000129 Y N')) I)
          Y N' (w692662.v259673 Y S) (w692662.w759922 S k) (1 / k) δ S (w692662.w187482 S p n Y N') (δ ^ 2 / 4) ζ) := by
  have hp : p.Prime := Fact.out
  have hm : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  obtain ⟨E₁, E₂, hU, hi, h₁, h₂⟩ := w345683 (m := p ^ n) hY hN hm w237598
  have e₀ : 2 * ((p ^ n : ℕ) : ℝ) / N' = w692662.w099884 p n N' := by simp [w692662.w099884]
  rw [e₀] at h₁ h₂
  have w532320 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have w745519 : 0 ≤ w692662.w759922 S k := by unfold w692662.w759922; positivity
  have w059889 : w098394 (w692662.w099884 p n N') ![E₁, E₂] (w545922 Y N') := by
    refine ⟨?_, ?_⟩
    · have e : (fun o (α : Fin 2) => (![E₁, E₂] : Fin 2 → w131897 → ZMod (p ^ n)) α o) = fun o => ![E₁ o, E₂ o] := by
        funext o α
        fin_cases α <;> rfl
      rw [e]
      exact w158941.w739008 hU
    · intro α
      fin_cases α
      · exact h₁
      · exact h₂
  refine ⟨E₁, E₂, w059889, ?_⟩
  have w578199 : ∀ i, DependsOn (w545922 Y N' i) ((w000129 Y N' : Finset v642603) : Set v642603) := fun i =>
    w063112.w366782 (w063112.w866709 _) (w524552 Y N' i)
  have w041845 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have w639717 := w432189 w886607 w578199 w059889 hτ w041845
  have hHN : w355778 w886607 n (w000129 Y N') ![E₁, E₂] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (w639717 a c ha hc ha' hc' v).mono w604525
  obtain ⟨w517172, w607361, -⟩ := w339918 W hY hN
  have w601808 : w225675 (w851296 W (w886509 (w000129 Y N'))) + 1 ≤ S := by linarith
  have w204204 : ∀ v : ℤ, w225675 (w851296 W (w932078 Y N' v)) ≤ S := fun v => by
    have := w607361 v
    linarith
  have w800265 : 0 ≤ w692662.w752167 S p n Y N' := by unfold w692662.w752167 w692662.w099884; positivity
  have edges : ∀ v : ℤ, |v| ≤ w692662.v259673 Y S → |v + p - Y| ≤ 2 * w692662.v259673 Y S →
      Nonempty (w739071 W n v E₁ E₂ (w000129 Y N') (w932078 Y N' v) (w932078 Y N' (v + p))
        (w692662.w187482 S p n Y N')) := by
    intro v w573381 hv'
    obtain ⟨L⟩ := w677625 (H' := w692662.v259673 Y S) hY hN w439650 w573381 hv' hQ hU hi h₁ h₂
    exact w775264.w832019 hY hN w439650 w573381 hv' w980483 hQ hU w800265 w355395 L W
  have w145430 : (w553284 p (w692662.v259673 Y S) k).card = k := by
    classical
    unfold w553284
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact w739280.w063187 (by omega)
  have w424746 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := w908323 w886607 hw h hU (N' := w553284 p (w692662.v259673 Y S) k) (by omega) w424746 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((w553284 p (w692662.v259673 Y S) k).card : ℝ)⁻¹ + 1 / k) = w692662.w759922 S k := by
    rw [w145430]
    simp [w692662.w759922, one_div]
  rw [eT] at T
  have w472162 : 1 / (k : ℝ) ≤ w692662.w759922 S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 w532320.le
    simp only [w692662.w759922, one_div]
    nlinarith
  have w000881 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.w123375 (Lift.w790105 (w886509 (w000129 Y N')) I)
        (w831599 (w886509 (w000129 Y N')) (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) E₁ E₂
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • w457746 W (w000129 Y N')))
        (w831599 (w886509 (w000129 Y N')) (w831599 (w886509 (w000129 Y N')) (w372404 w886607 n (w072119 t lam e om n)
          (w561584 t lam e om n) E₁ E₂ (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • w457746 W (w000129 Y N'))) ≤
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
      w204204 := w204204
      ht := ht
      hH := hHN
      edges := edges
      w439650 := w439650
      w395747 := w395747
      hζ := hζ
      w331660 := w331660
      w809222 := w809222
      w666504 := w666504
      hG := fun g hg => hg.1
      hpr := hI
      hη := by unfold w692662.w187482; positivity
      w604525 := by positivity
      w553653 := w553653
      hδ1 := hδ1
      w522544 := w522544.le
      w604623 := w424746.le
      w396909 := w396909
      w231329 := w231329 }

end w883580
