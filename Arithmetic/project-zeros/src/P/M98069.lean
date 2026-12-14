module

public import P.M51426
public import P.M23372
public import P.M51154

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w945056 (h : Ext L) {A B : Set h.W.M.F} (hAB : w355524 h A B) (g : w354531 v642603)
    (J₀ : Finset v642603) :
    ∃ (k : w354531 v642603) (I J : Finset v642603), Disjoint J J₀ ∧ Disjoint I J ∧
      (∀ y ∈ A, k • y = g • y ∧ w964890 I (k • y)) ∧ ∀ z ∈ B, w964890 J (k • z) := by
  obtain ⟨g₀, I, I', w005810, hA, hB⟩ := hAB
  obtain ⟨S, hS⟩ := (g * g₀⁻¹).2
  obtain ⟨e, I'', w948653, he⟩ := w070184 I' (I ∪ S ∪ J₀)
  have heR := (w617952.renaming he).1
  simp only [Finset.disjoint_union_right] at w948653
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := w948653
  refine ⟨g * g₀⁻¹ * e * g₀, I ∪ S, I'', h4, Finset.disjoint_union_left.2 ⟨h2.symm, h3.symm⟩, ?_, ?_⟩
  · intro y hy
    have hfix : e • g₀ • y = g₀ • y :=
      hA y hy e (I' ∪ I'') heR (Finset.disjoint_union_right.2 ⟨w005810, h2.symm⟩)
    have hk : (g * g₀⁻¹ * e * g₀) • y = (g * g₀⁻¹) • g₀ • y := by
      simp only [mul_smul, hfix]
    refine ⟨by rw [hk, mul_smul, inv_smul_smul], ?_⟩
    rw [hk]
    exact ((hA y hy).mono Finset.subset_union_left).renaming (hS.mono Finset.subset_union_right)
  · intro z hz
    have hz' : w964890 I'' (e • g₀ • z) := by
      have := w964890.w800454 (I := ∅) (by simpa using hB z hz) he (Finset.disjoint_empty_left _)
      simpa using this
    have hk : (g * g₀⁻¹ * e * g₀) • z = e • g₀ • z := by
      have hfix : (g * g₀⁻¹) • e • g₀ • z = e • g₀ • z := hz' (g * g₀⁻¹) S hS h3
      rw [← hfix]
      simp only [mul_smul]
    rw [hk]
    exact hz'

theorem w469682 {h : v166225 L} {p : v921748 L} (s : v750023 h p) (J₀ : Finset v642603)
    (hs : ∀ z ∈ s.w846178, w964890 J₀ z) {I₀ J : Finset v642603} (hIJ : Disjoint I₀ J) :
    ∃ σ : w354531 v642603, (h.w167406 p).w640331 σ s.v749107 = s.v749107 ∧
      (∀ x : h.W.M.F, w964890 I₀ x → σ • (w590413 h.toExt).φ x = (w590413 h.toExt).φ x) ∧
      ∃ w196975 : Finset v642603, w518530 w196975 ∧ Disjoint w196975 J₀ ∧
        ∀ x : h.W.M.F, w964890 J x → w964890 w196975 (σ • (w590413 h.toExt).φ x) := by
  exact w512590.w469682 s J₀ hs hIJ

theorem w866923 (h : Ext L) {z : h.W.M.F} (hz : z.v463997 = 0) {J : Finset v642603} (w513829 : w964890 J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, w106374 z' ∧ w636320 z' ∧ w964890 J z' ∧ dist z z' ≤ ε := by
  exact w781907.w866923 h hz w513829 hε

end w920300.w196431
