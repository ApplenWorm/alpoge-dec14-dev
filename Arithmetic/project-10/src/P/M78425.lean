module

public import P.M86498

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w631581
open w903466 v767560 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}

theorem w410306 {X Y Y' Z : v287062 a} (h : w499469 X Y Z) (h' : w499469 X Y' Z) : Eqv Y Y' :=
  ⟨h.v029875.1.trans h'.v029875.1.symm, h.v029875.2.trans h'.v029875.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM : M.v296260 = 1)
include hM
theorem w802928 {P R R' V V' : v287062 a} (hP : P.w775541) (hR : R.w775541) (hV : w499469 P V R)
    (hV' : w499469 P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : w087324 V V' = w087324 V V := by
  have w562945 := (w302011 hV).symm
  have w507934 := w692222 hV
  have w830718 : v874542 R' V := (hV.w748853 (w302011 hV').symm h.v670676).symm
  have h₁ := h.w064953 w507934 w830718
  have h₂ := h'.w064953 w830718 (w915175 hV.1 _)
  have h₃ := w571134 hM hP hR w562945
  have h₄ := w225392 hV (w863753 P) hV.1.symm
  have h₅ := hV.w087324 w562945 w507934.symm
  have h₆ := hV.w087324 hV.1 (w863753 V)
  have h₇ := hV'.w087324 hV.1 (hV'.w748853 hV.1 w830718)
  rw [w286814, NNReal.coe_natCast] at h₂
  rw [w902473 V R] at h₅
  rw [w902473 V V']
  rw [h₅, h₄] at h₃
  linarith

theorem w242266 {X P₀ : v287062 a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → v287062 a) (hP : P₀.w775541)
    (w402789 : v874542 P₀ X) (base : ∀ t ∈ D, v874542 (Q t) X) (compat : ∀ s ∈ D, ∀ t ∈ D, v874542 (Q s) (Q t))
    (w368210 : ∀ t ∈ D, (Q t).w775541) (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (v949032 X P₀ lo D) := by
  have hex : ∀ t, ∃ V, t ∈ D → w499469 P₀ V (Q t) := fun t => by
    by_cases h : t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (p : ℝ≥0) - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have w809995 : ∀ s ∈ D, ∀ t ∈ D, v874542 (V s) (Q t) := fun s hs t ht =>
    (hV s hs).w748853 (ge t ht).v670676 (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p : ℝ≥0) - 1)⁻¹ • V t
    Q := Q
    w402789 := w402789
    base := fun t ht => w915175 ((hV t ht).w748853 w402789 (base t ht)) _
    w659434 := fun t ht => w915175 (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).w748853 (hV s hs).1 (w809995 s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact Le.smul ⟨W, w133231 (hV s hs) (hV t ht) hW⟩ _
    w775305 := fun s hs t ht h => by
      simp only [w286814, w659325]
      rw [w802928 hM hP (w368210 s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := w410306 (bot t ht h ▸ hV t ht) (w626175 (w863753 P₀))
      simp [w286814, w659325, w885603 h₁ h₁]
    top := fun t ht h => by
      have h₀ := w066093 P₀ 1 ((p : ℝ≥0) - 1)
      rw [v287062.v660773, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := w315389 (w410306 (top t ht h ▸ hV t ht) h₀) ((p : ℝ≥0) - 1)⁻¹
      rwa [v287062.v464683, inv_mul_cancel₀ hc, v287062.v660773] at h₁
    sum := fun t ht => by
      rw [v287062.v464683, mul_inv_cancel₀ hc, v287062.v660773]
      exact hV t ht
    lower := lower
    upper := upper }⟩

end w357961.w080701.w631581
