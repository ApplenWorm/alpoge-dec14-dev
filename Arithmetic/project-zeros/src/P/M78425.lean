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

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
  (hM : M.v296260 = 1)
include hM
theorem w802928 {P R R' V V' : v287062 a} (hP : P.w775541) (hR : R.w775541) (hV : w499469 P V R)
    (hV' : w499469 P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : w087324 V V' = w087324 V V := by
  obtain ⟨⟨W, hW⟩, ⟨U, hU⟩⟩ := And.intro h h'
  have hVW := w133231 hV hV' hW
  have w562945 := (w302011 hV).symm
  have w429507 := hVW.1.symm
  have w830718 := hW.v670676 (w692222 hV) w429507
  have w713237 := hU.w748853 w830718 (w915175 hV.1 _)
  have e := w286814 (p : ℝ≥0) P V
  have r := w571134 hM hP hR w562945
  rw [w902473 P R, hV.w087324 (w863753 P) hV.1.symm, w902473 V P] at r
  push_cast at e
  linarith [hW.w087324 (w692222 hV) w429507, hU.w087324 w830718 w713237, hV.w087324 hV.1 (w863753 V),
    hV.w087324 w562945 (w692222 hV).symm, hV.w087324 (w863753 P) hV.1.symm,
    hVW.w087324 (w863753 V) w429507, w429507.w190131, w713237.w190131,
    w902473 P R, w902473 V P, w902473 V R, w902473 V V']

theorem w242266 {X P₀ : v287062 a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → v287062 a) (hP : P₀.w775541)
    (w402789 : v874542 P₀ X) (base : ∀ t ∈ D, v874542 (Q t) X)
    (compat : ∀ s ∈ D, ∀ t ∈ D, v874542 (Q s) (Q t)) (w368210 : ∀ t ∈ D, (Q t).w775541)
    (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (v949032 X P₀ lo D) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set c : ℝ≥0 := (p : ℝ≥0) - 1 with hc
  have hc₀ : c ≠ 0 := (tsub_pos_of_lt hp).ne'
  have cc : ∀ Y : v287062 a, c • c⁻¹ • Y = Y := fun Y => by
    rw [v287062.v464683, mul_inv_cancel₀ hc₀, v287062.v660773]
  have hex : ∀ t, ∃ Y, t ∈ D → w499469 P₀ Y (Q t) := fun t => by
    by_cases ht : t ∈ D
    · exact (ge t ht).imp fun _ h _ => h
    · exact ⟨P₀, fun h => (ht h).elim⟩
  choose Y hY using hex
  have w234395 : ∀ t ∈ D, ∀ W, v874542 P₀ W → v874542 (Q t) W → v874542 (Y t) W :=
    fun t ht _ h₀ h => (hY t ht).w748853 h₀ h
  refine ⟨⟨fun t => c⁻¹ • Y t, Q, w402789,
    fun t ht => w915175 (w234395 t ht X w402789 (base t ht)) _,
    fun t ht => w915175 (w234395 t ht P₀ (w863753 P₀) (ge t ht).v670676.symm) _,
    fun s hs t ht =>
      (w234395 s hs _ (hY t ht).1 (w234395 t ht _ (ge s hs).v670676 (compat t ht s hs)).symm).smul _ _,
    fun s hs t ht hst => ?_, fun s hs t ht hst => ?_, fun t ht hlt => ?_, fun t ht hle => ?_,
    fun t ht => (cc (Y t)).symm ▸ hY t ht, lower, upper⟩⟩
  · obtain ⟨W, hW⟩ := mono s hs t ht hst
    exact Le.smul ⟨W, w133231 (hY s hs) (hY t ht) hW⟩ _
  · simp only [w286814, w659325,
      w802928 hM hP (w368210 s hs) (hY s hs) (hY t ht) (mono s hs t ht hst) (le t ht)]
  · have e := w410306 (bot t ht hlt ▸ hY t ht) (w626175 (w863753 P₀))
    simp [w286814, w659325, w885603 e e]
  · have h₂ : w499469 P₀ (c • P₀) ((p : ℝ≥0) • P₀) := by
      simpa only [v287062.v660773, hc, add_tsub_cancel_of_le hp.le] using w066093 P₀ 1 c
    have e := w315389 (w410306 (top t ht hle ▸ hY t ht) h₂) c⁻¹
    rwa [v287062.v464683, inv_mul_cancel₀ hc₀, v287062.v660773] at e

end w357961.w080701.w631581
