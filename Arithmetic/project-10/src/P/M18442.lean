module

public import P.M69405
import P.M69934

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w711531
open w903466 w904492 v747052 w322504
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem w268072 (a : ZMod p) : v343061 (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem w291200 : v343061 (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by rw [w268072, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem w723175 : v343061 (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by rw [w268072, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem w221422 : v343061 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev v259673 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem w990577 : v259673 K = (v259673 (ZMod p)).map (v343061 p) := by
  classical
  rw [v259673, v259673, Finset.map_insert, Finset.map_insert, Finset.map_singleton, w291200, w723175, w221422]

theorem w612760 (K : Type) [Field K] : (v259673 K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem w049108 {L : OnePoint K → w559729 M} (hL : w182691 p L) (i : ℕ) :
    w182691 p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s where
  w224517 s s' h := w586972 (hL.w224517 s s' h) _
  w368210 s := by
    have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have h := w878228 p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (v343061 p s) (v259673 (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (w314239 p i s).1, ← w990577] at h
    rw [← hL.w368210 s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

omit [Algebra (ZMod p) K] in
theorem w413761 {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (w926984 p (v259673 K) (fun v => w560912.v777704 (Λ v)) s).step 1 = ⊤ := by
  classical
  let z : OnePoint K → w559729 M := fun v => if v = (1 : K) then 0 else w560912.v777704 (Λ v)
  have drop : w926984 p (v259673 K) z s = z (0 : K) ⊞₂ z .infty := by
    rw [← w357515 p z s (by simp)]
    exact w144377 p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (w246262 p (v259673 K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, w560912.w470132, w560912.w810909] using w560912.w570824 (z (0 : K)) (z .infty) 1 0
    · simpa [z, w560912.w470132, w560912.w810909] using w560912.w570824 (z (0 : K)) (z .infty) 0 1
  · by_cases w573381 : v = (1 : K)
    · simp only [z, w573381, ite_true, w560912.w767154, w560912.w340612]
      split_ifs <;> simp
    · simp [z, w573381]

variable (hM : M.v296260 = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem w525941 (s : OnePoint K) :
    w926984 p (v259673 K) (fun v => w560912.v777704 (v532100 M v)) s = (w560912.v777704 (v532100 M s)).v933416 1 := by
  have sup : v532100 M (0 : K) ⊔ v532100 M .infty = ⊤ := w694147.w614521 <| by
    have := w863387 (v532100 M (0 : K)) (v532100 M .infty)
    rw [w097359 (by simp), w629957, w289895 hM, w289895 hM] at this
    change (w284285 M).v296260 ≤ w553964 _
    rw [w624788 hM]
    linarith
  refine (w560912.w112386 (fun a => ?_) ?_).symm
  · rw [w560912.w328518, w560912.w340612]
    split_ifs with h₁ h₂
    · exact (w413761 p sup s).ge.trans (w560912.anti _ (by linarith))
    · refine (w503504 p (v259673 K) (v532100 M) (fun _ _ => le_rfl) s).trans (w560912.anti _ ?_)
      rw [w612760]
      push_cast
      linarith
    · exact bot_le
  · have : w357961.v296260 ((w284285 M).Sub Unit) = 1 := w624788 hM
    simp only [w931324, w560912.w669734, w560912.w489059, w230914, w289895 hM, this, Finset.sum_const, w612760]
    norm_num

omit hM in
def w282760 (M : w322504.{0} K) (s : OnePoint K) : w559729 (w284285 M) := w755921 (v532100 M s)

omit [IsAlgClosed K] in
theorem w194319 {s s' : OnePoint K} (h : s ≠ s') : w560912.w880964 (w282760 M s) (w282760 M s') :=
  w724036 (L := v885827 (w284285 M)) (w624788 hM) (w289895 hM s) (w289895 hM s') (w097359 h)

theorem w736010 : w182691 p (w282760 M) where
  w224517 s s' h := w194319 hM ((v343061 p).injective.ne h)
  w368210 s := by
    refine (w318305 p (v259673 K) (fun v => w560912.v777704 (v532100 M v)) (v343061 p s) fun _ => -(1 / 2)).trans ?_
    rw [w525941 p hM, w560912.w028171, Finset.sum_const, w612760, w282760, w755921]
    norm_num

omit [IsAlgClosed K] in
theorem w145047 : Indep (Set.range ((w987627 M).app Unit)) {U | ∃ s a, U = (w282760 M s).step a} := by
  refine w584002 hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [w282760, w699432]
  split_ifs
  · exact fun _ _ => trivial
  · exact w179887 f s
  · exact (v968609.bot (𝒰 := ∅) Unit).w050415 (by simp)

omit [IsAlgClosed K] in
theorem w375669 (s s' : OnePoint K) (x : w559729 M) :
    w560912.w746031 (w282760 M s) (w282760 M s') (w842033 (w987627 M) w056045 x) := fun a => by
  have meet : ∀ s, val (L := (w284285 M).Sub Unit) ((w987627 M).app Unit (x.step a) ⊓ v532100 M s) =
      val (L := (w284285 M).Sub Unit) ((w987627 M).app Unit (x.step a)) / 2 := fun s => by
    have := w583466 (w145047 hM) ⟨x.step a, rfl⟩ (T := v532100 M s) ⟨s, 0, by simp [w282760, w699432]⟩
    rw [w230914, w230914, this, w289895 hM]
    ring
  exact w170992 (meet s) (meet s')
end w357961.w080701.w711531
