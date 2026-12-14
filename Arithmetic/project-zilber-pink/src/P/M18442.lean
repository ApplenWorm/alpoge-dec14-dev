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
theorem w291200 : v343061 (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by
  rw [w268072, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem w723175 : v343061 (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by
  rw [w268072, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem w221422 : v343061 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev v259673 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem w990577 : v259673 K = (v259673 (ZMod p)).map (v343061 p) := by
  classical
  ext v
  simp [v259673, w291200, w723175, w221422]

theorem w612760 (K : Type) [Field K] : (v259673 K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem w049108 {L : OnePoint K → w559729 M} (hL : w182691 p L) (i : ℕ) :
    w182691 p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s := by
  have hp : ((p : ℝ≥0) ^ i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨fun s s' h => (hL.w224517 s s' h).smul _, fun s => ?_⟩
  have h := w878228 p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (v343061 p s) (v259673 (ZMod p)) i
  simp only [smul_smul, mul_inv_cancel₀ hp, one_smul, (w314239 p i s).1, ← w990577] at h
  rw [← hL.w368210 s, h, smul_smul, inv_mul_cancel₀ hp, one_smul]

omit [Algebra (ZMod p) K] in
theorem w413761 {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (w926984 p (v259673 K) (fun v => w560912.v777704 (Λ v)) s).step 1 = ⊤ := by
  classical
  let Λ' v := if v = ((1 : K) : OnePoint K) then ⊥ else Λ v
  have h0 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  have h1 : ((1 : K) : OnePoint K) ≠ .infty := by simp
  have w827815 : Λ' (0 : K) = Λ (0 : K) ∧ Λ' .infty = Λ .infty :=
      ⟨by simp [Λ', h0], by simp [Λ', h1.symm]⟩
  have hle := w246262 p (v259673 K) (fun v => w560912.v777704 (Λ' v)) (fun v => w560912.v777704 (Λ v)) s
      (fun v _ a => by
    by_cases w573381 : v = ((1 : K) : OnePoint K) <;> simp only [Λ', w573381, ↓reduceIte, w560912.w340612] <;>
      split_ifs <;> simp) 1
  rw [w144377 p _ s (N := {((0 : K) : OnePoint K), .infty})
      (by simp [v259673, Finset.insert_subset_iff])
    (fun v w573381 hv' =>
        by simp_all [v259673, Λ', w560912.w390320]), w357515 p _ s (by simp), w560912.w823686] at hle
  refine eq_top_iff.2 (le_trans (le_iInf₂ fun c hc => ?_) hle)
  rw [← h, ← w827815.1, ← w827815.2]
  have hc1 : c ≤ 1 := le_of_lt hc
  refine sup_le (le_trans ?_ (le_iSup _ 1)) (le_trans ?_ (le_iSup _ (c - 1)))
  · norm_num [w560912.w340612, hc1]
  · norm_num [w560912.w340612, hc1]

variable (hM : M.v296260 = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem w525941 (s : OnePoint K) :
    w926984 p (v259673 K) (fun v => w560912.v777704 (v532100 M v)) s = (w560912.v777704 (v532100 M s)).v933416 1 := by
  have h0 : ((0 : K) : OnePoint K) ≠ .infty := by simp
  have top : v532100 M (0 : K) ⊔ v532100 M .infty = ⊤ := w694147.w614521 (le_of_eq (by
    have := w919496.w391512 (v532100 M (0 : K)) (v532100 M .infty)
    rw [w097359 h0, w694147.val_bot, add_zero] at this
    rw [this]
    change (w284285 M).v296260 = w553964 (v532100 M _) + w553964 (v532100 M _)
    rw [w624788 hM, w289895 hM, w289895 hM]
    norm_num))
  refine (w560912.w112386 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [w560912.w328518, w560912.w340612]
    split_ifs with h1 h2
    · rw [← w413761 p top s]
      exact (w926984 p _ _ s).anti (by linarith : a ≤ 1)
    · have := w503504 p (v259673 K) (v532100 M) (X := w719275 M) (fun v _ => le_rfl) s
      rw [w612760] at this
      exact le_trans this ((w926984 p _ _ s).anti (by norm_num; linarith))
    · exact bot_le
  · rw [w931324, w560912.w669734, w560912.w489059, Finset.sum_congr rfl fun v _ => w560912.w489059 _]
    change ∑ v ∈ v259673 K, w553964 (v532100 M v) = w553964 (v532100 M s) + 1 * (w284285 M).v296260
    simp [w289895 hM, w624788 hM]
    norm_num

omit hM in
def w282760 (M : w322504.{0} K) (s : OnePoint K) : w559729 (w284285 M) := w755921 (v532100 M s)

omit [IsAlgClosed K] in
theorem w194319 {s s' : OnePoint K} (h : s ≠ s') : w560912.w880964 (w282760 M s) (w282760 M s') :=
  w724036 (L := v885827 (w284285 M)) (w624788 hM) (w289895 hM s) (w289895 hM s') (w097359 h)

theorem w736010 : w182691 p (w282760 M) := by
  refine ⟨fun s s' h => w194319 hM ((v343061 p).injective.ne h), fun s => ?_⟩
  change w926984 p (v259673 K) (fun v => (w560912.v777704 (v532100 M v)).v933416 (-(1 / 2))) _ = _
  rw [w318305, w525941 p hM, w560912.w028171, Finset.sum_const, w612760]
  simp only [w282760, w755921]
  norm_num

omit [IsAlgClosed K] in
theorem w145047 : Indep (Set.range ((w987627 M).app Unit)) {U | ∃ s a, U = (w282760 M s).step a} := by
  refine w584002 hM fun f U hU => ?_
  obtain ⟨s, a, rfl⟩ := hU
  rw [w282760, w699432]
  split_ifs
  · exact fun x _ => by simp
  · exact w179887 f s
  · exact fun x hx => by simp_all; exact funext fun _ => map_zero _

omit [IsAlgClosed K] in
theorem w375669 (s s' : OnePoint K) (x : w559729 M) :
    w560912.w746031 (w282760 M s) (w282760 M s') (w842033 (w987627 M) w056045 x) := fun a => by
  have h t : val ((w987627 M).app Unit (x.step a) ⊓ v532100 M t) =
      val ((w987627 M).app Unit (x.step a)) / 2 := by
    have := w583466 (S := (w987627 M).app Unit (x.step a)) (T := v532100 M t) (w145047 hM)
      ⟨_, rfl⟩ ⟨t, 1 / 2, by rw [w282760, w699432]; norm_num⟩
    rw [w289895 hM] at this
    change w553964 _ = w553964 _ / 2
    rw [this]
    ring
  exact w170992 (h s) (h s')
end w357961.w080701.w711531
