module

public import P.M93717
public import P.M18613

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {I : Type} [Fintype I]

theorem w478601.w571075 (F : w478601 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit} (hY : F.w441683 h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    w919496.v560712 (F.w779923 (-x) (F.w779923 w' Y)) (F.w779923 c' (F.w779923 (-x) (F.w779923 w Y))) ≤ 4 * val (F.E B) +
      2 * (w476332 (fun n => F.E {k | n ≤ (-x) k}) s (F.w779923 (-x) (F.w779923 w' Y)) -
        w476332 (fun n => F.E {k | n ≤ (-x) k}) s (F.w779923 (-x) (F.w779923 w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  have w305471 := w478601.w547565 hY H
  have w734719 := w478601.w547565 hY H₀
  have card : (0 : ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.w335195 (-x) _ _).trans w305471
  have h₂ := F.w890103 (-x) w' (F.w779923 w Y) s hs
  have h₃ := (w977257 (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left w305471 card)
  have h₄ := (w977257 (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left w734719 card)
  have h₅ := F.w453858 w (F.w779923 w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [w478601.w834841 (F.w306721 x _) hc', F.w001179, F.w001179]
  rw [w919496.w640794] at h₁
  linarith [w919496.w654087 (F.w779923 (-x) (F.w779923 w' Y)) (F.w779923 (-x) (F.w779923 w' (F.w779923 w Y)))
    (F.w779923 w' (F.w779923 (-x) (F.w779923 w Y)))]

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def w353012 (i : ℕ) : w143928 K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem w687507 (f i : ℕ) (s : OnePoint K) :
    (w353012 K p i).up 1 ((w143928.v254319 K p).v485831 (f + i) s) = (w143928.v254319 K p).v485831 f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
theorem w649700 (f : ℕ) : (w143928.v254319 K p).v485831 f (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
theorem w106433 (i : ℕ) : (w353012 K p i).up 1 (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)

variable [Infinite K]
theorem w583168 (f i : ℕ) {X : w657597 M} (hX : X.w015542) (c : w904492.v174840 M) :
    w775528.w639134 (f + i) (0 : K) c (w775528.gen (w143928.v254319 K p) f X hX) = (X.pull (w353012 K p i)).w467236 (w004295 (0 : K)) c := by
  have det : (w004295 ((0 : K) : OnePoint K)).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have hX' : (X.pull (w353012 K p i)).w015542 := (X.w101167 _).2.1.2 hX
  have e : w775528.gen (w143928.v254319 K p) f X hX = w775528.gen (w143928.v254319 K p) (f + i + 0) _ hX' := w775528.ext fun s => by
    change X.v892529 _ = (X.pull (w353012 K p i)).v892529 _
    rw [w657597.w776245 _ _ _ (w420380 _), ← w143928.w919103, add_zero, w687507]
  rw [e, w775528.w283177, w649700]
  exact w657597.w535311 det _ c det (one_smul K _).symm _ 0 (by simp [v174840.smul]) (by simp [v174840.smul])
theorem w478601.w297177 {F : w478601 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ) {X : w657597 M}
    (hX : X.w015542) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : w904492.v174840 M}
    (hc : F.v208099 c fun k => (p ^ i : ℕ) * x k + w k) : w775528.w639134 (f + i) (0 : K) c (w775528.gen (w143928.v254319 K p) f X hX) =
      F.w779923 (-x) (F.w779923 w (F.w332864 x R (X.w324956 (w004295 (0 : K)) _))) := by
  rw [w583168, w478601.w586146 hx X (w353012 K p i) _ hw hc, w106433]
end w357961.w080701.v687446
