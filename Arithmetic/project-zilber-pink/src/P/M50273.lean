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

theorem w478601.w571075 (F : w478601 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit}
    (hY : F.w441683 h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l))
    {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    w919496.v560712 (F.w779923 (-x) (F.w779923 w' Y)) (F.w779923 c' (F.w779923 (-x) (F.w779923 w Y))) ≤ 4 * val (F.E B) +
      2 * (w476332 (fun n => F.E {k | n ≤ (-x) k}) s (F.w779923 (-x) (F.w779923 w' Y)) -
        w476332 (fun n => F.E {k | n ≤ (-x) k}) s (F.w779923 (-x) (F.w779923 w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  rw [w478601.w834841 (F.w306721 x _) hc']
  rw [F.w001179, F.w001179]
  refine (w919496.w654087 _ (F.w779923 (-x) (F.w779923 w' (F.w779923 w Y))) _).trans ?_
  have w305471 := w478601.w547565 hY H
  have r := w977257 (fun n => F.E {k | n ≤ (-x) k}) s
  linarith [(F.w335195 (-x) _ _).trans ((w919496.w640794 _ _).trans_le w305471),
    F.w890103 _ w' (F.w779923 w Y) _ hs,
    r (F.w779923 w' (F.w779923 w Y)) (F.w779923 w' Y), r (F.w779923 w (F.w779923 w₀ Y)) (F.w779923 w Y),
    mul_le_mul_of_nonneg_left w305471 s.card.cast_nonneg,
    mul_le_mul_of_nonneg_left (w478601.w547565 hY H₀) s.card.cast_nonneg,
    F.w453858 w (F.w779923 w₀ Y) s fun n => {k | n ≤ (-x) k}]
variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def w353012 (i : ℕ) : w143928 K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem w687507 (f i : ℕ) (s : OnePoint K) :
    (w353012 K p i).up 1 ((w143928.v254319 K p).v485831 (f + i) s) = (w143928.v254319 K p).v485831 f s := by
  cases s with
  | infty => rfl
  | coe a =>
    exact congrArg _ (show iterateFrobeniusEquiv K p i ((frobeniusEquiv K p).symm^[f + i] a) =
      (frobeniusEquiv K p).symm^[f] a by
        rw [add_comm f i, Function.iterate_add_apply, iterateFrobeniusEquiv_def,
          iterate_frobeniusEquiv_symm_pow_p_pow])
theorem w649700 (f : ℕ) : (w143928.v254319 K p).v485831 f (0 : K) = (0 : K) :=
  congrArg _ (show (frobeniusEquiv K p).symm^[f] 0 = 0 from Function.iterate_fixed (map_zero _) f)
theorem w106433 (i : ℕ) : (w353012 K p i).up 1 (0 : K) = (0 : K) :=
  by simpa only [w649700] using w687507 p 0 i ((0 : K) : OnePoint K)
variable [Infinite K]
theorem w583168 (f i : ℕ) {X : w657597 M} (hX : X.w015542) (c : w904492.v174840 M) :
    w775528.w639134 (f + i) (0 : K) c (w775528.gen (w143928.v254319 K p) f X hX) =
      (X.pull (w353012 K p i)).w467236 (w004295 (0 : K)) c := by
  have hY := (X.w101167 (w353012 K p i)).2.1.2 hX
  have e : w775528.gen (w143928.v254319 K p) f X hX = w775528.gen _ (f + i) _ hY :=
    w775528.ext fun s => by
      show X.v892529 (v749107 _) = (X.pull _).v892529 (v749107 _)
      rw [w657597.w776245 _ _ _ (w420380 _), ← w143928.w919103, w687507]
  have hc : c.smul ((w143928.v254319 K p).q ^ 0) = c := by
    cases c
    simp [w904492.v174840.smul]
  have g := w775528.w283177 (Λ := w143928.v254319 K p) (f + i) (0 : K) c 0 _ hY
  rw [Nat.add_zero, w649700, hc] at g
  exact e ▸ g
theorem w478601.w297177 {F : w478601 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ)
    {X : w657597 M} (hX : X.w015542) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : w904492.v174840 M}
    (hc : F.v208099 c fun k => (p ^ i : ℕ) * x k + w k) :
    w775528.w639134 (f + i) (0 : K) c (w775528.gen (w143928.v254319 K p) f X hX) =
      F.w779923 (-x) (F.w779923 w (F.w332864 x R (X.w324956 (w004295 (0 : K)) _))) := by
  rw [w583168, w478601.w586146 hx X (w353012 K p i) (0 : K) hw hc, w106433]
end w357961.w080701.v687446
