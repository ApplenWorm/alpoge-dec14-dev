module

public import P.M61075
public import P.M43185
public import P.M76341
public import P.M81303
public import P.M17602
public import P.M31527

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492 MeasureTheory

variable {A : v746865} (P : Nat.Primes)

theorem w061832 (c : w569116 A.M) {y : A.M.F} {R : ℕ} (hy : w327685 y R) (q : ℕ) {p : w637941 P × w637941 P}
    (hp : p ≠ 0) :
    c.w625229 (w004295 OnePoint.infty) y R - c.v201174 + ∑ v : ZMod P, v166931 P c v q ≤ w530770 (w520393 P c p) (A.w420401 P y) := by
  have hg : (w004295 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have hF : Integrable fun a => (c.step a).w625229 (w004295 OnePoint.infty) y R - if a < 0 then y.v463997 else 0 :=
    w043232.w855786 c (fun 𝔟 => 𝔟.w625229 (w004295 OnePoint.infty) y R)
      (by rw [w043232.w968896 hg hy, w925553.w510089])
      (by rw [w043232.w968896 hg hy, w560912.w259590])
  have hD : Integrable fun a => (c.step a).v201174 := w912438.w089183 c
  have hO : ∀ v : ZMod P, Integrable fun a => v121985 P (c.step a) v q := fun v => w899436 P c v q
  obtain ⟨hG, hip⟩ := w043232.w447700 (w520393 P c p) (A.w420401 P y)
  have hm : (A.w420401 P y).v463997 = y.v463997 := (w357961.w080701.w194888 P y).1
  have w167635 : ∀ a, ((c.step a).w625229 (w004295 OnePoint.infty) y R - if a < 0 then y.v463997 else 0) -
      (c.step a).v201174 + ∑ v : ZMod P, v121985 P (c.step a) v q ≤
      w530770 (w560912.v777704 ((w520393 P c p).step a)) (A.w420401 P y) - if a < 0 then (A.w420401 P y).v463997 else 0 := by
    intro a
    have h := w117539 P (c.deg a) hy q hp
    rw [w243467 P c hp a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ v : ZMod P, v121985 P (c.step a) v q = ∑ v : ZMod P, v166931 P c v q :=
    integral_finset_sum _ fun v _ => hO v
  calc c.w625229 (w004295 OnePoint.infty) y R - c.v201174 + ∑ v : ZMod P, v166931 P c v q
      = ∫ a, (((c.step a).w625229 (w004295 OnePoint.infty) y R - if a < 0 then y.v463997 else 0) -
          (c.step a).v201174 + ∑ v : ZMod P, v121985 P (c.step a) v q) := by
        have e1 := integral_add (hF.sub hD) (integrable_finset_sum Finset.univ fun v _ => hO v)
        have e2 := integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have w694113 : c.w625229 (w004295 OnePoint.infty) y R =
            ∫ a, ((c.step a).w625229 (w004295 OnePoint.infty) y R - if a < 0 then y.v463997 else 0) := rfl
        have w033666 : c.v201174 = ∫ a, (c.step a).v201174 := rfl
        rw [e1, e2, hsum, w694113, w033666]
    _ ≤ ∫ a, (w530770 (w560912.v777704 ((w520393 P c p).step a)) (A.w420401 P y) - if a < 0 then (A.w420401 P y).v463997 else 0) :=
        integral_mono ((hF.sub hD).add (integrable_finset_sum _ fun v _ => hO v)) hG w167635
    _ = w530770 (w520393 P c p) (A.w420401 P y) := hip.symm

theorem w396432 (c : w569116 A.M) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : w327685 x R) {q : ℕ} (hq : 2 * R ≤ q) :
    c.w625229 (w320320 u) x R ≤ w530770 (w520393 P c (w392221 P (u : ZMod P), 1)) (A.w420401 P x) + v166931 P c (u : ZMod P) q := by
  have hg : (w320320 u).det ≠ 0 := by simp [w320320, Matrix.det_fin_two]
  have hp : ((w392221 P (u : ZMod P), 1) : w637941 P × w637941 P) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Prod.snd h)
  have hF : Integrable fun a => (c.step a).w625229 (w320320 u) x R - if a < 0 then x.v463997 else 0 :=
    w043232.w855786 c (fun 𝔟 => 𝔟.w625229 (w320320 u) x R)
      (by rw [w043232.w968896 hg hx, w925553.w510089])
      (by rw [w043232.w968896 hg hx, w560912.w259590])
  have hO : Integrable fun a => v121985 P (c.step a) (u : ZMod P) q := w899436 P c _ q
  obtain ⟨hG, hip⟩ := w043232.w447700 (w520393 P c (w392221 P (u : ZMod P), 1)) (A.w420401 P x)
  have hm : (A.w420401 P x).v463997 = x.v463997 := (w357961.w080701.w194888 P x).1
  have w167635 : ∀ a, ((c.step a).w625229 (w320320 u) x R - if a < 0 then x.v463997 else 0) ≤
      (w530770 (w560912.v777704 ((w520393 P c (w392221 P (u : ZMod P), 1)).step a)) (A.w420401 P x) -
        if a < 0 then (A.w420401 P x).v463997 else 0) + v121985 P (c.step a) (u : ZMod P) q := by
    intro a
    have h := w503733 P (c.deg a) u hx hq
    rw [w243467 P c hp a, hm]
    split_ifs <;> linarith
  calc c.w625229 (w320320 u) x R
      = ∫ a, ((c.step a).w625229 (w320320 u) x R - if a < 0 then x.v463997 else 0) := rfl
    _ ≤ ∫ a, ((w530770 (w560912.v777704 ((w520393 P c (w392221 P (u : ZMod P), 1)).step a)) (A.w420401 P x) -
          if a < 0 then (A.w420401 P x).v463997 else 0) + v121985 P (c.step a) (u : ZMod P) q) :=
        integral_mono hF (hG.add hO) w167635
    _ = w530770 (w520393 P c (w392221 P (u : ZMod P), 1)) (A.w420401 P x) + v166931 P c (u : ZMod P) q := by
        rw [integral_add hG hO, ← hip]; rfl

end w883580
