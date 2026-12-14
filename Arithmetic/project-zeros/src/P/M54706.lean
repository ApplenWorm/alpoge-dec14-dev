module

public import P.M19487
public import P.M56219
public import P.M24901
import P.M57807

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w904492 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w209100

variable {p : ℕ} [Fact p.Prime]

theorem w977780 (f g : (ZMod p)[X]) (v : OnePoint (ZMod p)) :
    v482624 f g (v343061 (K := w702044 p) p v) = v343061 (K := w702044 p) p (w689577 f g v) ∧
      w644355 f g (v343061 (K := w702044 p) p v) = w698702 v (w555703 f g) (w465446 (w689577 f g v) f g) := by
  have hr : ∀ u : OnePoint (ZMod p), v343061 (K := w702044 p) p u = u.map (algebraMap (ZMod p) (w702044 p)) := fun _ => rfl
  have h1 : v482624 f g (v343061 (K := w702044 p) p v) = v343061 (K := w702044 p) p (w689577 f g v) := by
    rw [hr, hr]
    show w689577 (f.map (algebraMap (ZMod p) (w702044 p))) (g.map (algebraMap (ZMod p) (w702044 p)))
        (v.map (algebraMap (ZMod p) (w702044 p))) = (w689577 f g v).map (algebraMap (ZMod p) (w702044 p))
    exact w598954.w564068 (algebraMap (ZMod p) (w702044 p)) f g v
  refine ⟨h1, ?_⟩
  unfold w644355
  rw [h1, hr, hr]
  show w698702 (v.map (algebraMap (ZMod p) (w702044 p))) (w555703 f g) (w465446 ((w689577 f g v).map (algebraMap (ZMod p) (w702044 p)))
      (f.map (algebraMap (ZMod p) (w702044 p))) (g.map (algebraMap (ZMod p) (w702044 p)))) = _
  rw [w598954.w165818, w598954.w165177]

theorem w942902 (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) {e : ℕ} (he : Odd e) :
    ∃ f g : (ZMod p)[X], IsCoprime f g ∧ 1 ≤ w555703 f g ∧ ∃ c : OnePoint (ZMod p) → ℕ,
      ∑ v ∈ N, c v + w555703 f g ≤ (3 * e - 1) / 2 ∧
      (∀ v ∈ N, e - c v ≠ 0 →
        v482624 f g (v343061 (K := w702044 p) p v) = v343061 (K := w702044 p) p v ∧ e - c v ≤ w644355 f g (v343061 (K := w702044 p) p v)) ∧
      ∀ s : v617641, ∃ t : v617641, v343061 (K := w702044 p) p (t.v500975 p) = v482624 f g (v343061 (K := w702044 p) p (s.v500975 p)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ := he
  have hsum : ∑ v ∈ N, (fun _ => 2 * k + 1) v = 2 * ((3 * (2 * k + 1) - 1) / 2) + 1 := by
    simp only [Finset.sum_const, hN, smul_eq_mul]; omega
  have w286148 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w →
      (3 * (2 * k + 1) - 1) / 2 < (fun _ => 2 * k + 1) v + (fun _ => 2 * k + 1) w := by
    intro v _ w _ _
    show (3 * (2 * k + 1) - 1) / 2 < 2 * k + 1 + (2 * k + 1)
    omega
  obtain ⟨f, g, hfg, h1, hd, c, hc, w573381⟩ := w920300.w209100.v074849 N hN (fun _ => 2 * k + 1) _ hsum w286148
  have w394419 : ∀ x : OnePoint (ZMod p), ∃ t : v617641, t.v500975 p = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe a => exact ⟨some (a.val : ℤ), by simp [v617641.v500975, ZMod.natCast_zmod_val]⟩
  refine ⟨f, g, hfg, h1, c, by omega, ?_, ?_⟩
  · intro v w974297 w713276
    obtain ⟨-, w291978⟩ := w573381 v w974297
    obtain ⟨hfix, w472461⟩ := w291978 (show c v < 2 * k + 1 by omega)
    obtain ⟨hr1, w367731⟩ := w977780 f g v
    refine ⟨by rw [hr1, hfix], ?_⟩
    rw [w367731, hfix]
    exact w472461
  · intro s
    obtain ⟨t, ht⟩ := w394419 (w689577 f g (s.v500975 p))
    refine ⟨t, ?_⟩
    rw [ht, (w977780 f g (s.v500975 p)).1]

end w920300.w651662
