module

public import P.M77340
public import P.M24249
import P.M75964

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem w978300 (F : Flat) {T : w889322 B Z W V X} {y : V → v297605} (h0 : T ≠ 0) (hy : 0 < Flat.w844658 y)
    {D : w974874 B} {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.v048733 b ⊆ w349048 y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (w772680 (D.v048733 b) - w772680 (D.w268908 t b)) ≤ w389865 F T y fun b => convexHull ℝ (D.w268908 t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : w771790 D (Fin N → Z) (Fin N → W), t.w088085 (T.w857491 N) ≠ 0 ∧
      (∀ i, κ * N * D.w476309 i ≤ t.w542240 i) ∧
      ∑ b, t.v125779 b + N * (e₀ - ε') ≤ F.val (w156992 (t.w088085 (T.w857491 N)) (D.w357705 y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, w713276, hs, w573381⟩ := w283413.w547360 F (w283413.w167586 h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (w901737 F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := w283413.w502882 t (S := (T.w857491 q).w857491 n) (T := T.w857491 (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (w283413.w157954 T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.v915263 w713276, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (w573381.trans (F.tov412880.v163401 hres _))
    simp only [h1]
    push_cast
    ring

end w357961.v174784
