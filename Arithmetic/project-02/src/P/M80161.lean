module

public import P.M12880
public import P.M99404
import P.M02063

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

theorem w004191 (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : w879198 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), w461013 r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (w482381 1 (fun k => (w890221 (n j) j (b k).c).up (-(b k).h))
          (fun i => (w890221 (n j) j (a i).c).up (a i).h) m).ex F 1) v706521
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (v706521 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have w351495 : w023300 (v706521 : Filter ℕ) (w266426.w281506 n e) := fun ξ => (w266426.w671871 n e ξ).mono_left hhy
  have w286148 := fun ξ ζ => (w266426.w174330 F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := w564593 F v706521 one_pos (w266426.w281506 n e) (w266426.w281506 n e) w351495 w351495
    fun ξ ζ => ⟨_, (w286148 ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ w005195 β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.v122109 F ξ ζ) (w286148 ξ ζ)⟩,
    fun b a m hb ha => w266426.w742527 F he hn hhy hr b a m hb ha⟩
  · refine w266426.w523453 F n e hr m hθ (fun _ => w266426.w358170 θ _) ?_
    rintro (_ | i)
    exacts [rfl, w266426.w358170 θ _]
  · refine w266426.w523453 F n e hr m hθ ?_ fun _ => w266426.w358170 θ _
    rintro (_ | k)
    exacts [rfl, w266426.w358170 θ _]

end w357961.v174784
