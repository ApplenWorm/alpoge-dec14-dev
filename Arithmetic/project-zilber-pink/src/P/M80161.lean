module

public import P.M12880
public import P.M99404
import P.M02063

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open w266426

theorem w004191 (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : w879198 (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), w461013 r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ))
        (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (w482381 1 (fun k => (w890221 (n j) j (b k).c).up (-(b k).h))
          (fun i => (w890221 (n j) j (a i).c).up (a i).h) m).ex F 1) v706521
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hle : (v706521 : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have w800729 : w023300 (v706521 : Filter ℕ) (w281506 n e) := fun c => (w671871 n e c).mono_left hle
  obtain ⟨r, hr, hs⟩ := w564593 F v706521 one_pos (w281506 n e) (w281506 n e) w800729 w800729 fun c k =>
      ⟨_, ((w174330 F he hn c k).eventually
        (eventually_le_nhds (lt_add_one _))).filter_mono hle⟩
  refine ⟨r, ⟨hs, fun b a m ξ w005195 β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_, fun ξ ζ => ?_⟩,
    w742527 F he hn hle hr⟩
  · exact w523453 F n e hr m hθ (fun k => w358170 θ (b k))
      (by rintro (_ | i) <;> first | rfl | exact w358170 θ _)
  · exact w523453 F n e hr m hθ (by rintro (_ | k) <;> first | rfl | exact w358170 θ _)
      fun i => w358170 θ (a i)
  · exact tendsto_nhds_unique (w180259.v122109 F hr ξ ζ) ((w174330 F he hn ξ ζ).mono_left hle)

end w357961.v174784
