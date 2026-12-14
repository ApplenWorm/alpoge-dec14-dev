import P.M36762
import P.M97671
import P.M86353
import P.M83449
set_option autoImplicit false
noncomputable section
namespace w259781.w186993
open Set w955610 w803620 w740347.w196953.J
theorem w200640 (w219469 : w259781.w398483) (w679297 : w803620.w530843) (w706332 : w803620.w015025) (w115587 : w259781.w162231) : w259781.w307827 := by
  intro Ω R _ _ _ _ n z D co ι _ J x ⟨j₀, _, x₀⟩ m m0 g w656176 kl
  have key : ∀ O : ValuationSubring R, Over Ω O → ∃ u : Fin n → R, (w932892 J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧
      ∃ _ : Unit, O.valuation g ≤ O.valuation (w527511 D u ^ m) := fun O o => by
    by_cases w586492 : g = 0
    · exact ⟨1, fun _ _ => map_one _, (), by rw [w586492, map_zero]; exact zero_le⟩
    by_cases off : w932892 J O.valuation x
    · obtain ⟨j, w874362, l⟩ := off
      have xj : x j ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 x₀).trans_le (l j₀))
      have q : ∀ (V : ValuationSubring R) i, x i / x j ∈ V ↔ V.valuation (x i) ≤ V.valuation (x j) := fun V i => by
        rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 xj)]
      have a := ((w706332 Ω R co.1 _ z D co.w357546 _ m _).2.2 g w656176).2.2 _ (fun i => x ((Fintype.equivFin ι).symm i) / x j) fun V _ h => by
        have b : w932892 J V.valuation x := ⟨j, w874362, fun i => (q V i).1 (by simpa using h (Fintype.equivFin ι i))⟩
        exact ite_eq_left fun _ => b
      obtain ⟨u, w736026, b⟩ := w219469 Ω R n z D co m m0 _ _ m g (fun V v => (a V v).mono (one_mul _).le) O o fun i => (q O _).2 (l _)
      rw [one_mul] at b
      obtain ⟨y, -, w223984, y2⟩ := w476393.w740474 (D := D) w736026 fun e => w586492 (by simpa [e, m0.ne'] using b)
      exact ⟨y, fun _ => w223984, (), by rwa [map_pow, y2]⟩
    obtain ⟨l, e, h, w228463, -, q⟩ := w679297 Ω R co.1 _ z D co.w357546 m m0 g w586492 kl O o
    have h0 : ∏ c, h c ≠ 0 := fun a => w586492 (by rw [q, a, div_zero, zero_pow m0.ne', mul_zero])
    refine ⟨h, fun a => absurd a off, (), ?_⟩
    rw [q, w476393.w560522 fun j => Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j), mul_div_cancel_left₀ _ h0, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => w228463 j))
  obtain ⟨U, T, H⟩ := w038401.v738330 (Ω := Ω) w115587 J x (fun u : Fin n → R => u) g (fun u (_ : Unit) => w527511 D u ^ m) key
  refine ⟨U, T, fun O => ?_⟩
  obtain ⟨u, w204465, a, c, c1, -, b⟩ := H O
  refine ⟨u, w204465, b.trans ?_, a⟩
  rw [map_mul, map_pow]
  refine mul_le_mul' ?_ le_rfl
  rcases c1 with rfl | c1
  · rw [map_one, map_one]
    exact w017923 _ _
  · exact w647261 (fun c : T => algebraMap Ω R c) O ⟨c, c1⟩
end w259781.w186993
