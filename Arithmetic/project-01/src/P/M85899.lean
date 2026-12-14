import P.M91970
import P.M10852
set_option autoImplicit false

open Metric Filter Topology w439130.w772194

namespace w675311

theorem w954125.w798643 (z : w705132) {n : ℕ} (m : ℕ) {Z : v748001 n} {W : v506607 n × ℂ → ℝ} (h : w668408 Z W) {ε : ℝ} (hε : 0 < ε) :
    Z.w398980 fun q => m * Real.log (max (W q) ε) := fun U t s => by
  have c := w954125.w127315 (h.2.2.1 U t s) m hε
  have wt : w668776 U fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) := ⟨c.upperSemicontinuousOn, fun y hy =>
    ⟨_, (c.continuousAt (s.1.mem_nhds hy)).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  have p := h.2.2.2 ε hε U t s
  refine ⟨wt, (z.w951385 n U _ s.1 wt).2 ⟨wt, fun y v w573381 => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (((z.w951385 n U _ s.1 p.1).1 p.2).2 y v w573381) m.cast_nonneg).trans_eq
    (Real.circleAverage_fun_smul (a := (m : ℝ))).symm

theorem w335868 : w705132 → w100376 → w958712 → w438001 := fun z T M n m Z W h => by
  obtain ⟨q, hq, pos⟩ := h.2.1
  obtain ⟨a₀, ha₀⟩ := (z.w364208 n 0 0 Z Fin.elim0).2.2.exists
  obtain ⟨-, -, t, sh, e, -⟩ := ha₀ q hq
  have hy : q.1 ∈ ball q.1 (Z.w938749 a₀ q.1) := mem_ball_self (w954125.w932506 a₀ hq.2)
  have pos' : 0 < W (q.1, t q.1) := by
    rw [e]
    exact pos
  obtain ⟨r, w575353, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (w954125.low (ρ := fun ξ => W (ξ, t ξ)) sh.1 (h.2.2.1 _ t sh) hy pos')
  obtain ⟨a, ha⟩ := T n Z
  obtain ⟨C, hC⟩ := ha _ t q.1 r sh fun ξ k => (hr k).1
  obtain ⟨g, w586492, g1, g2⟩ := w954125.w818079 q.1 w575353
  have w080042 : 0 < r / 3 := by linarith
  refine ⟨a, w954125.v537254 (w681938 := Z.w166675) (w750543 := Z.w149247) (P := Z.w715738) (γ := Z.w938749 a)
    (L := fun ξ => Real.log (1 + w142498 (ξ - q.1))) (L₀ := fun ξ => Real.log (1 + w142498 ξ))
    (D := fun ξ => w142498 fun j => w117638 g ξ (w984732 j)) (g := g) (t := t) (w := fun ε q => m * Real.log (max (W q) ε))
    (c := m * Real.log (W (q.1, t q.1) / 2)) (b := Real.log (1 + (r / 3) ^ 2)) (r := r) (C := C)
    (fun U t s => ⟨s.1, fun ξ k => ⟨s.2.2 ξ k, w954125.w932506 a (s.2.2 ξ k).2⟩, fun ε hε => w954125.w127315 (h.2.2.1 U t s) m hε,
      fun f hf => (hf U t s).continuousOn⟩)
    (w954125.w515704 Z.w739387 a) (w954125.w269078 q.1) w954125.w213012 (w954125.w781843 w586492.1 w984732) sh hy
    (fun ε hε ε' k q => mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_max_of_lt_right hε) (max_le_max le_rfl k)) m.cast_nonneg)
    (fun ε ξ k => mul_le_mul_of_nonneg_left (Real.log_le_log (half_pos pos')
      (le_max_of_le_left (hr (ball_subset_closedBall k)).2)) m.cast_nonneg)
    (fun ξ => ⟨g1 ξ, fun k => image_eq_zero_of_notMem_tsupport fun u => k (w586492.2.2 u)⟩)
    (Eventually.mono (ball_mem_nhds q.1 w080042) fun ξ k => (g2 ξ k).1) (Real.log_pos (lt_add_of_pos_right 1 (pow_pos w080042 2)))
    (fun ξ => ?_) ?_ (w954125.shift q.1) (fun ε hε l hl => hC _ l g (w954125.w798643 z m h hε) hl w586492) (M n Z)⟩
  · by_cases k : ξ ∈ ball q.1 (r / 3)
    · exact Or.inl (by simp [w142498, w117638, (g2 ξ k).2])
    · exact Or.inr (w954125.w278090 w080042 k)
  · simp [w142498]

end w675311
