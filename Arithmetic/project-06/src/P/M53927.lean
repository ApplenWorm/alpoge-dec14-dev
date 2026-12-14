import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E.w816080 (v405171)
open w439130.G (w036615 w536022)

private theorem w364602 {ι : Type} {dep : ι → ℕ} :
    v405171 (fun β : w036615 dep => ((β, false) : w536022 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem w180352 {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : w036615 dep → ℝ≥0)
    (ξ : ℝ≥0) (β : w036615 dep) (hst : s β ≤ t β) (l : ℕ) :
    w499190 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      w499190 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold w499190
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem w162663 : w039032 := by
  intro w467552 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : w346892 K dep z' = w025540 (fun β : w036615 dep => ((β, false) : w536022 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.w036615.v153197 β)) - K.val (z (G.w036615.v153197 β)))
      (w346892 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [w346892, G.v099498, w025540]
      simp
      ring
    · simp [w346892, G.v099498, w025540]
  rw [hfr]
  refine ((w467552 K hK F (w346892 K dep z)).w381272 (fun β : w036615 dep => ((β, false) : w536022 dep))
    (fun β => (β, true)) _ _ y e i m w364602 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (w180352 s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end w439130.w906888.w682013.v992012
