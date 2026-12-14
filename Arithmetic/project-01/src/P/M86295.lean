import P.M94968
import P.M73597

set_option autoImplicit false

namespace w675311.w776185

theorem w803812 : w580170 → w650347 := by
  intro pl B _ _ _ A _ _ _ n O N θ θ' mv k s hs
  obtain ⟨o, -, -, -, -, -, x, y, -⟩ := (pl A n (N s)).2.2.1 (mv.w779923 s hs)
  have e : ∀ T : A, Polynomial.aeval T (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (v272779 n) j) = w392085 n k T := fun T => map_sum _ _ _
  refine (w800264.v185148 (N := N) ((w800264.v957874 (θ s) s).sub (w800264.v034485 (θ' s) s)) ((mv.deriv s hs).congr_left fun t => ?_)
    (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (v272779 n) j)).congr_left fun t => ?_
  · rw [w800264.wt (mv.wt s hs _).1 (mv.wt s hs _).2]
  · obtain ⟨x0, x1, -⟩ := x _ (mv.wt s hs (t - s)).1
    obtain ⟨w253539, w223984, -⟩ := y _ (mv.wt s hs (t - s)).2
    rw [e, e, w800264.v784864 (fun j => v780494 n j (N s)) _ _ o x0 x1 w253539 w223984 k (P := w392085 n k (N s)) rfl]

end w675311.w776185
