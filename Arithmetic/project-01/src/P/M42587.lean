import P.M11232
import P.M76665

namespace w675311.K

theorem w814267 : w914356 → v476997 := by
  intro o k Ω E _ _ _ _ _ _ _ _ n r m z D y D' μ w π hz hy w837908 h
  obtain ⟨m', π', p, q⟩ := w585574.v044035 o.w676138 hz hy.tb w837908
  refine ⟨m', π', p, fun O u i D₁ d un f I => ?_⟩
  obtain ⟨u', i', D₂, d', e, f', a⟩ := q O u i D₁ d f
  obtain ⟨J, b, c⟩ := a I
  have := h O u' i' D₂ d' (e ▸ un) f' J
  rw [e, show wt J i' = wt I i from b] at this
  exact (congrArg (fun x => O.valuation (x * _)) c).trans_le this

end w675311.K
