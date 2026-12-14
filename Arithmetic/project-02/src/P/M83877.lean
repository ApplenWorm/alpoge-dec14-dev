import P.M30599

namespace w439130.w705092.w494574.w911996

open scoped LaurentSeries

private theorem w513388 {F E : Type} [Field F] [Field E] [Algebra F E] {g n : ℕ}
    {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : w405005 g χ v ι μ) : w374000 g v ι μ := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, hf, ho, hl, w573381, -⟩ := h.2.2 k hk
  exact ⟨f, hf ▸ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩), ho, hl, w573381⟩

theorem w908747 : w464628 := by
  intro g r ε B h F _ _ hr A S hA w418967
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ :=
    h F hr A Fin.elim0 S hA (fun i => i.elim0) fun w hw => by
      obtain ⟨ι, μ, O, B', hd, hO, hB, hs, w387345⟩ := w418967 w hw
      exact ⟨ι, μ, O, B', hd, hO, hB, hs, w387345, fun i => i.elim0⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν,
    fun v => (hμ v).imp fun _ => w513388,
    fun v => (hν v).imp fun _ => w513388, hfin, hsum⟩

end w439130.w705092.w494574.w911996
