module

public import P.M88703
public import P.M72672
public import P.M67128
public import P.M07097

@[expose] public section

noncomputable section

namespace w920300.v468098.w612441

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w280201 : ∃ C : ℝ, ∀ (w : w883580.w178017) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (w882505 : Fin k → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, w904492.w327685 (w882505 v) R₀), (∀ v, w.A.w152852 (w882505 v)) →
    1 ≤ k → 1 ≤ R₀ → ∀ H : ℕ, 1 ≤ H → (∀ v, |ν v| ≤ H) → (∀ v, ν v ≠ 0) →
    w.d.D ((w480057 hν w882505 R₀ hz).v565840.v892529 ((0 : ℚ), (1 : ℚ))) ≤ ∑ v, w.d.D (w882505 v) +
      C * k ^ 2 * Real.log (2 * H) * ∑ v, w225675 (w882505 v) ^ 2 + C * k * R₀ * Real.log (2 * k * R₀) := by
  obtain ⟨C, hC⟩ := w920300.w403676.w978382.w269197
  refine ⟨C, fun w k ν hν w882505 R₀ hz hfin hk hR H hH w198784 w221587 => ?_⟩
  let E : v746865.w494126 w.A k := w883580.w952030 (fun v => w004295 (ν v)) (fun v => w734484 (ν v))
    (w318072 hν) w882505 R₀ hz hfin (Finset.univ.sup fun v => v232916 (w004295 (ν v)))
    (fun v => Finset.le_sup (f := fun v => v232916 (w004295 (ν v))) (Finset.mem_univ v))
  have hoff : E.w932892 ((0 : ℚ), (1 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [w387493 E.tov999155 (fun v => E.cast v)]
    simp [w377981, E, w883580.w952030, w004295, w221587 v]
  have key := hC w.A w.d k E (fun v => ((ν v : ℤ) : OnePoint ℤ)) H R₀ 0 hk
    (fun a b hab => hν (OnePoint.coe_injective hab)) hH
    (fun v c hc => by
      have := OnePoint.coe_injective hc
      subst this
      exact w198784 v)
    (fun v => rfl) (fun v => rfl) hR (by simpa using hoff)
  have hE : w480057 hν w882505 R₀ hz = E.tov999155 := rfl
  rw [hE, w904492.v999155.w775319 E.tov999155 hoff]
  simp only [Int.cast_zero, abs_zero, add_zero] at key
  exact key

end w920300.v468098.w612441
