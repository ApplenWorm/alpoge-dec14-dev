import P.M73620
import P.M12365

set_option autoImplicit false

theorem w872523.P.w443008 : w872523.w453472 := by
  intro K _ A _ σ
  refine ⟨?_, ?_, ?_⟩
  · let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic K w630365.v864631 :=
      ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).tower_top K⟩
    exact ⟨(IsAlgClosed.lift : w630365.v864631 →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩
  · obtain ⟨U, t, u, h⟩ := w595962.w939134 (w872523.w691979 A) σ
    exact ⟨u.ker, u, U, t, rfl, h.1, h.2, h.3, h.4⟩
  · rintro e g Φ Λ ⟨F, hj, -, -⟩ ⟨u, U, t, rfl, h1, h2, h3, h4⟩
    have d := F.dim_eq
    subst d
    obtain ⟨P, b, -⟩ := w872523.P.w634964.v761929 F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
    exact ⟨P, by rw [hj]; exact b⟩
