import P.M88427
import P.M51481

namespace w595962

open w814108 NumberField Module Real w217432 w357067 w357067.w664428 w892023 w439130.w611278

theorem w982373 :
    w439130.w611278.w960567.w775996 fun g M d => w032286 (g + M + d) := by
  intro g M hM w376869 d
  beta_reduce
  rintro K _ B S σ U t u hK rfl good x
  let A : w807688.w589644 K := ⟨B.toOver, B.grp, B.proper, B.integral⟩
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* ℂ, e.comp (algebraMap K w340002) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, ρ, k⟩ := w043553 (g := w807688.dim A) (w321856 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, w094868, w158059, w204797⟩ := w188078 (n := Fin (8 * w807688.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := w206168 k z.sg z₂ z₃ w158059 w094868 w204797 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, le, fix⟩ := w391618 (A := A) (n := w807688.dim A + M + d) (S := S)
    (hK.trans (by omega)) (by omega) hM.ne' (by omega) w376869 (fun w hw γ ⟨F, h⟩ n Q nd =>
      good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2) ⟨F.p, F.prime, F.e, F.above,
        fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ n Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) n).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => z₁ γ ⟨b, a⟩
  obtain ⟨v, w573381, -⟩ := y.w191294 hM.ne'
  refine ⟨L, ‹_›, y.i, y.Ω, v, N, P, le, y.w499241, w573381, deg, ⟨p₁, p₂, p₃⟩, fun w hw nd γ hγ ⟨p, _, ι, a, h⟩ => ?_⟩
  simpa using fix w hw (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) ⟨γ.toRingEquiv, fun z m => hγ ⟨z, m⟩⟩
    ⟨⟨p, ι, a⟩, fun z q => (congrArg (‖ι <| γ z - ·‖) (pow_one z)).trans_lt (h z q)⟩


end w595962

