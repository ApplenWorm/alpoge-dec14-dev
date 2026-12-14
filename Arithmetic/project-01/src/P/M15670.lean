import P.M49233
import P.M83381
import P.M62269

namespace w595962

open w439130.w611278 NumberField IsDedekindDomain

theorem w895420 (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : w864268 K) (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
    A.dim = g ∧ w137641 Ω ∧ A.w239166 σ Ω ∧ ∀ w ∉ S, A.w428201 w := by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, d, x, s, n, k⟩ := w769606 g
  obtain ⟨-, S, good⟩ := w143598 K X
  refine ⟨K, inferInstance, ⟨X.X, X.grp, X.proper, X.integral⟩, σ, Ω, S, d, s, ⟨U, t, u, N, ⟨x.1, x.2, x.3, x.4⟩, n, k⟩,
    fun w hw γ hγ ⟨p, prime, e, above, inertia⟩ m P hm hP => ?_⟩
  exact good w hw ⟨γ.toRingEquiv, fun z hz => hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz => by simpa using inertia z hz⟩ m P
    (by simpa [w807688.w385141] using hm) hP

end w595962
