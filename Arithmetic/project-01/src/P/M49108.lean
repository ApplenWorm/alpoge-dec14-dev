import P.M86570
import P.M19575
import P.M09232

namespace w595962.v240081.w860681

open w242173.K w807688 Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {m g : ℕ}

private def w130123 (c : w874488 A.X (Fin m)) : w123946.v209447 A.X (Fin m) :=
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem w354610 {c : w874488 A.X (Fin m)} {P Q : w300491 A σ} {x : Fin m → ℂ}
    (h : c.w375031 P.v207258 x) (k : c.w375031 Q.v207258 x) : P = Q :=
  w300491.ext (congrArg (·.left) (w123946.v209447.w588642.ext (w130123 c) (P := P.hom) (Q := Q.hom) h k))

open Filter Topology in
private theorem w020261 {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : DiscreteTopology Λ) {v : Fin g → ℂ}
    (hm : ∀ s : ℂ, s • v ∈ Λ) : v = 0 := by
  have o : IsOpen {s : ℂ | s • v = 0} := by
    have := (discreteTopology_iff_isOpen_singleton_zero.1 hΛ).preimage
      (f := fun s : ℂ => (⟨s • v, hm s⟩ : Λ)) (by fun_prop)
    convert this using 1
    ext s
    simp [Subtype.ext_iff]
  obtain ⟨s, hs, s0⟩ : ∃ s : ℂ, s • v = 0 ∧ s ≠ 0 :=
    have hn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • v = 0 := nhdsWithin_le_nhds (o.mem_nhds (by simp))
    (hn.and self_mem_nhdsWithin).exists
  exact (smul_eq_zero.1 hs).resolve_left s0

theorem v177402 {u : (Fin g → ℂ) →+ w300491 A σ} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}
    (c : w874488 A.X (Fin m)) (hΛ : w239205.T.v885827 u.ker) (w589363 : w239205.T.w292459 u.ker H ϑ)
    (co : ∀ z, c.w375031 (u z).v207258 (ϑ z)) : H.PosDef := by
  have h₀ : ϑ ≠ 0 := fun e => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [e]; rfl)
  obtain ⟨w603763, -, hk⟩ := w589363.v585129 hΛ h₀
  have hu : ∀ v, H *ᵥ v = 0 → u v = 0 := fun v w573381 => by
    have e : ϑ v = ϑ 0 := by simpa using hk v w573381 0
    have k : c.w375031 (u v).v207258 (ϑ 0) := by rw [← e]; exact co v
    rw [← map_zero u]
    exact w354610 k (co 0)
  have w573381 : ∀ v, H *ᵥ v = 0 → v = 0 := fun v w573381 =>
    w020261 hΛ.1 fun s => hu _ (by rw [mulVec_smul, w573381, smul_zero])
  exact posDef_iff_dotProduct_mulVec.2 ⟨w603763.isHermitian, fun v v0 =>
    (w603763.dotProduct_mulVec_nonneg v).lt_of_ne' fun e => v0 (w573381 v (w603763.dotProduct_mulVec_zero_iff.1 e))⟩

end w595962.v240081.w860681
