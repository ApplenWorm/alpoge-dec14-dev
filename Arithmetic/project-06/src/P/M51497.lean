module
public import P.M72557
import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w753611
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
  w439130.V.w052580 w667230

variable {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}

omit [NumberField k] in
theorem w049252 {D : V.v211053} {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1)
    (hf : D.w660656 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

theorem w389056 {A : V.v211053} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.w206788 m σ) (𝒜 : V.v420879 q s) {i : Fin (q + 1)} {a : V.K}
    (ha : A.w660656 (𝒜.U i) a) (O : ValuationSubring V.K)
    (hO : w032380 O (𝒜.t i)) (l : Fin (V.dim + 1)) : σ l * a ^ m ∈ O := by
  refine hO.w733639 (((𝒜.w817967 i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.w707000 x
  have hsplit : σ l * a ^ m = σ l * A.eqn x ^ m * (a / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (w461946 x).mul_mem (hA.2.2.1 l x) ((w461946 x).pow_mem (ha x hx).2.1 m)

theorem w310948 {A : V.v211053} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.w206788 m σ) : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 := by
  exact hA.2.2.2.restrictScalars (algebraMap ℚ k).injective

end w439130.v875870.w753611
