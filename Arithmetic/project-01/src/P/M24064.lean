import P.M48158
import P.M44992
import P.M26042
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section
variable {S : w911996 w687479} {Ω : Type} [Field Ω] [Algebra w687479 Ω]
namespace w436027
variable (T : w436027 S Ω) {u n m : ℕ}
theorem w399344 {K L : Type} [Field K] [Field L] [Algebra w687479 K] [Algebra w687479 L] (φ : K →ₐ[w687479] L) (J : ℕ)
    (y : S.ι → K) : S.v987712^[J] (φ ∘ y) = φ ∘ S.v987712^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (comp_aeval_apply _ φ _).symm
theorem w047544 (u J : ℕ) : S.v987712^[J] (T.w (u + J)) = T.w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, T.app, ih]
theorem w417642 {M L : Type} [Field M] [Field L] [Algebra w687479 M] [Algebra w687479 L] (v : M →ₐ[w687479] Ω) (φ : M →ₐ[w687479] L)
    {J : ℕ} (y y₀ : S.ι → M) (h1 : v ∘ y = T.w (u + J)) (h0 : v ∘ y₀ = T.w u) :
    S.w662836 (φ ∘ y) ∧ S.v987712^[J] (φ ∘ y) = φ ∘ y₀ := by
  constructor
  · intro P hP
    have h : aeval (v ∘ y) P = 0 := by rw [h1]; exact T.on (u + J) hP
    have : aeval y P = 0 := (map_eq_zero v).1 ((comp_aeval_apply y v P).trans h)
    exact (comp_aeval_apply y φ P).symm.trans (by rw [this, map_zero])
  · rw [w399344]
    congr 1
    refine Function.Injective.comp_left (g := v) v.injective ?_
    show v ∘ _ = v ∘ _
    rw [← w399344, h1, h0, T.w047544]
theorem w116449 (u J : ℕ) : (T.w284578 u).relfinrank (T.w284578 (u + J)) = S.d ^ J * (T.Φ u).relfinrank (T.Φ (u + J)) ∧
    0 < (T.w284578 u).relfinrank (T.w284578 (u + J)) ∧ (T.w284578 u).relfinrank (T.w284578 (u + J)) ≤ S.d ^ (J * S.n) := by
  have h0 : ∀ u, T.s u 0 ≠ 0 := fun u h => by simpa [h] using T.dual u 0 0
  have hle := T.w493760 (Nat.le_add_right u J)
  constructor
  · have hc : T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
      have := T.w701147 (u := u) (g := T.s u 0) (e := 1) (by simp [w830580, h0]) J
      rw [w830580, mul_one] at this
      exact_mod_cast this
    have := w955610.J.w494693 (T.w298112 (Nat.le_add_right u J)) (T.w339920 u) (T.w339920 _) _ (T.w855353 (u + J)).1 _ hc
      (div_ne_zero (h0 u) (pow_ne_zero _ (h0 _))) (S.d ^ J) (pow_pos (by have := S.two_le; omega) J)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ (h0 _)), (T.w855353 u).2, (T.w855353 _).2] at this
  · haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap w687479 Ω).injective
    have e : extendScalars hle = adjoin (T.w284578 u) (Set.range (T.w (u + J))) := by
      refine le_antisymm (show T.w284578 (u + J) ≤ (adjoin (T.w284578 u) (Set.range (T.w (u + J)))).restrictScalars w687479 from
        adjoin_le_iff.2 ?_) (adjoin_le_iff.2 fun x hx => subset_adjoin w687479 _ (.inl hx))
      rintro x (hx | hx)
      · exact subset_adjoin (T.w284578 u) _ hx
      · exact (adjoin (T.w284578 u) (Set.range (T.w (u + J)))).algebraMap_mem ⟨x, subset_adjoin w687479 _ (.inr hx)⟩
    rw [relfinrank_eq_finrank_of_le hle, e]
    let z : S.ι → AlgebraicClosure Ω := fun i => algebraMap Ω _ (T.w u i)
    refine (w955610.J.w242273 (T.w (u + J)) (fun i => ?_) _ (S.w467770 J z) fun φ => ?_).imp_right
      (·.trans (S.w933537 J z))
    · exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (T.w284578 u).toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact T.w250482 u a))
        (IsIntegral.isAlgebraic ((T.w912447 _ u _).1 (T.w293828 (u + J) i)))).isIntegral (K := T.w284578 u)
    · exact (T.w417642 ((adjoin (T.w284578 u) (Set.range (T.w (u + J)))).val.restrictScalars w687479) (φ.restrictScalars w687479)
        (fun i => ⟨T.w (u + J) i, subset_adjoin _ _ ⟨i, rfl⟩⟩)
        (fun i => algebraMap (T.w284578 u) _ ⟨T.w u i, subset_adjoin w687479 _ (.inl ⟨i, rfl⟩)⟩) rfl rfl).imp_right
        (·.trans (funext fun i => φ.commutes _))
end w436027
end
end w955610
