import P.M61201
import P.M77925
import P.M68241

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w926680.w682902
open Matrix Complex NumberField Module Polynomial w581521.L w581521.E.w344946 w581521.Z.w384949
open W (v699051 w137743)
variable {D : w063846}

theorem w211112 {X : w427199 D.n ℝ} (h : X ∈ v325187 D.L ℝ) : Xᵀ * w814766 D.L D.y₀ = w814766 D.L D.y₀ * X := by
  have k : Xᵀ * w825663 D.L ℝ = w825663 D.L ℝ * X := w307637 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w650234 h]
  have c : Commute X (ad D.L ℝ D.y₀) := w327887.1 h _
  have c' : X * w178655 D.L D.y₀ = w178655 D.L D.y₀ * X := (Commute.one_right X).add_right ((c.pow_right 2).smul_right (2 : ℝ))
  rw [w814766, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c']
theorem w460782 {Q T : w427199 D.n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) {μ : ℂ} (z : (scalar _ μ - T.map ofReal).det = 0) :
    ∃ r : ℝ, μ = r := by
  obtain ⟨P, P', d, e, -, rfl⟩ := w450089 h s
  have e1 : scalar _ μ = P.map ofReal * (diagonal fun _ => μ) * P'.map ofReal := by
    rw [scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, w310978 e]
  rw [e1, w810415, w810415, diagonal_map ofReal_zero, ← sub_mul, ← mul_sub, diagonal_sub, det_mul, det_mul, mul_right_comm, ← det_mul, w310978 e,
    det_one, one_mul, det_diagonal, Finset.prod_eq_zero_iff] at z
  obtain ⟨i, -, a⟩ := z
  exact ⟨_, sub_eq_zero.1 a⟩
theorem w435932 (s : v699051 D) (b : w524132 D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* w427199 D.n ℚ),
    1 < finrank ℚ K ∧ ∀ ω, ω ∈ w137743 D ↔ ∃ x, ρ x = ω := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (v325187 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (w155052 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := w847524 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* w427199 D.n ℚ), ∀ ω, ω ∈ w137743 D ↔ ∃ x, ρ x = ω :=
    ⟨v325187 D.L ℚ, f.toField, (v325187 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, w327887.2 h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact w327887.1 x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  refine ⟨K, inferInstance, {}, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩, ρ,
    by_contra fun l => ?_, h⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (w343542 (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := w460782 (w396750 D.mem) (w211112 (w413334 (w327887.2 ((h _).2 ⟨x, rfl⟩)))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · obtain ⟨ω, m, n⟩ := b
    obtain ⟨x, rfl⟩ := (h ω).1 m
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 (le_antisymm (not_lt.1 l) finrank_pos) x
    exact n c (by rw [map_rat_smul, map_one])

theorem w728312 {B A' : w427199 D.n ℤ} (e : (1 + (3 : ℤ) • B) * A' = 1) (r : w964983.w379299 D ((1 + (3 : ℤ) • B).map (Int.cast : ℤ → ℝ))) :
    ∃ γ ∈ D.w499190 3, γ.1 = 1 + (3 : ℤ) • B := by
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : w427199 D.n ℤ →+* w427199 D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨_, A', e, mul_eq_one_comm.1 e⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm (Set.image_subset_iff.2 r.2)
    fun x hx => ⟨_, (w964983.P.w049875 r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (mul_nonsing_inv _ r.1.1)).trans
      (one_mulVec x))⟩⟩, fun i j => ?_⟩, rfl⟩
  · rw [map_mul, map_mul, ← w964983.Y.w902578, ← w964983.Y.w902578]
    exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))
  · simp only [add_sub_cancel_left]
    exact Dvd.intro _ rfl

end w581521.w926680.w682902
