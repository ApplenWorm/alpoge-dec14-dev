import P.M19671
import P.M19154
import P.M42770

set_option autoImplicit false
noncomputable section
namespace w258468.w987873
open MvPolynomial IntermediateField Set
open Filter hiding map

theorem w883369 (d0 : w258468.w412568) (w015032 : w258468.w114079) : w258468.w792789 := by
  intro k K _ _ _ _ fg ι _ _ ac ne τ y tb R hR
  have s : ∀ c : K, v081207 c R = ev (RingHom.id K) c R := fun c => v751435 c R
  obtain ⟨g, B, E, nz⟩ := v046139 ((s _).symm.trans_ne (hR 0))
  obtain ⟨δ, w187344⟩ := (d0 k K fg ι ac ne (Option τ) y tb B).2.1 fun z => nz K (RingHom.id K) 0 (by rw [z, map_zero])
  have w586492 : ∀ c, g.eval (algebraMap k K c) ≠ 0 := fun c z => hR c (by rw [s, E, z, map_zero, zero_mul])
  refine ⟨δ, B, w187344, fun c => ⟨_, inv_ne_zero (w586492 c), fun O o => ?_⟩, ?_⟩
  · have b : ∀ β, O.valuation (B.coeff β) ≤ w902116 O B := fun β => by
      by_cases u : β ∈ B.support
      · exact Finset.le_sup (f := fun α => O.valuation (B.coeff α)) u
      · rw [notMem_support_iff.1 u, map_zero]
        exact zero_le
    have : w902116 O (v081207 (algebraMap k K c) R) ≤ O.valuation (g.eval (algebraMap k K c)) * w902116 O B := Finset.sup_le fun α _ => by
      rw [s, E, coeff_C_mul, map_mul]
      exact mul_le_mul' le_rfl (val _ b (O.valuation_le_one ⟨_, o.1 c⟩) α)
    rw [pow_zero, mul_one, map_inv₀]
    exact (mul_le_mul' le_rfl this).trans_eq (inv_mul_cancel_left₀ ((map_ne_zero _).2 (w586492 c)) _)
  obtain ⟨c₀, c0, P, w462872, w188036⟩ := w187344
  have := tb.isAlgebraic_field
  have := (fg.top (adjoin k (range y))).fin
  have : Fintype (K →ₐ[adjoin k (range y)] AlgebraicClosure K) := minpoly.AlgHom.fintype _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι k →ₐ[k] AlgebraicClosure K, φ = aeval (algebraMap K (AlgebraicClosure K) ∘ y) := ⟨_, rfl⟩
  have inj : Function.Injective φ.toRingHom := hφ ▸
    tb.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective
  have key : ∀ t, ∏ σ : K →ₐ[adjoin k (range y)] AlgebraicClosure K, ev σ.toRingHom t B = C c₀ * ev φ.toRingHom t P := fun t => by
    have := congrArg (ev (RingHom.id _) t) w188036
    rw [v558972, finprod_eq_prod_of_fintype, map_prod, map_mul, w194685, w445233, ← hφ] at this
    simpa only [w201548, RingHom.id_comp, RingHom.id_apply] using this
  have h2 : ∀ t, ev φ.toRingHom t P ≠ 0 := fun t =>
    right_ne_zero_of_mul ((key t).symm.trans_ne (Finset.prod_ne_zero_iff.2 fun σ _ => nz _ _ _))
  filter_upwards [v418731 (k := k) inj w462872.1 h2, v201174 (P := P) fun z => h2 0 (by rw [z, map_zero])] with c p1 p2
  have w685942 : v593690 k y δ (ev (RingHom.id K) (algebraMap k K c) B) := ⟨c₀, c0, _, ⟨p1, p2.trans w462872.2⟩, by
    have q : φ.toRingHom (algebraMap k _ c) = algebraMap k _ c := φ.commutes c
    rw [v558972, finprod_eq_prod_of_fintype, w445233, ← hφ, w968919, RingHom.comp_id, q, ← key]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have q' : σ.toRingHom (algebraMap k K c) = algebraMap k _ c := (σ.restrictScalars k).commutes c
    rw [w968919, RingHom.comp_id, q']⟩
  have a := w015032 k K fg ι ac ne τ y tb
  have := (a.2 _ 0 δ (a.1 _ (w586492 c))).1 _ w685942
  rwa [zero_add, ← E, ← s] at this

end w258468.w987873
