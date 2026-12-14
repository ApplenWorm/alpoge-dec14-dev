import P.M18148
import P.M04660
set_option autoImplicit false
set_option linter.style.haveILetI false

open MvPolynomial w675311.w931614 in
theorem w675311.w148341 : v119115 → w005902 → v722125 → w905897 → w206093 → w115693 := by
  intro o u w609940 w312974 up s N n d a b p E _ _ τ δ₀ F a0 w277002 _ w281695 w457948 R _ _ l S x D pt w656176 r ψ w448229
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap w340002 E).injective
  obtain ⟨s₁, w731930⟩ := w312974 E R r ψ w656176 w448229
  refine ⟨s₁ + 4, fun L _ _ _ _ ι w857491 w => by_contra fun h => ?_⟩
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap w340002 L).injective
  letI : Algebra w340002 R := ((algebraMap E R).comp (algebraMap w340002 E)).toAlgebra
  haveI : IsScalarTower w340002 E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w575353 := w448229.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (u.w190975 w340002 E R pt.frame.fg w656176 r ψ w448229 (Fin (s₁ + 4)) L ι w857491).2.2 (by simp) e
  obtain ⟨Ω, _, _, j, hj, t⟩ := v456095 (K := w803620.Φ w340002 ψ ι) h
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨g, w586492, hg⟩ := v152324 (algebraMap L Ω) j M0
  obtain ⟨R', _, _, i', j', li, w526082⟩ := w731930 L Ω _ ι (algebraMap L Ω) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ w575353)) w857491 w586492 fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj ⟨_, m a⟩) q
  have hom := ((o.w553143 s N d).2 E F w281695.w248965).1
  have tm : ∀ φ : E →+* Ω, w910061 φ (w553143 d F) = w553143 d (map φ F) := fun φ => by
    obtain ⟨ε, -, hε⟩ := (o.w553143 s N d).1
    refine funext fun β => MvPolynomial.ext _ _ fun α => ?_
    rw [hε, w910061, coeff_map, coeff_map, hε]
  obtain ⟨D1, p1⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ i' w656176 li
  obtain ⟨D2, p2⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ j' w656176 w526082
  rw [tm] at p1 p2
  obtain ⟨δ, hδ⟩ := (o.w643805 L Ω).2.1 1 (fun _ => j (algebraMap E L w)) (algebraicIndependent_unique_type_iff.2 t)
  have w685942 : ∀ (φ : E →+* Ω) α, (w814801 (δ 0) (map φ F)).coeff α = δ 0 (φ (F.coeff α)) := fun φ α => by
    obtain ⟨-, -, -, -, -, -, -, -, -, m⟩ := o.w547636 s N Ω (map φ F)
    rw [(m L (δ 0)).1, coeff_map]
  obtain ⟨Y, hY⟩ := w609940 s N n d a b L Ω R' _ _ l l S S _ _ D1 D2 (δ 0) a0 w277002 (((o.w149801 s N n d a b E F).2 Ω _).2 w281695)
    (((o.w149801 s N n d a b E F).2 Ω _).2 w281695) p1 p2 (MvPolynomial.ext _ _ fun α => (w685942 _ α).trans ((δ 0).map_algebraMap _))
  letI : Algebra E Ω := (j.comp (algebraMap E L)).toAlgebra
  refine one_ne_zero ((hδ 0 0).symm.trans ((Module.forall_dual_apply_eq_zero_iff E _).1 fun f => ?_))
  obtain ⟨D', hD⟩ := v105279 (k := w340002) (E := E) (δ 0) (fun c => by
    show δ 0 (j (algebraMap E L (algebraMap w340002 E c))) = 0
    rw [← IsScalarTower.algebraMap_apply, show j (algebraMap w340002 L c) = algebraMap L Ω (algebraMap w340002 L c) from hj ⟨_, (w803620.Φ w340002 ψ ι).algebraMap_mem c⟩,
      Derivation.map_algebraMap]) f
  have z := w457948 D' (Y.map f) (MvPolynomial.ext _ _ fun α => by
    obtain ⟨-, -, -, -, -, m1, w066881, -, -, w894543⟩ := o.w547636 s N E F
    obtain ⟨-, -, -, -, -, -, w258653, -⟩ := o.w547636 s N Ω (map (j.comp (algebraMap E L)) F)
    have c := w685942 (j.comp (algebraMap E L)) α
    rw [hY, w258653 Y (fun _ => α) (l, l), (m1 Ω _).2.2.1] at c
    rw [(w894543 w340002 D').1, w066881 (Y.map f) (fun _ => α) (l, l), hD]
    refine (congrArg f c.symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul f _ (Y q.1 q.2))
  exact (hD w).symm.trans (by rw [z]; rfl)
