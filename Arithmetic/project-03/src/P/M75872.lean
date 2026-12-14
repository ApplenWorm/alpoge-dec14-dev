import P.M95027
import P.M76969

namespace w595962

open w242173.K Matrix Complex w439130.w611278 Module MvPolynomial IntermediateField

open private w438013 from P.M68857

variable {g M : ℕ}

theorem w386533 (hM : 0 < M) (h₄ : 4 ∣ M) : w837310 g M hM (w356859 g M) := by
  intro Ω w976298 L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a top free
  obtain ⟨t, ht⟩ : ∃ t, t = ((g + 1) * M ^ 2) ^ g := ⟨_, rfl⟩
  have hk : (g + 1) * t ≠ 0 := by rw [ht]; positivity
  obtain ⟨L', _, _, _, z, rfl, rfl, d⟩ := w321669 hM.ne' h₄ hk Ω w976298 L i y hy
  have := w724911 (M := M) z.i w976298
  obtain ⟨K', _, _, π, ker⟩ := w438013 (L := L') (w798904 L' z.i z.Ω M)
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := .of_algebraMap_eq' rfl
  let o : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨φ, hφ⟩ := w361009 ρ ((π.restrictScalars L).comp (mapAlgHom (Algebra.ofId L L')))
    (hρ.trans (Ideal.ext fun G => by
      rw [RingHom.mem_ker (f := AlgHom.comp _ _), AlgHom.comp_apply, AlgHom.restrictScalars_apply, ker,
        w798904, w798904, RingHom.mem_ker, RingHom.mem_ker, coe_eval₂Hom, coe_eval₂Hom,
        mapAlgHom_apply, eval₂_map]
      rfl)) o
  have ρ₀ : ρ (X o) ≠ 0 := fun e => w775759 _ w976298 o (hρ.le e)
  have π₀ : π (X o) ≠ 0 := mt (ker _).1 (w775759 _ w976298 o)
  let _ : Algebra (w508860 hM ρ) K' := φ.toAlgebra
  have : IsScalarTower L (w508860 hM ρ) K' := .of_algebraMap_eq fun c => (φ.commutes c).symm
  refine (w045961 (L := L) (L' := L') (K' := K') (t := t) (o := o)
    (x := fun c => (⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩ : w508860 hM ρ)) ?_ (Subtype.ext (div_self ρ₀)) ?_
    L'' K'' (u := fun j => w587932 hM ρ (a j)) (fun _ => rfl) top free).imp_right fun h => h.trans ?_
  · refine lift_injective _ ?_
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  · obtain ⟨κ, s, hs, span, ind⟩ := exists_linearIndependent' L' fun f : Fin ((g + 1) * t) → w935068 g M =>
      ∏ j, algebraMap (w508860 hM ρ) K' ⟨_, subset_adjoin _ _ ⟨f j, rfl⟩⟩
    let _ := Fintype.ofInjective s hs
    rw [← span, finrank_span_eq_card ind]
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (Nat.pow_lt_pow_left t.lt_succ_self g.succ_ne_zero)
    obtain ⟨c, c₀, hc⟩ := w323563 z hM.ne' (even_iff_two_dvd.2 (.trans (by decide) h₄)) hk
      (G := fun b => ∏ j, X (s b j)) (fun b => by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X L' (s b j))
      (h.trans_eq' (by rw [mul_right_comm, mul_pow, ← ht, pow_succ']))
    refine c₀ (funext (Fintype.linearIndependent_iff.1 ind c ?_))
    have e := congrArg (· / π (X o) ^ ((g + 1) * t)) ((ker _).2 hc)
    simp only [map_sum, map_smul, map_prod, zero_div, Finset.sum_div, smul_div_assoc] at e
    refine .trans (Finset.sum_congr rfl fun b _ => congrArg _ ?_) e
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => (hφ _).trans (by simp)
  · rw [w356859, ← ht, show Fintype.card (w935068 g M) = M ^ (2 * g) by simp [two_mul, pow_add]]
    exact Nat.mul_le_mul_right _ d

theorem w263053 : Computable₂ w356859 := by
  have level : Computable fun x : ℕ × ℕ => w495217 x.1 x.2 := by
    unfold w495217
    fun_prop
  have base : Computable fun x : ℕ × ℕ => ((x.1 + 1) * x.2 ^ 2) ^ x.1 := by fun_prop
  have card : Computable fun x : ℕ × ℕ => x.2 ^ (2 * x.1) := by fun_prop
  have index := Computable.fst.pair (w823596.w686899.mul Computable.snd (w823596.w686899.mul (w823596.w686899.v639272 Computable.fst) base))
  have power := w823596.w686899.pow base card
  have product := w823596.w686899.mul (w823596.w686899.comp level index) power
  exact product

end w595962
