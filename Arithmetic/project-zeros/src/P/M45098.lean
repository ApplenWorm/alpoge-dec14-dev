import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M98769
import P.M98714
import P.M57215
import P.M49829
import P.M85534
import P.M00474

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField NumberField.InfinitePlace w413431

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem w593794 (σ : Gal(M/K)) (x : Mˣ) :
    ((w552129 K M σ x : Mˣ) : M) = σ (x : M) := rfl

private noncomputable def w647552 (w : InfinitePlace M) : InfinitePlace M :=
  (Quotient.mk (MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w).out

private theorem w630067 (w : InfinitePlace M) :
    ∃ g : Gal(M/K), g • w647552 (K := K) w = w := by
  have h := Quotient.mk_out (s := MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  simp only [w647552, ← hg, inv_smul_smul]

private theorem w343977 (σ : Gal(M/K)) (w : InfinitePlace M) :
    w647552 (K := K) (σ • w) = w647552 (K := K) w := by
  unfold w647552
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit w σ))

private noncomputable def w334975 (w : InfinitePlace M) : Gal(M/K) :=
  (w630067 (K := K) w).choose

private theorem w089568 (w : InfinitePlace M) : w334975 (K := K) w • w647552 (K := K) w = w :=
  (w630067 (K := K) w).choose_spec

private noncomputable def w617481 (v : InfinitePlace M) : Mˣ :=
  Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M) (w444040 (K := K) v).choose

private theorem w252888 (v w : InfinitePlace M) (h : w ≠ v) :
    Real.log (w ((w617481 (K := K) v : Mˣ) : M)) < 0 :=
  (w444040 (K := K) v).choose_spec.1 w h

private theorem w278797 (v : InfinitePlace M) (g : Gal(M/K)) (h : g • v = v) :
    g ((w617481 (K := K) v : Mˣ) : M) = (w617481 (K := K) v : Mˣ) :=
  (w444040 (K := K) v).choose_spec.2 g h

private noncomputable def v874003 (w : InfinitePlace M) : Mˣ :=
  w552129 K M (w334975 (K := K) w) (w617481 (K := K) (w647552 (K := K) w))

private theorem w157156 (w : InfinitePlace M) : v874003 (K := K) w ∈ w535017 M :=
  w758583 _ _ ⟨_, rfl⟩

private theorem w090123 (w : InfinitePlace M) (g : Gal(M/K)) (hg : g • w647552 (K := K) w = w) :
    v874003 (K := K) w = w552129 K M g (w617481 (K := K) (w647552 (K := K) w)) := by
  apply Units.ext
  rw [v874003, w593794, w593794]
  have hfix : (g⁻¹ * w334975 (K := K) w) • w647552 (K := K) w = w647552 (K := K) w := by
    rw [mul_smul, w089568, inv_smul_eq_iff]
    exact hg.symm
  have h1 := congrArg g (w278797 (K := K) _ _ hfix)
  rw [AlgEquiv.mul_apply] at h1
  simpa [AlgEquiv.aut_inv] using h1

private theorem w235120 (σ : Gal(M/K)) (w : InfinitePlace M) :
    w552129 K M σ (v874003 (K := K) w) = v874003 (K := K) (σ • w) := by
  rw [w090123 (σ • w) (σ * w334975 (K := K) w) (by rw [w343977, mul_smul, w089568]), w343977]
  apply Units.ext
  rw [v874003, w593794, w593794, w593794, AlgEquiv.mul_apply]

private theorem w506891 (w w' : InfinitePlace M) (h : w' ≠ w) :
    Real.log (w' ((v874003 (K := K) w : Mˣ) : M)) < 0 := by
  have w713276 : (w334975 (K := K) w)⁻¹ • w' ≠ w647552 (K := K) w := by
    intro h'
    apply h
    rw [← w089568 (K := K) w, ← h', smul_inv_smul]
  have := w252888 (K := K) (w647552 (K := K) w) _ w713276
  rw [InfinitePlace.smul_apply] at this
  simpa [v874003, w593794, AlgEquiv.aut_inv] using this

private noncomputable def w994564 (f : InfinitePlace M → ℤ) : Mˣ := ∏ w, v874003 (K := K) w ^ f w

private theorem w084685 (f : InfinitePlace M → ℤ) : w994564 (K := K) f ∈ w535017 M :=
  Subgroup.prod_mem _ fun w _ => zpow_mem (w157156 w) _

private noncomputable def w447192 : w258399 (InfinitePlace M) →+ Additive (w535017 M) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul ⟨w994564 (K := K) (f : InfinitePlace M → ℤ), w084685 (K := K) _⟩) (by
    intro f g
    apply Additive.toMul.injective
    apply Subtype.ext
    change w994564 (K := K) ((f : InfinitePlace M → ℤ) + (g : InfinitePlace M → ℤ)) =
      w994564 (K := K) (f : InfinitePlace M → ℤ) * w994564 (K := K) (g : InfinitePlace M → ℤ)
    simp only [w994564, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])

private theorem w143302 (f : w258399 (InfinitePlace M)) :
    ((Additive.toMul (w447192 (K := K) f) : w535017 M) : Mˣ) = w994564 (K := K) (f : InfinitePlace M → ℤ) := rfl

private theorem w452845 (f : InfinitePlace M → ℤ) (w' : InfinitePlace M) :
    Real.log (w' ((w994564 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) =
      ∑ w, (f w : ℝ) * Real.log (w' ((v874003 (K := K) w : Mˣ) : M)) := by
  rw [w994564, Units.coe_prod, map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
  · intro w _
    exact (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'

theorem w828432 (σ : Gal(M/K)) :
    ∃ ψ : w258399 (InfinitePlace M) →+ Additive (w535017 M),
      (∀ f, ψ (w095299 (w177461 (w214599 K M σ)) (w258399 (InfinitePlace M))
          (w657929 _) f) =
        w749650 (w552129 K M σ) (w535017 M) (w758583 σ) (ψ f)) ∧
      ∀ f, IsOfFinAddOrder (ψ f) → f = 0 := by
  refine ⟨w447192 (K := K), ?_, ?_⟩
  · intro f
    apply Additive.toMul.injective
    apply Subtype.ext
    change w994564 (K := K) (fun w => (f : InfinitePlace M → ℤ) (w214599 K M σ w)) =
      w552129 K M σ (w994564 (K := K) (f : InfinitePlace M → ℤ))
    rw [w994564, w994564, map_prod]
    simp only [map_zpow, w235120]
    symm
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
    simp [w214599, MulAction.toPerm_apply]
  · intro f hfin
    have h1 : IsOfFinOrder (w994564 (K := K) (f : InfinitePlace M → ℤ)) := by
      have h0 : IsOfFinOrder (Additive.toMul (w447192 (K := K) f)) :=
        (isOfFinAddOrder_ofMul_iff (x := Additive.toMul (w447192 (K := K) f))).mp hfin
      exact (w535017 M).subtype.isOfFinOrder h0
    obtain ⟨n, hn, hxn⟩ := h1.exists_pow_eq_one
    have hw : ∀ w' : InfinitePlace M, Real.log (w' ((w994564 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) = 0 := by
      intro w'
      have hp : w' ((w994564 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg w' _) hn.ne').mp hp, Real.log_one]
    have hsum : ∑ w, (f : InfinitePlace M → ℤ) w = 0 := f.2
    have hx := w499182
      (fun w' w => (w'.mult : ℝ) * Real.log (w' ((v874003 (K := K) w : Mˣ) : M)))
      (fun w' w h => mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (w506891 w w' h))
      (fun w => by
        obtain ⟨v, w573381⟩ := w157156 (K := K) w
        rw [← w573381]
        exact NumberField.Units.sum_mult_mul_log v)
      (fun w => ((f : InfinitePlace M → ℤ) w : ℝ))
      (by exact_mod_cast hsum)
      (fun w' => by
        have h2 := w452845 (K := K) (f : InfinitePlace M → ℤ) w'
        rw [hw w'] at h2
        calc ∑ w, (w'.mult : ℝ) * Real.log (w' ((v874003 (K := K) w : Mˣ) : M)) *
              ((f : InfinitePlace M → ℤ) w : ℝ)
            = (w'.mult : ℝ) * ∑ w, ((f : InfinitePlace M → ℤ) w : ℝ) *
              Real.log (w' ((v874003 (K := K) w : Mˣ) : M)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = 0 := by rw [← h2, mul_zero])
    apply Subtype.ext
    funext w
    have := congrFun hx w
    simpa using this

end v502187

end w836705

end w507089

end v648205
