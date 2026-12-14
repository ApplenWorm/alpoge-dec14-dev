module
public import P.M75388
public import P.M28587

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w398124.v789796 {M : ℕ} (Γ Γ' : w398124 g M) : w398124 g M :=
  have hact : ∀ τ, w137641 τ → w137641 (Γ'.act τ) := fun τ hτ => by
    obtain ⟨y, hy, -⟩ := w959643 hτ 1
    rw [← hy, ← Γ'.w987717 y]
    exact Γ'.mapsTo y.2
  { map := Γ.map ∘ Γ'.map
    contDiffOn := Γ.contDiffOn.comp Γ'.contDiffOn Γ'.mapsTo
    mapsTo := Γ.mapsTo.comp Γ'.mapsTo
    surjOn := Γ.surjOn.comp Γ'.surjOn
    act := Γ.act ∘ Γ'.act
    factor τ := Γ'.factor τ * Γ.factor (Γ'.act τ)
    w987717 := fun x => by
      rw [Function.comp_apply, Γ.w987717 ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.w987717 x,
        Function.comp_apply]
    map_none := fun x => by
      have h := Γ.map_none ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩
      dsimp only at h
      rw [Function.comp_apply, h, Γ'.map_none x, Γ'.w987717 x, mul_assoc]
    w340695 := fun τ hτ => mul_ne_zero (Γ'.w340695 τ hτ) (Γ.w340695 _ (hact τ hτ))
    perm := Γ'.perm.trans Γ.perm
    w132652 := Γ'.w132652.trans Γ.w132652
    exponent a := Γ'.exponent a + Γ.exponent (Γ'.perm a)
    w118836 := Γ'.w118836 + Γ.w118836
    w270132 := Γ'.w270132 + Γ.w270132
    w261735 := fun a s h => Γ.w261735 _ _ (Γ'.w261735 a s h)
    w610866 := fun a b h => Γ.w610866 _ _ (Γ'.w610866 a b h)
    w334906 := fun τ hτ a => by
      rw [Γ'.w334906 τ hτ a, Γ.w334906 _ (hact τ hτ), Equiv.trans_apply,
        Function.comp_apply, pow_add]
      ring
    w944563 := fun τ hτ E => by
      rw [Γ'.w944563 τ hτ E, Γ.w944563 _ (hact τ hτ), Function.comp_apply,
        Finset.sum_add_distrib]
      have hp : Γ.perm ∘ Γ'.perm ∘ E = (Γ'.perm.trans Γ.perm) ∘ E := rfl
      have hs : ∑ i, Γ.exponent ((Γ'.perm ∘ E) i) = ∑ i, Γ.exponent (Γ'.perm (E i)) := rfl
      rw [hp, hs, pow_add, pow_add, pow_add, mul_pow]
      ring
    w775861 := fun x => by
      have h := fderiv_comp x.1
        ((Γ.contDiffOn.contDiffAt ((w144373 g).isOpen.mem_nhds (Γ'.mapsTo x.2))).differentiableAt (by simp))
        ((Γ'.contDiffOn.contDiffAt ((w144373 g).isOpen.mem_nhds x.2)).differentiableAt (by simp))
      rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Γ'.w775861 x,
        Γ.w775861 ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.w987717 x, pow_add, mul_pow]
      ring }

theorem w398124.w984969 {M : ℕ} (Γ Γ' : w398124 g M) (F : w034115 g) :
    (Γ.v789796 Γ').v576004 F = Γ'.v576004 (Γ.v576004 F) :=
  rfl

private theorem w656826 (M : ℕ) : w794249 M ≠ 0 := exp_ne_zero _

theorem w398124.w811714 {M : ℕ} (Γ : w398124 g M) : Function.Injective Γ.v576004 := by
  refine (injective_iff_map_eq_zero Γ.v576004).2 fun G hG => ?_
  obtain ⟨t, ht⟩ := w208607 (g := g)
  let x : w144373 g := ⟨fun o => o.elim 0 t, ht⟩
  have hd : (fderiv ℂ Γ.map x.1).det ≠ 0 := by
    change LinearMap.det (fderiv ℂ Γ.map x.1 : (w594081 g → ℂ) →ₗ[ℂ] w594081 g → ℂ) ≠ 0
    rw [Γ.w775861 x]
    exact mul_ne_zero (pow_ne_zero _ (w656826 M)) (pow_ne_zero _ (Γ.w340695 _ x.2))
  have hs : HasStrictFDerivAt Γ.map
      ((fderiv ℂ Γ.map x.1).toContinuousLinearEquivOfDetNeZero hd : _ →L[ℂ] _) x.1 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (Γ.contDiffOn.contDiffAt ((w144373 g).isOpen.mem_nhds x.2)).hasStrictFDerivAt (by simp)
  have hn := hs.map_nhds_eq_of_equiv
  have hz : ∀ᶠ y in nhds x.1, w999892.v973109 G (Γ.map y) = 0 := by
    filter_upwards [(w144373 g).isOpen.mem_nhds x.2] with y hy
    rw [w999892.w748008 G ⟨Γ.map y, Γ.mapsTo hy⟩]
    exact congrArg (fun H : w034115 g => H.1 ⟨y, hy⟩) hG
  have hz' : ∀ᶠ z in nhds (Γ.map x.1), w999892.v973109 G z = 0 := by
    rw [← hn]
    exact hz
  refine w999892.w522625
    (fun y hy z hz a b ha hb hab => w947913 hy hz ha hb hab) G ⟨Γ.map x.1, Γ.mapsTo x.2⟩ ?_
  rw [nhds_subtype_eq_comap, Filter.eventually_comap]
  filter_upwards [hz'] with z hz y hy
  rw [← w999892.w748008 G y, hy]
  exact hz

theorem w398124.w596450 {M d : ℕ} (Γ : w398124 g M) {F : w034115 g}
    (hF : w912376 d F) : w912376 d (Γ.v576004 F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => Γ.factor τ ^ d * f (Γ.act τ), fun x => ?_⟩
  change F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ = _
  have h := hf ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  dsimp only at h
  rw [h, Γ.map_none x, Γ.w987717 x, mul_pow, mul_assoc]

theorem w398124.w145867 {M : ℕ} (Γ : w398124 g M) (x : w144373 g) :
    ‖fun a => (w252331 M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ = ‖fun a => (w252331 M a).1 x‖ := by
  have hr : ‖w794249 M‖ = 1 := by
    have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [w794249, h, norm_exp_ofReal_mul_I]
  have he : ∀ a, ‖(w252331 M a).1 x‖ =
      ‖(w252331 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ := fun a => by
    have h := congrArg (fun H : w034115 g => H.1 x) (Γ.w327721 a)
    change (w252331 M a).1 x =
      w794249 M ^ Γ.exponent a * (w252331 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
    rw [h, norm_mul, norm_pow, hr, one_pow, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
  · have hb := he (Γ.perm.symm b)
    rw [Equiv.apply_symm_apply] at hb
    rw [← hb]
    exact norm_le_pi_norm (fun a => (w252331 M a).1 x) _
  · rw [he a]
    exact norm_le_pi_norm (fun a => (w252331 M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩) _

end w439130.w611278
