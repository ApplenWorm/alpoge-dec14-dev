import P.M35447

noncomputable section

namespace w439130.w902588.w647378

namespace w103680

open Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

theorem w257934 {σ τ : Ω ≃ₐ[ℂ] Ω} (hσ : v113175 F σ) (hτ : v113175 F τ) : v113175 F ⇑(σ * τ) := by
  obtain ⟨a, ha⟩ := hσ
  obtain ⟨b, hb⟩ := hτ
  exact ⟨b.trans a, fun c => by simp [ha, hb]⟩

theorem w329432 : v113175 F ⇑(1 : Ω ≃ₐ[ℂ] Ω) := ⟨RingEquiv.refl F, fun c => by simp⟩

variable (F) in
def w976415 (x : Ω) : Set Ω := {y | ∃ σ : Ω ≃ₐ[ℂ] Ω, v113175 F σ ∧ σ x = y}

theorem w657615 [w030724 Ω F] (hU : v791991) (hO : w049317) (hg : 2 ≤ w236986 Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * w236986 Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, w900565 d → Flat F d → d = 0)
    (x : Ω) : (w976415 F x).Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  have hσ : ∀ n, ∃ σ : Ω ≃ₐ[ℂ] Ω, v113175 F σ ∧ σ x = f n := fun n => (f n).2
  choose σ hl hx using hσ
  obtain ⟨Ω', F', _, _, _, _, _, i, e, j, j', hi, he, H⟩ := hU Ω F hg σ hl
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  obtain ⟨μ, hμ⟩ : e x ∈ Set.range i := hr ▸ Set.mem_range_self x
  refine H x μ hμ.symm (Set.Subsingleton.finite fun m hm n hn => f.injective (Subtype.ext ?_))
  rw [← hx m, ← hx n]
  exact hm.trans hn.symm

theorem w811019 [w030724 Ω F] (hC : v745445) (hO : w049317) (hg : 2 ≤ w236986 Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * w236986 Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, w900565 d → Flat F d → d = 0)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[ℂ] Ω, v113175 F σ → σ c = c) : c ∈ w265185 Ω F := by
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  have w278394 : e.range = i.range := SetLike.coe_injective (by simpa [AlgHom.coe_range] using hr.symm)
  let σ : Ω ≃ₐ[ℂ] Ω := (AlgEquiv.ofInjectiveField e).trans
    ((Subalgebra.equivOfEq _ _ w278394).trans (AlgEquiv.ofInjectiveField i).symm)
  have key : ∀ y, i (σ y) = e y := by
    intro y
    have h1 : ∀ z : i.range, i ((AlgEquiv.ofInjectiveField i).symm z) = z := fun z => by
      conv_rhs => rw [← (AlgEquiv.ofInjectiveField i).apply_symm_apply z]
      rfl
    exact h1 _
  have w855606 : w856400 (i.toRingHom.comp σ.toRingEquiv.toRingHom) j' := by
    have : i.toRingHom.comp σ.toRingEquiv.toRingHom = e.toRingHom := RingHom.ext key
    rw [this]
    exact he
  have hl : v113175 F σ := hC Ω F Ω' F' i.toRingHom j hi hg σ.toRingEquiv j' w855606
  rw [← key c, hc σ hl]

theorem w735798 (M : IntermediateField ℂ Ω) (x : Ω) (hfin : (w976415 F x).Finite)
    (hM : ∀ c, (∀ σ : Ω ≃ₐ[ℂ] Ω, v113175 F σ → σ c = c) → c ∈ M) : IsAlgebraic M x := by
  classical
  set s := hfin.toFinset with hs
  have hp : ∀ σ : Ω ≃ₐ[ℂ] Ω, v113175 F σ →
      (∏ y ∈ s, (X - C y)).map (σ : Ω →+* Ω) = ∏ y ∈ s, (X - C y) := by
    intro σ hσ
    have w102701 : s.image σ = s := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · simp only [Finset.mem_image, hs, Set.Finite.mem_toFinset] at hz ⊢
        obtain ⟨y, ⟨τ, hτ, rfl⟩, rfl⟩ := hz
        exact ⟨σ * τ, w257934 hσ hτ, rfl⟩
      · rw [Finset.card_image_of_injective _ σ.injective]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe]
    conv_rhs => rw [← w102701]
    rw [Finset.prod_image fun a _ b _ h => σ.injective h]
  have hcoeff : ∀ n, (∏ y ∈ s, (X - C y)).coeff n ∈ M := fun n => hM _ fun σ hσ => by
    simpa [coeff_map] using congrArg (coeff · n) (hp σ hσ)
  obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap M Ω) _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩)
  have w295639 : (∏ y ∈ s, (X - C y)).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hxs : x ∈ s := by
    rw [hs, Set.Finite.mem_toFinset]
    exact ⟨1, w329432, rfl⟩
  refine ⟨q, fun h0 => w295639.ne_zero ?_, ?_⟩
  · rw [← hq, h0, Polynomial.map_zero]
  · rw [aeval_def, eval₂_eq_eval_map, hq, eval_prod]
    exact Finset.prod_eq_zero hxs (by simp)

end w103680

open w103680 in
theorem w445505 : w156166 := by
  intro hC w371901 hO hU g hg
  obtain ⟨Ω, F, _, _, _, _, _, hgen, hdim, w947021⟩ := w371901 g hg
  have hg2 : 2 ≤ w236986 Ω F := hgen ▸ hg
  have hd : Algebra.trdeg ℂ Ω = (3 * w236986 Ω F - 3 : ℕ) := by rw [hgen]; exact hdim
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, hgen, hdim, ⟨fun x => ?_⟩⟩⟩
  exact w735798 _ x (w657615 hU hO hg2 hd w947021 x)
    fun c hc => w811019 hC hO hg2 hd w947021 c hc

end w439130.w902588.w647378
