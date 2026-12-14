import P.M64158

set_option autoImplicit false
namespace v805736.w473844
open Matrix v805736.w693728 Set
open w810138 hiding v556251 w989219 v043199 dim w316019 w061664 w485932 w912452 w382262 w733592 w232148 w750543
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → w300491 g → w300491 g} {j : G → w300491 g → ℂ} {w : ℕ}

theorem v620471 (l1 : v804937) (d : w194980 𝔥 a j w) {τ : w300491 g} (h : τ ∈ v232593 𝔥) : w668408 𝔥 τ :=
  ⟨h.1, d.sp, h.2.elim fun Y u => (((l1 g).1 τ h.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩

theorem w278335 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} :
    v556251 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨T, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun τ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun u => c ⟨f, t hf, u, fun σ v => (e.subset v).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ u => u.1, Set.ext fun τ => ⟨fun u => ⟨h1 u, fun f v => v.2 τ u⟩,
    fun u => by_contra fun n => (h2 τ u.1 n).elim fun f v => v.2.1 (u.2 f ⟨v.1, v.2.2⟩)⟩⟩⟩

theorem w487337 (d : w194980 𝔥 a j w) (δ γ : G) {τ : w300491 g} (h : τ ∈ v232593 𝔥) : a (δ * γ) τ = a δ (a γ τ) :=
  (((d.mul τ h).2 γ).2 δ).1
theorem w222501 (d : w194980 𝔥 a j w) (γ : G) {τ : w300491 g} (h : τ ∈ v232593 𝔥) : a γ τ ∈ v232593 𝔥 := ((d.mul τ h).2 γ).1
theorem w570534 (d : w194980 𝔥 a j w) (γ : G) {τ : w300491 g} (h : τ ∈ v232593 𝔥) : a γ⁻¹ (a γ τ) = τ := by
  rw [← w487337 d _ _ h, inv_mul_cancel, (d.mul τ h).1]
theorem w642744 (d : w194980 𝔥 a j w) (γ : G) {τ : w300491 g} (h : τ ∈ v232593 𝔥) : a γ (a γ⁻¹ τ) = τ := by
  rw [← w487337 d _ _ h, mul_inv_cancel, (d.mul τ h).1]
theorem w722763 (d : w194980 𝔥 a j w) {Γ : Subgroup G} {W : Set (w300491 g)} (h : W ⊆ v232593 𝔥) :
    v609327 a Γ W = W ↔ ∀ γ ∈ Γ, ∀ τ ∈ W, a γ τ ∈ W :=
  ⟨fun e γ u τ v => e.subset ⟨γ, u, τ, v, rfl⟩, fun e => Subset.antisymm (fun _ ⟨γ, u, τ, v, x⟩ => x ▸ e γ u τ v)
    fun τ v => ⟨1, Γ.one_mem, τ, v, (d.mul τ (h v)).1.symm⟩⟩

theorem w131579 (l1 : v804937) (w811016 : w753698) (w303567 : F.w513889) : w372179 := by
  intro w744206 w013419 w035222 w225675 g 𝔥 G _ a j w G₀ M 𝒯 st Γ hΓ W
  classical
  have d := st.w996675
  refine ⟨fun h => ?_, fun ⟨h, hs⟩ => ?_⟩ <;> obtain ⟨h1, h2⟩ := w278335.1 h
  · refine ⟨w278335.2 ⟨h1, fun τ hτ n => ?_⟩, (w722763 d h1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, w207706⟩ := h2 τ hτ n
      obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := st.w441847
      obtain ⟨T, t1, t2⟩ := hB.w344779 τ hτ.1
      obtain ⟨e, b, e0, r⟩ := w013419 g 𝔥 G a j w G₀ M 𝒯 st f ⟨k, f1.holo, fun γ u => f1.inv γ (hΓ u), f1.w609506⟩ T t1
      obtain ⟨w962180, e1, -⟩ := (w811016 g τ).2.1 𝔥 (v620471 l1 d hτ)
      have c := w744206 g M 𝒯 st.w441847 𝔥 τ w962180 b _ (e1 ▸ r)
      rw [← e1] at c
      obtain ⟨f', u1, w780697, w991243⟩ := (w278335.1 c).2 τ hτ fun u => mul_ne_zero t2 (pow_ne_zero e f2) u.2
      exact ⟨f', u1, w780697, fun σ v => w991243 σ ⟨h1 v, mul_eq_zero_of_right _ ((pow_eq_zero_iff e0.ne').2 (w207706 σ v))⟩⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, w207706⟩ := h2 _ (w222501 d γ (h1 v)) n
      exact f2 ((f1.inv γ u τ (h1 v)).trans (mul_eq_zero_of_right _ (w207706 τ v)))
  refine w278335.2 ⟨h1, fun τ hτ n => ?_⟩
  obtain ⟨Λ, w379032, -, hΛ⟩ := w035222 g 𝔥 G a j w G₀ M 𝒯 st
  obtain ⟨s, hq⟩ : ∃ s : Finset Γ, ∀ γ : Γ, ∃ γ' ∈ s, (QuotientGroup.mk γ'.1⁻¹ : G ⧸ Λ) = QuotientGroup.mk γ.1⁻¹ :=
    ⟨(toFinite (univ : Set (G ⧸ Λ))).toFinset.image (Function.invFun fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)),
      fun γ => ⟨_, Finset.mem_image_of_mem _ ((Finite.mem_toFinset _).2 (mem_univ _)), Function.invFun_eq
        (f := fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)) ⟨γ, rfl⟩⟩⟩
  obtain ⟨h, u1, w780697, w991243⟩ := ((w303567 _ _ (v232593 𝔥) (w814753 M)).1 W h).2.2 (s.image fun γ => a γ.1 τ) fun σ v => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 v
    exact ⟨w222501 d _ hτ, fun u => n (w570534 d γ.1 hτ ▸ (w722763 d h1).1 hs _ (Γ.inv_mem γ.2) _ u)⟩
  obtain ⟨f, ⟨k, f1⟩, f2⟩ := hΛ h u1
  obtain ⟨f', v1, v2⟩ := (w225675 g 𝔥 G a j w d Λ f ⟨k, f1⟩).2 w379032 Γ
  refine ⟨f', v1, fun z => ?_, fun σ v => (v2 σ (h1 v)).2 ⟨1, Γ.one_mem, by
    rw [(d.mul σ (h1 v)).1]; exact (f2 σ (h1 v)).2 (w780697 σ v)⟩⟩
  obtain ⟨γ, x1, w838305⟩ := (v2 τ hτ).1 z
  obtain ⟨γ', w223984, y2⟩ := hq ⟨γ, x1⟩
  have := f1.inv _ (QuotientGroup.eq.1 y2) _ (w222501 d γ hτ)
  rw [w838305, mul_zero, ← w487337 d _ _ hτ, inv_inv, inv_mul_cancel_right] at this
  exact w991243 _ (Finset.mem_image_of_mem _ w223984) ((f2 _ (w222501 d _ hτ)).1 this)

end v805736.w473844
