import P.M16209

namespace w439130.w902588.v581810

open Module
open scoped Classical

theorem w723207 : w835749 := by
  intro k A B ι _ _ _ Y n w982008 Γ π D e r q g
  have n1 := g.pos
  have hG : ∀ β (i : ℤ) f, i ≤ 0 → (∀ j : ℕ, -i ≤ j → Y.w455305 f (β, j) = 0) → Y.G β i f := fun β i f hi h l hl => by
    rw [← h (-l - 1).toNat (by omega), w911996.w612512, show w571971 (-l - 1).toNat = l by rw [w571971]; omega]
  let U : Submodule k (B × ℕ →₀ k) :=
    { carrier := {v | (∀ y : B × ℕ, y.1 ∉ w982008 → v y = 0) ∧ ∃ f ∈ Γ, ∀ y : B × ℕ, y.1 ∈ w982008 → Y.w455305 f y = v y}
      zero_mem' := ⟨fun _ _ => rfl, 0, zero_mem _, by simp⟩
      add_mem' := fun ⟨a, f, hf, b⟩ ⟨a', f', hf', b'⟩ => ⟨fun y h => by simp [a y h, a' y h], f + f', add_mem hf hf',
        fun y h => by simp [b y h, b' y h]⟩
      smul_mem' := fun c _ ⟨a, f, hf, b⟩ => ⟨fun y h => by simp [a y h], c • f, Γ.smul_mem c hf,
        fun y h => by simp [b y h]⟩ }
  have ex : ∀ y : B × ℕ, ∃ f, (∀ x ∈ D, y.1 = π x → f = e x y.2) ∧
      ((∀ j : ℕ, y.1 ∈ D.image π → Y.w455305 f - Finsupp.single y 1 ∈ U) ∧ (y.1 ∉ D.image π → f = 0)) := fun y => by
    by_cases c : y.1 ∈ D.image π
    · obtain ⟨x, hx, h⟩ := Finset.mem_image.1 c
      refine ⟨e x y.2, fun x' hx' h' => by rw [g.inj hx hx' (h.trans h')], fun _ _ => ⟨fun y' hy => ?_, _,
        (g.pole x hx y.2).1, fun y' hy => ?_⟩, fun h => absurd c h⟩
      · simp [w911996.w612512, (g.pole x hx y.2).2 _ hy, h, Finsupp.single_apply, Prod.ext_iff, eq_comm]
      · simp [Finsupp.single_eq_of_ne fun e : y' = y => g.off x hx (h ▸ e ▸ hy)]
    · exact ⟨0, fun x hx h => absurd (h ▸ Finset.mem_image_of_mem π hx) c, fun _ h => absurd h c, fun _ => rfl⟩
  choose ε w873955 w636152 w564829 using ex
  let σ : (B × ℕ →₀ k) →ₗ[k] A := Finsupp.linearCombination k ε
  have σ1 : ∀ v : B × ℕ →₀ k, (∀ y : B × ℕ, y.1 ∉ D.image π → v y = 0) → Y.w455305 (σ v) - v ∈ U := fun v w573381 => by
    rw [show Y.w455305 (σ v) - v = (Y.w455305 ∘ₗ σ - .id : End k _) (v.sum Finsupp.single) by simp, map_finsuppSum]
    refine U.sum_mem fun y hy => ?_
    simp only []
    rw [← Finsupp.smul_single_one, map_smul]
    exact U.smul_mem _ (by simpa [σ] using w636152 y 0 (by_contra fun c => Finsupp.mem_support_iff.1 hy (w573381 y c)))
  have w118748 : ∀ v ∈ U, σ v = 0 := fun v w573381 => Finset.sum_eq_zero fun y hy => by
    refine smul_eq_zero_of_right _ (w564829 y fun c => ?_)
    obtain ⟨x, hx, h⟩ := Finset.mem_image.1 c
    exact Finsupp.mem_support_iff.1 hy (w573381.1 y (h ▸ g.off x hx))
  obtain ⟨ρ, hρ⟩ := (U.mkQ ∘ₗ Y.w455305).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun v => by
    obtain ⟨v, rfl⟩ := U.mkQ_surjective v
    obtain ⟨f, hf⟩ := g.approx v
    refine ⟨f + σ (v - Y.w455305 f), (Submodule.Quotient.eq U).2 ?_⟩
    convert σ1 (v - Y.w455305 f) fun y hy => by simp [hf y hy] using 1
    rw [map_add]
    abel)
  have key : ∀ v, v - Y.w455305 (σ v + ρ (U.mkQ (v - Y.w455305 (σ v)))) ∈ U := fun v => by
    rw [map_add, ← sub_sub]
    exact (Submodule.Quotient.eq U).1 (LinearMap.congr_fun hρ _).symm
  refine ⟨σ + ρ ∘ₗ U.mkQ ∘ₗ (.id - Y.w455305 ∘ₗ σ), fun f => ?_, fun v y hy => ?_, fun x hx j => ?_, fun β hβ j hj => ?_⟩
  · obtain ⟨a, f', hf', b⟩ := key (Y.w455305 f)
    rw [← map_sub] at a b
    refine (g.span _).2 ⟨?_, fun β hβ => hG β 0 _ le_rfl fun j _ => a _ hβ⟩
    exact (Γ.sub_mem_iff_right hf').1 (g.low _ fun β hβ => hG β _ _ (by omega) fun j _ => by
      rw [map_sub, Finsupp.sub_apply, b _ hβ]; exact sub_self _)
  · obtain ⟨a, f', hf', b⟩ := key v
    have h1 : y.1 ∈ w982008 := by_contra fun c => Finsupp.mem_support_iff.1 hy (a y c)
    exact ⟨h1, not_le.1 fun c => Finsupp.mem_support_iff.1 hy
      ((b y h1).symm.trans (g.up _ hf' _ h1 _ (by rw [w571971]; omega)))⟩
  · have := (Submodule.Quotient.eq U).2 (w636152 (π x, j) 0 (Finset.mem_image_of_mem π hx))
    simp [σ, this, ← w873955 (π x, j) x hx rfl]
  · have : Finsupp.single (β, j) (1 : k) ∈ U := by
      obtain ⟨f, hf⟩ := g.approx (Finsupp.single (β, j) 1)
      have hf' : ∀ y : B × ℕ, y.1 ∈ w982008 → Y.w455305 f y = _ := fun y hy => hf y fun c => by
        obtain ⟨x, hx, h⟩ := Finset.mem_image.1 c
        exact g.off x hx (h ▸ hy)
      refine ⟨fun y hy => Finsupp.single_eq_of_ne fun e => hy (e ▸ hβ), f, g.low f fun β' h => hG _ _ _ (by omega)
        fun i hi => (hf' _ h).trans (Finsupp.single_eq_of_ne fun e => ?_), hf'⟩
      have := (Prod.mk.inj e).2
      omega
    simp [w118748 _ this, (Submodule.Quotient.mk_eq_zero U).2 this]

end w439130.w902588.v581810
