import P.M20449

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace w675311.w776185

namespace w044419
variable {n : ℕ} {Z₀ Z Y₀ Y : w990568 n}

def up (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (w870404 : w289150 n Y₀.M) (c₀ : w289150 n Z₀.M) (c : w289150 n Z.M) : w289150 n Y.M :=
  Ψ.symm.toOpenPartialHomeomorph.trans (w870404.trans (c₀.symm.trans (Φ.toOpenPartialHomeomorph.trans c)))

theorem w299049 (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (w870404 : w289150 n Y₀.M) (c₀ : w289150 n Z₀.M) (c : w289150 n Z.M) (y : Y.M) :
    up Φ Ψ w870404 c₀ c y = c (Φ (c₀.symm (w870404 (Ψ.symm y)))) := rfl

theorem w418313 (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (w870404 : w289150 n Y₀.M) (c₀ : w289150 n Z₀.M) (c : w289150 n Z.M) (y : Y.M) :
    y ∈ (up Φ Ψ w870404 c₀ c).source ↔ Ψ.symm y ∈ w870404.source ∧ w870404 (Ψ.symm y) ∈ c₀.target ∧
      Φ (c₀.symm (w870404 (Ψ.symm y))) ∈ c.source :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨trivial, h.1, h.2.1, trivial, h.2.2⟩⟩

theorem w204390 {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} {w870404 : w289150 n Y₀.M} {c₀ : w289150 n Z₀.M} (c : w289150 n Z.M)
    {π₀ : Y₀.M → Z₀.M} {π : Y.M → Z.M} (h₀ : w938593 π₀ w870404 c₀) (h : ∀ y, π (Ψ y) = Φ (π₀ y)) : w938593 π (up Φ Ψ w870404 c₀ c) c := by
  intro y hy
  obtain ⟨h1, -, h3⟩ := (w418313 Φ Ψ w870404 c₀ c y).1 hy
  have e : Φ (c₀.symm (w870404 (Ψ.symm y))) = π y := by
    rw [(h₀ _ h1).2, c₀.left_inv (h₀ _ h1).1, ← h, Ψ.apply_symm_apply]
  rw [w299049, e]
  exact ⟨e ▸ h3, rfl⟩

end w044419

theorem w195226 : v285448 → w875126 → w717908 → w379531 := by
  intro _ w187560 w392929 n Z₀ B _ _ _ O Z Φ μ hm
  refine ⟨fun O' h w494166 => ⟨w494166, fun x s hs => ?_, fun t => hm.cls _, fun _ w976298 => absurd w976298 (Set.notMem_empty _)⟩, ?_⟩
  · obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc x s (h hs)
    obtain ⟨γ, hγ, hγ'⟩ := L.metric
    exact ⟨D ∩ Prod.snd ⁻¹' O', c₀, fun t => c ⟨t.1, h t.2⟩, φ,
      ⟨L.isOpen.inter (w494166.preimage continuous_snd), fun q hq => ⟨(L.sub hq.1).1, hq.2⟩, L.w069869, fun t => L.w499379 _,
        L.smooth.mono Set.inter_subset_left, fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1,
        fun t y hq => L.eq ⟨t.1, h t.2⟩ y hq.1,
        ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => hγ' ⟨t.1, h t.2⟩ y hq.1⟩,
        fun t y v hq => L.w219778 ⟨t.1, h t.2⟩ y v hq.1, fun _ w976298 => absurd w976298 (Set.notMem_empty _)⟩, hx, hD, hs⟩
  intro a Γ₀ Y₀ π₀ Ω₀ Γ Y π Ω Ψ w165661 w511153 hΨ
  refine ⟨hm.isOpen, fun y₀ s hs => ?_,
    fun t => (w392929 n a (Z t) (Γ t) (Y t) (π t) (Ω t) (w511153 t t.2) Z₀ Γ₀ Y₀ π₀ Ω₀ (Φ t) (Ψ t) w165661 (hΨ t)).2.1 (hm.cls t),
    fun _ w976298 => absurd w976298 (Set.notMem_empty _)⟩
  obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc (π₀ y₀) s hs
  obtain ⟨γ, hγ, hγ'⟩ := L.metric
  have l₀ := w187560 n a Z₀ Γ₀ Y₀ π₀ Ω₀ w165661
  obtain ⟨w870404, hy₀, u₀⟩ := l₀.2.2.1 c₀ y₀ hx
  have l := fun t : O => (w187560 n a (Z t) (Γ t) (Y t) (π t) (Ω t) (w511153 t t.2)).2.2.2.1 _ _ (w044419.w204390 (c t) u₀ (hΨ t))
  have eq : ∀ (t : O) y, (y, t.1) ∈ D ∩ Prod.fst ⁻¹' w870404.target →
      Ψ t (w870404.symm y) ∈ (w044419.up (Φ t) (Ψ t) w870404 c₀ (c t)).source ∧
        w044419.up (Φ t) (Ψ t) w870404 c₀ (c t) (Ψ t (w870404.symm y)) = φ (y, t) := by
    intro t y hq
    have hy : y ∈ w870404.target := hq.2
    rw [w044419.w418313, w044419.w299049, (Ψ t).symm_apply_apply, w870404.right_inv hy]
    exact ⟨⟨w870404.map_target hy, (L.sub hq.1).1, (L.eq t y hq.1).1⟩, (L.eq t y hq.1).2⟩
  have tg := fun (t : O) y (hq : (y, t.1) ∈ D ∩ Prod.fst ⁻¹' w870404.target) => (l t).2.1 (φ (y, t))
    ((eq t y hq).2 ▸ (w044419.up (Φ t) (Ψ t) w870404 c₀ (c t)).map_source (eq t y hq).1)
  refine ⟨D ∩ Prod.fst ⁻¹' w870404.target, w870404, fun t => w044419.up (Φ t) (Ψ t) w870404 c₀ (c t), φ,
    ⟨L.isOpen.inter (w870404.open_target.preimage continuous_fst), fun q hq => ⟨hq.2, (L.sub hq.1).2⟩,
      (l₀.2.2.2.1 _ _ u₀).1 L.w069869, fun t => (l t).1 (L.w499379 t), L.smooth.mono Set.inter_subset_left,
      fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1, eq, ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => ?_⟩,
      fun t y v hq => ?_, fun _ w976298 => absurd w976298 (Set.notMem_empty _)⟩, hy₀, (u₀ y₀ hy₀).2 ▸ hD, w870404.map_source hy₀⟩
  · obtain ⟨-, h1, h2, -⟩ := tg t y hq
    rw [← hγ' t y hq.1]
    unfold w646849
    rw [h2, (w511153 t t.2).g, h1]
  · obtain ⟨-, h1, h2, h3⟩ := tg t y hq
    obtain ⟨X, hX, hX'⟩ := L.w219778 t y v hq.1
    refine ⟨X, ?_, hX'⟩
    rw [hX]
    unfold w225892
    rw [h2, h3, Function.comp_apply, h1]

end w675311.w776185
