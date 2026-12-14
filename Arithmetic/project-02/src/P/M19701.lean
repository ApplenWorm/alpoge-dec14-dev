import P.M75760

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

section

variable {F F' W W' : Type} [Field F] [Field F'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F' W']
  {V : ValuationSubring F} {V' : ValuationSubring F'} {S S' : Set W} {a a' c : F} {s w : W}

theorem w094216 (a : F) (h : s ∈ S) : a • s ∈ v657442 V a S := Submodule.subset_span ⟨s, h, rfl⟩

theorem w565906 {U : Submodule V W} (ha : a ≠ 0) (hc : c / a ∈ V) (h : a • s ∈ U) : c • s ∈ U := by
  have := w738408 hc h
  rwa [smul_smul, div_mul_cancel₀ _ ha] at this

theorem w807080 (ha : a ≠ 0) (hc : c / a ∈ V) (h : s ∈ S) : c • s ∈ v657442 V a S := w565906 ha hc (w094216 a h)

theorem w225901 {U : Submodule V W} (h : ∀ s ∈ S, a • s ∈ U) : v657442 V a S ≤ U :=
  Submodule.span_le.2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs

theorem w871686 (h : S ⊆ S') : v657442 V a S ≤ v657442 V a S' := w225901 fun _ hs => w094216 a (h hs)

theorem w409757 (ha : a' ≠ 0) (hc : a / a' ∈ V) : v657442 V a S ≤ v657442 V a' S := w225901 fun _ hs => w807080 ha hc hs

theorem w448381 : v657442 V 1 S = .span V S := by simp [v657442]

theorem w863005 : v657442 V a (insert s S) = v657442 V a {s} ⊔ v657442 V a S := by
  rw [v657442, v657442, v657442, ← Submodule.span_union, ← Set.image_union, Set.singleton_union]

theorem v797687 (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    {U : Submodule V' W'} (h : ∀ s ∈ S, T s ∈ U) (hw : w ∈ Submodule.span V S) : T w ∈ U := by
  induction hw using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul e x _ hx => exact (hT e x).symm ▸ w738408 (hV e e.2) hx

theorem w568194 [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, T s ∈ U)
    (hw : w ∈ Submodule.span V S) : T w ∈ U :=
  v797687 (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul h hw

theorem w940370 [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, a • T s ∈ U)
    (hw : w ∈ v657442 V a S) : T w ∈ U :=
  w568194 T (by rintro _ ⟨s, hs, rfl⟩; exact (T.map_smul a s).symm ▸ h s hs) hw

theorem w070911 {U : Submodule V W} (c : F) (h : ∀ s ∈ S, c • s ∈ U) (hw : w ∈ Submodule.span V S) : c • w ∈ U :=
  w568194 (c • (LinearMap.id : W →ₗ[F] W)) h hw

theorem w154163 {U : Submodule V W} (c : F) (h : ∀ s ∈ S, (c * a) • s ∈ U) (hw : w ∈ v657442 V a S) : c • w ∈ U :=
  w070911 c (by rintro _ ⟨s, hs, rfl⟩; exact (smul_smul c a s).symm ▸ h s hs) hw

theorem w873726 (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    (c : F') {S' : Set W'} (h : ∀ s ∈ S, T s ∈ S') (hw : w ∈ v657442 V a S) : c • T w ∈ v657442 V' (c * σ a) S' :=
  w154163 c (a := σ a) (fun _ hs => w094216 _ hs) <| v797687 σ hV T hT
    (by rintro _ ⟨s, hs, rfl⟩; exact (hT a s).symm ▸ w094216 _ (h s hs)) hw

end

theorem Loc.map {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] {ρ ρ' N : ℕ}
    {V : ValuationSubring F} {V' : ValuationSubring F'} {κ : Fin ρ → Ω} {κ' : Fin ρ' → Ω} {E G G' : Set (w467740 F ρ)}
    {E₁ H H' : Set (w467740 F' ρ')} {Λ : Set (F × F)} {Λ' : Set (F' × F')} {p l : w467740 F ρ} {u ξ z m : F}
    (h : Loc V N κ E G G' Λ p l u ξ z m) (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : w467740 F ρ →+ w467740 F' ρ')
    (hT : ∀ (a : F) w, T (a • w) = σ a • T w) (h2 : ∀ g, (T g).2 = σ g.2)
    (hκ : ∀ g, w687699 κ' (T g) = Prod.map σ σ (w687699 κ g)) (c : F') (hE : ∀ e ∈ E, T e ∈ E₁)
    (hΛ : ∀ ω ∈ Λ, Prod.map σ σ ω ∈ Λ') (hG : ∀ g ∈ H, g ∈ v657442 V' c (T '' G))
    (hG' : Submodule.span V' H' = v657442 V' c (T '' G')) :
    Loc V' N κ' E₁ H H' Λ' (T p) (T l) (c * σ u) (σ ξ) (σ z) (σ m) := by
  have pr : ∀ (c : F') (a : F) ω, ω ∈ v657442 V a Λ → c • Prod.map σ σ ω ∈ v657442 V' (c * σ a) Λ' := fun c a ω hω =>
    w873726 σ hV (σ.toAddMonoidHom.prodMap σ.toAddMonoidHom) (fun a w => by ext <;> simp) c hΛ hω
  have e : c * σ u * σ ξ = c * σ (u * ξ) := by rw [map_mul, mul_assoc]
  refine ⟨hV _ h.w596062, by simpa using hV _ h.w476996, by simpa using hV _ h.mm, by rw [h2, h.one, map_one],
    fun g hg => ?_, fun g hg => ?_, by simpa [hκ] using pr 1 _ _ h.w503663, fun v w573381 => ?_, ?_⟩
  · refine w940370 (LinearMap.id - (LinearMap.snd F' _ _).smulRight (T l)) ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    have := w873726 σ hV T hT c (S' := insert (σ z • T p) E₁) ?_ (h.sec g hg)
    · simpa [e, hT, h2] using this
    · rintro _ (rfl | hs)
      · exact Or.inl (hT _ _)
      · exact Or.inr (hE _ hs)
  · refine w940370 (w731036 κ') ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    rw [w584171, hκ, e]
    exact pr _ _ _ (h.log g hg)
  · refine w225901 ?_ (hG' ▸ Submodule.subset_span w573381)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub g hg)
    rw [map_add, smul_add, e]
    exact Submodule.add_mem_sup (w873726 σ hV T hT c (by simp) hy) (w873726 σ hV T hT c hE hy')
  · obtain ⟨y, hy, y', hy', hp⟩ := Submodule.mem_sup.1 h.gen
    rw [mul_smul, ← hT, ← hp, map_add, smul_add, e, hG']
    refine Submodule.add_mem_sup ?_ (w873726 σ hV T hT c hE hy')
    simpa using w873726 σ hV T hT c (a := 1) (fun s hs => Set.mem_image_of_mem T hs) (w448381.ge hy)

end w439130.w893729.v024315.w386538
