import Mathlib

set_option autoImplicit false

open Filter Topology Set

namespace w675311.w776185.w352017

theorem v508129 {M Y ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] (π : Y → M) (V : ι → Set M)
    (σ : ι → M → Y) (hV : ∀ i, IsOpen (V i)) (hσ : ∀ i x, π (σ i x) = x)
    (w511153 : ∀ y, ∃ i, π y ∈ V i ∧ σ i (π y) = y)
    (heq : ∀ i i' x, x ∈ V i → x ∈ V i' → σ i x = σ i' x → ∀ᶠ x' in 𝓝 x, σ i x' = σ i' x')
    (w713276 : ∀ i i' x, x ∈ V i → x ∈ V i' → σ i x ≠ σ i' x → ∀ᶠ x' in 𝓝 x, σ i x' ≠ σ i' x')
    (hfin : ∀ x, ∃ s : Set ι, s.Finite ∧ (∀ i ∈ s, x ∈ V i) ∧ ∀ y, ∃ i ∈ s, σ i (π y) = y) :
    ∃ _ : TopologicalSpace Y, T2Space Y ∧ CompactSpace Y ∧ ∀ i, ∃ e : OpenPartialHomeomorph Y M,
      ⇑e = π ∧ ⇑e.symm = σ i ∧ e.source = {y | π y ∈ V i ∧ σ i (π y) = y} := by
  let t : TopologicalSpace Y :=
    { IsOpen := fun S => ∀ i, IsOpen (V i ∩ σ i ⁻¹' S)
      isOpen_univ := fun i => by simpa using hV i
      isOpen_inter := fun S T hS hT i => by
        have h : V i ∩ σ i ⁻¹' (S ∩ T) = (V i ∩ σ i ⁻¹' S) ∩ (V i ∩ σ i ⁻¹' T) := by
          ext x; simp only [mem_inter_iff, mem_preimage]; tauto
        rw [h]; exact (hS i).inter (hT i)
      isOpen_sUnion := fun s hs i => by
        rw [preimage_sUnion, inter_iUnion₂]
        exact isOpen_biUnion fun S hS => hs S hS i }
  have ho : ∀ S : Set Y, IsOpen S ↔ ∀ i, IsOpen (V i ∩ σ i ⁻¹' S) := fun S => Iff.rfl
  have hπ : Continuous π := ⟨fun W hW => (ho _).2 fun i => by
    have h : σ i ⁻¹' (π ⁻¹' W) = W := by ext x; simp [hσ]
    rw [h]; exact (hV i).inter hW⟩
  have hc : ∀ i, ContinuousOn (σ i) (V i) := fun i => (continuousOn_open_iff (hV i)).2 fun S hS => (ho S).1 hS i
  have hs : ∀ i, IsOpen {y | π y ∈ V i ∧ σ i (π y) = y} := fun i => (ho _).2 fun i' => by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx', hx, hxe⟩
    rw [hσ] at hx hxe
    filter_upwards [(hV i').mem_nhds hx', (hV i).mem_nhds hx, heq i i' x hx hx' hxe] with x' h1 h2 h3
    refine ⟨h1, ?_, ?_⟩
    · rw [hσ]; exact h2
    · rw [hσ]; exact h3
  refine ⟨t, ⟨fun y y' hy => ?_⟩, ?_, fun i => ?_⟩
  · by_cases h : π y = π y'
    · obtain ⟨i, hi, w070244⟩ := w511153 y
      obtain ⟨i', hi', ei'⟩ := w511153 y'
      have hn : σ i (π y) ≠ σ i' (π y) := by rw [w070244, h, ei']; exact hy
      obtain ⟨W, hW, w909655, hWx⟩ := eventually_nhds_iff.1 (w713276 i i' (π y) hi (h ▸ hi') hn)
      refine ⟨_, _, (hs i).inter (w909655.preimage hπ), hs i', ⟨⟨hi, w070244⟩, hWx⟩, ⟨hi', ei'⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro z ⟨⟨-, h1⟩, h2⟩ ⟨-, h3⟩
      exact hW _ h2 (h1.trans h3.symm)
    · exact separated_by_continuous hπ h
  · have hK : ∀ x, ∃ K ∈ 𝓝 x, IsCompact (π ⁻¹' K) := fun x => by
      obtain ⟨s, w827350, hsx, hsy⟩ := hfin x
      have hn : (⋂ i ∈ s, V i) ∈ 𝓝 x := (biInter_mem w827350).2 fun i hi => (hV i).mem_nhds (hsx i hi)
      obtain ⟨K, w379275, hKs, hKc⟩ := local_compact_nhds hn
      refine ⟨K, w379275, ?_⟩
      have h : π ⁻¹' K = ⋃ i ∈ s, σ i '' K := by
        ext y
        simp only [mem_preimage, mem_iUnion, mem_image]
        constructor
        · intro h; obtain ⟨i, hi, e⟩ := hsy y; exact ⟨i, hi, π y, h, e⟩
        · rintro ⟨i, -, x', h, rfl⟩; rwa [hσ]
      rw [h]
      exact w827350.isCompact_biUnion fun i hi =>
        hKc.image_of_continuousOn ((hc i).mono fun z hz => mem_iInter₂.1 (hKs hz) i hi)
    choose K w379275 hKc using hK
    obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover K w379275
    refine ⟨?_⟩
    have h : (univ : Set Y) = ⋃ x ∈ T, π ⁻¹' K x := by
      ext y
      have h1 : π y ∈ ⋃ x ∈ T, K x := by rw [hT]; trivial
      simpa using h1
    rw [h]
    exact T.isCompact_biUnion fun x _ => hKc x
  · exact ⟨{ toFun := π, invFun := σ i, source := {y | π y ∈ V i ∧ σ i (π y) = y}, target := V i
             map_source' := fun y hy => hy.1
             map_target' := fun x hx => ⟨by rw [hσ]; exact hx, by rw [hσ]⟩
             left_inv' := fun y hy => hy.2
             right_inv' := fun x _ => hσ i x
             open_source := hs i, open_target := hV i
             continuousOn_toFun := hπ.continuousOn
             continuousOn_invFun := hc i }, rfl, rfl, rfl⟩

theorem w590468 {a : ℕ} (ha : 0 < a) : {ω : ℂ | ω ^ a = 1}.Finite :=
  (Polynomial.nthRoots a (1 : ℂ)).toFinset.finite_toSet.subset fun ω h => by
    simpa [Polynomial.mem_nthRoots ha] using h

theorem w503539 {M : Type} [TopologicalSpace M] {a : ℕ} (ha : 0 < a) {f f' : M → ℂ} {x : M} (hf : ContinuousAt f x)
    (hf' : ContinuousAt f' x) (h0 : f' x ≠ 0) (he : f x = f' x) (hp : ∀ᶠ x' in 𝓝 x, f x' ^ a = f' x' ^ a) :
    ∀ᶠ x' in 𝓝 x, f x' = f' x' := by
  have hq : ContinuousAt (fun x' => f x' / f' x') x := hf.div hf' h0
  have hR : ({ω : ℂ | ω ^ a = 1} \ {1})ᶜ ∈ 𝓝 (f x / f' x) := by
    refine ((w590468 ha).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds ?_
    rw [he, div_self h0]; simp
  filter_upwards [hq.preimage_mem_nhds hR, hf'.eventually_ne h0, hp] with x' h1 h2 h3
  by_contra hn
  refine h1 ⟨?_, fun h => hn ?_⟩
  · show (f x' / f' x') ^ a = 1
    rw [div_pow, h3, div_self (pow_ne_zero _ h2)]
  · exact (div_eq_one_iff_eq h2).1 h

theorem v852754 {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {a : ℕ} (ha : 0 < a) (Γ : M → ℂ)
    (hΓ : ∀ x, Γ x ≠ 0) (j : M → M → ℂ) (hj : ∀ x, ∀ᶠ x' in 𝓝 x, j x x' ≠ 0) (Q : M → (M → ℂ) → Prop)
    (loc : ∀ x ζ, ζ ^ a = Γ x → ∃ (V : Set M) (s : M → ℂ), IsOpen V ∧ x ∈ V ∧ s x = ζ ∧ (∀ x', s x' ^ a = Γ x') ∧
      (∀ x' ∈ V, ContinuousAt (fun x'' => j x' x'' * s x'') x') ∧ Q x s) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (π : Y → M) (Ω : Y → ℂ), T2Space Y ∧ CompactSpace Y ∧
      (∀ y, Ω y ^ a = Γ (π y)) ∧ (∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ) ∧
      ∀ y, ∃ e : OpenPartialHomeomorph Y M, ⇑e = π ∧ y ∈ e.source ∧ (∀ x, π (e.symm x) = x) ∧
        Q (π y) (Ω ∘ e.symm) := by
  let Y : Type := {p : M × ℂ // p.2 ^ a = Γ p.1}
  let ι : Type := {p : Set M × (M → ℂ) // IsOpen p.1 ∧ (∀ x', p.2 x' ^ a = Γ x') ∧
    ∀ x' ∈ p.1, ContinuousAt (fun x'' => j x' x'' * p.2 x'') x'}
  let σ : ι → M → Y := fun i x => ⟨(x, i.1.2 x), i.2.2.1 x⟩
  have hσ : ∀ i i' x, σ i x = σ i' x ↔ i.1.2 x = i'.1.2 x := fun i i' x =>
    ⟨fun h => congrArg (fun y : Y => y.1.2) h, fun h => Subtype.ext (Prod.ext rfl h)⟩
  have hnz : ∀ (i : ι) x, i.1.2 x ≠ 0 := fun i x h => hΓ x (by rw [← i.2.2.1 x, h, zero_pow ha.ne'])
  have w511153 : ∀ y : Y, ∃ i : ι, (y.1.1 ∈ i.1.1 ∧ σ i y.1.1 = y) ∧ Q y.1.1 i.1.2 := fun y => by
    obtain ⟨V, s, h1, h2, h3, h4, h5, w911673⟩ := loc y.1.1 y.1.2 y.2
    exact ⟨⟨(V, s), h1, h4, h5⟩, ⟨h2, Subtype.ext (Prod.ext rfl h3)⟩, w911673⟩
  obtain ⟨t, h2, hc, he⟩ := v508129 (fun y : Y => y.1.1) (fun i : ι => i.1.1) σ (fun i => i.2.1) (fun _ _ => rfl)
    (fun y => (w511153 y).imp fun _ h => h.1)
    (fun i i' x hx hx' h => by
      have h1 := w503539 ha (i.2.2.2 x hx) (i'.2.2.2 x hx') (mul_ne_zero (hj x).self_of_nhds (hnz i' x))
        (by rw [(hσ _ _ _).1 h]) (Eventually.of_forall fun x' => by rw [mul_pow, mul_pow, i.2.2.1, i'.2.2.1])
      filter_upwards [h1, hj x] with x' h3 h4
      exact (hσ _ _ _).2 (mul_left_cancel₀ h4 h3))
    (fun i i' x hx hx' h => by
      have h0 : j x x * i.1.2 x - j x x * i'.1.2 x ≠ 0 := fun h' =>
        h ((hσ _ _ _).2 (mul_left_cancel₀ (hj x).self_of_nhds (sub_eq_zero.1 h')))
      filter_upwards [((i.2.2.2 x hx).sub (i'.2.2.2 x hx')).eventually_ne h0] with x' h3 h4
      exact h3 (by simp [(hσ _ _ _).1 h4]))
    (fun x => by
      obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (Γ x) ha
      obtain ⟨i, ⟨hi, -⟩, -⟩ := w511153 ⟨(x, ζ), hζ⟩
      let F : {ω : ℂ | ω ^ a = 1} → ι := fun ω => ⟨(i.1.1, fun x' => ω.1 * i.1.2 x'), i.2.1,
        fun x' => by
          have hω : ω.1 ^ a = 1 := ω.2
          show (ω.1 * i.1.2 x') ^ a = Γ x'
          rw [mul_pow, hω, one_mul, i.2.2.1],
        fun x' hx' => by
          have h := (continuousAt_const (y := ω.1)).mul (i.2.2.2 x' hx')
          refine h.congr (Eventually.of_forall fun x'' => ?_)
          show ω.1 * (j x' x'' * i.1.2 x'') = j x' x'' * (ω.1 * i.1.2 x'')
          ring⟩
      have : Finite {ω : ℂ | ω ^ a = 1} := (w590468 ha).to_subtype
      refine ⟨range F, finite_range F, ?_, fun y => ?_⟩
      · rintro _ ⟨ω, rfl⟩; exact hi
      · refine ⟨F ⟨y.1.2 / i.1.2 y.1.1, ?_⟩, mem_range_self _, Subtype.ext (Prod.ext rfl ?_)⟩
        · show (y.1.2 / i.1.2 y.1.1) ^ a = 1
          rw [div_pow, y.2, i.2.2.1, div_self (hΓ _)]
        · exact div_mul_cancel₀ _ (hnz i _))
  refine ⟨Y, t, fun y => y.1.1, fun y => y.1.2, h2, hc, fun y => y.2, fun x ζ h => ⟨⟨(x, ζ), h⟩, ⟨rfl, rfl⟩, ?_⟩,
    fun y => ?_⟩
  · rintro y ⟨h1, h3⟩
    exact Subtype.ext (Prod.ext h1 h3)
  · obtain ⟨i, hi, hQ⟩ := w511153 y
    obtain ⟨e, e1, e2, w694113⟩ := he i
    refine ⟨e, e1, by rw [w694113]; exact hi, fun x => by rw [e2], ?_⟩
    rw [e2]; exact hQ

end w675311.w776185.w352017
