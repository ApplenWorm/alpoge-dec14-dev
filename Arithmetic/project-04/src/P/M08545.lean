module
public import P.M62110
public import P.M62924

@[expose] public section

noncomputable section

namespace w439130.v875870.w257571
open AlgebraicGeometry Module w439130.V.w052580 w439130.v875870 w439130.v875870.w667230

variable {k : Type} [Field k] {V : w667230 k}

private theorem w771591 (w541321 : w486553) {x : V.X}
    {z : Fin V.dim → V.K} (hz : ∀ i, w078076 x (z i))
    (hgen : ∀ f, w078076 x f → ∃ c : Fin V.dim → V.K, (∀ l, w078076 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (z l))
    {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hω : w303648 x ω) :
    ∃ s, w078076 x s ∧ ω = s • v633096 z := by
  obtain ⟨T, c, a, hc, ha, rfl⟩ := hω
  choose y hy using hz
  choose c' hc' using hc
  choose a' ha' using ha
  obtain ⟨s, hs⟩ := w541321 k V.K (V.X.presheaf.stalk x) V.dim y (fun b => by
    obtain ⟨e, he, hD⟩ := hgen _ ⟨b, rfl⟩
    choose e' w681963 using he
    exact ⟨e', by simp only [w681963, hy]; exact hD⟩) T c' a'
  refine ⟨algebraMap _ V.K s, ⟨s, rfl⟩, ?_⟩
  simp only [hc', ha', hy] at hs
  exact hs

private theorem w654545 (hK : w893318) {z : Fin V.dim → V.K}
    (hz : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (z l)) :
    v633096 z ≠ 0 ∧ ∀ ω : ⋀[V.K]^V.dim Ω[V.K⁄k], ∃ g : V.K, ω = g • v633096 z := by
  have hr := hK k V
  have := FiniteDimensional.of_rank_eq_nat hr
  have hcard : Fintype.card (Fin V.dim) = finrank V.K Ω[V.K⁄k] := by
    rw [Fintype.card_fin, finrank_eq_of_rank_eq hr]
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] :=
    Basis.mk hz (hz.span_eq_top_of_card_eq_finrank' hcard).ge
  have hwz : v633096 z = exteriorPower.ιMulti V.K V.dim b :=
    congrArg _ (funext fun l => (Basis.mk_apply hz _ l).symm)
  let φ := exteriorPower.alternatingMapLinearEquiv b.det
  have hφ : φ (v633096 z) = 1 := by
    rw [hwz, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self]
  have key : ∀ v, exteriorPower.ιMulti V.K V.dim v = b.det v • v633096 z := by
    intro v
    have h := b.ext_alternating (f := exteriorPower.ιMulti V.K V.dim (M := Ω[V.K⁄k]))
      (g := (LinearMap.toSpanSingleton V.K _ (v633096 z)).compAlternatingMap b.det) fun i hi => by
        let σ : Equiv.Perm (Fin V.dim) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
        change exteriorPower.ιMulti V.K V.dim (b ∘ σ) = b.det (b ∘ σ) • v633096 z
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self, hwz]
        simp only [Units.smul_def]
        exact (smul_one_smul V.K _ _).symm
    exact congrArg (fun F => F v) h
  refine ⟨fun h => by simp [h] at hφ, fun ω => ⟨φ ω, ?_⟩⟩
  have w759487 : (LinearMap.id : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] _) =
      (LinearMap.toSpanSingleton V.K _ (v633096 z)) ∘ₗ φ := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, φ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact key v
  exact congrArg (fun F => F ω) w759487

private theorem w101437 {ι : Type} [Finite ι] {x : V.X} {c : ι → V.K}
    (hc : ∀ i, w078076 x (c i)) :
    ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, ∀ i, w078076 y (c i) := by
  choose W hxW hW using fun i => w911687 (hc i)
  exact ⟨⟨⋂ i, (W i : Set V.X), isOpen_iInter_of_finite fun i => (W i).isOpen⟩,
    Set.mem_iInter.2 hxW, fun y hy i => hW i y (Set.mem_iInter.1 hy i)⟩

private theorem w459919 (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem w048513 (hCE : w686008) (hCB : w914881)
    (hK : w893318) (w541321 : w486553) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (hω : ω ≠ 0) :
    ∃ D : V.v211053, D.w943873 ω := by
  choose U hxU using fun x : V.X => w459919 x
  choose s t ht using fun x => hCE k V (U x) ⟨x, hxU x⟩
  choose I hI hgen using fun x => hCB k V (U x) (s x) (t x) x (ht x) (hxU x)
  have hreg : ∀ x, ∀ y ∈ (U x).1, ∀ j, w078076 y (t x j) := fun x y hy j =>
    ((ht x) (t x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  have w217862 := fun x => w654545 hK (z := t x ∘ I x) (hI x)
  choose g hg using fun x => (w217862 x).2 ω
  have hg0 : ∀ x, g x ≠ 0 := fun x h => hω (by rw [hg x, h, zero_smul])
  have w752278 : ∀ x, ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ (U x).1 ∧ ∀ f, w078076 y f →
      ∃ c : Fin V.dim → V.K, (∀ l, w078076 y (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K ((t x ∘ I x) l) := by
    intro x
    choose c hc hD using fun j => hgen x (t x j) (hreg x x (hxU x) j)
    obtain ⟨W, hxW, hW⟩ := w101437 (x := x)
      (c := fun p : Fin (s x) × Fin V.dim => c p.1 p.2) fun p => hc p.1 p.2
    refine ⟨W ⊓ (U x).1, ⟨hxW, hxU x⟩, fun y hy => ⟨hy.2, fun f hf => ?_⟩⟩
    obtain ⟨J, -, w513829⟩ := hCB k V (U x) (s x) (t x) y (ht x) hy.2
    obtain ⟨e, he, hDf⟩ := w513829 f hf
    refine ⟨fun l => ∑ m, e m * c (J m) l, fun l => ?_, ?_⟩
    · exact (w461946 y).sum_mem fun m _ => (w461946 y).mul_mem (he m) (hW y hy.1 (J m, l))
    · simp only [Function.comp_apply, Finset.sum_smul, mul_smul]
      rw [hDf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hD (J m), Finset.smul_sum]
  choose W hxW hW using w752278
  have w552858 : ∀ x y, y ∈ W x → ∀ ω', w303648 y ω' →
      ∃ a, w078076 y a ∧ ω' = a • v633096 (t x ∘ I x) := fun x y hy _ h =>
    w771591 w541321 (fun i => hreg x y (hW x y hy).1 (I x i)) (hW x y hy).2 h
  have hwx : ∀ x y, y ∈ (U x).1 → w303648 y (v633096 (t x ∘ I x)) := fun x y hy =>
    ⟨1, fun _ => 1, fun _ => t x ∘ I x, fun _ => (w461946 y).one_mem,
      fun _ i => hreg x y hy (I x i), by rw [Fin.sum_univ_one, one_smul]⟩
  have w502249 : ∀ x y, y ∈ W x → w078076 y (g x / g y) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := w552858 x y hy _ (hwx y y (hW y y (hxW y)).1)
    have h : g x = g y * a := smul_left_injective V.K (w217862 x).1 (by
      simp only
      rw [← hg x, mul_smul, ← he, ← hg y])
    rw [h, mul_div_cancel_left₀ _ (hg0 y)]
    exact ha
  have w759996 : ∀ x y, y ∈ W x → w078076 y (g y / g x) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := w552858 y y (hxW y) _ (hwx x y (hW x y hy).1)
    have h : g y = g x * a := smul_left_injective V.K (w217862 y).1 (by
      simp only
      rw [← hg y, mul_smul, ← he, ← hg x])
    rw [h, mul_div_cancel_left₀ _ (hg0 x)]
    exact ha
  refine ⟨⟨g, fun x => ⟨W x, hxW x, fun y hy => ⟨div_ne_zero (hg0 x) (hg0 y), w502249 x y hy,
    by rw [inv_div]; exact w759996 x y hy⟩⟩⟩, hω, fun x f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, ha, he⟩ := w552858 x x (hxW x) _ h
    have w741467 : f * g x = a := smul_left_injective V.K (w217862 x).1 (by
      simp only
      rw [mul_smul, ← hg x, he])
    exact w741467 ▸ ha
  · refine ⟨1, fun _ => f * g x, fun _ => t x ∘ I x, fun _ => h,
      fun _ i => hreg x x (hxU x) (I x i), ?_⟩
    rw [Fin.sum_univ_one, mul_smul, ← hg x]

end w439130.v875870.w257571

namespace w439130.v875870
open AlgebraicGeometry w439130.v875870.w257571

theorem w776059 : w257571 := by
  intro hCE _ hCB hK w541321 k _ V
  refine ⟨fun ω hω => w048513 hCE hCB hK w541321 ω hω, ?_⟩
  obtain ⟨U, hU⟩ := w459919 (genericPoint V.X)
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨_, hU⟩
  obtain ⟨I, hI, -⟩ := hCB k V U s t _ ht hU
  obtain ⟨D, hD⟩ := w048513 hCE hCB hK w541321 _
    (w654545 hK (z := t ∘ I) hI).1
  exact ⟨D, _, hD⟩

end w439130.v875870
