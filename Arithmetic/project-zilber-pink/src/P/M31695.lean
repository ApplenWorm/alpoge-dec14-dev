import P.M32523

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable (G : w486896) (l : w326116)
include G l
theorem w893910 {γ : w467740 (g + r)} (h : w419489 γ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : v089970 γ.1 T ∈ w982834 g r := by
  rw [(G.f.w586532 (g + r)).1]; exact ((l.w751528 g r T hT).2.2.2 _ ((l.w051665 g r).2.2.1 γ h).1).1
theorem w963817 {γ δ : w467740 (g + r)} (h : w419489 γ) (h' : w419489 δ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    v089970 (δ * γ).1 T = v089970 δ.1 (v089970 γ.1 T) := by
  simp only [(G.f.w586532 (g + r)).1, w231131]
  exact ((l.w751528 g r T hT).2.2.2 _ ((l.w051665 g r).2.2.1 γ h).1).2.2 _ ((l.w051665 g r).2.2.1 δ h').1
omit G in
theorem w698765 {γ δ : w467740 (g + r)} (h : w419489 γ) (h' : w419489 δ) : w419489 (γ * δ) :=
  let ⟨P, hP⟩ := (l.w051665 g r).2.1
  (hP _).1 (P.mul_mem ((hP _).2 h) ((hP _).2 h'))
omit G in
theorem w208700 {γ : w467740 (g + r)} (h : w419489 γ) : w419489 γ⁻¹ :=
  let ⟨P, hP⟩ := (l.w051665 g r).2.1
  (hP _).1 (P.inv_mem ((hP _).2 h))
omit G in
theorem w822929 {M : ℕ} {γ : w467740 (g + r)} (h : γ ∈ w457624 g r M) : w419489 γ :=
  let ⟨P, hP⟩ := (l.w051665 g r).2.1
  (hP _).1 ((Subgroup.closure_le P).2 (fun _ a => (hP _).2 a.1) h)
theorem w303234 {γ : w467740 (g + r)} (h : w419489 γ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : v089970 γ⁻¹.1 (v089970 γ.1 T) = T := by
  rw [← w963817 G l h (w208700 l h) hT, inv_mul_cancel, v834731]
omit l in
theorem w648601 (γ : w467740 (g + r)) (𝔩 : Lie (g + r)) : ∃ w431854, w773707 (v886128 γ.1) 𝔩 w431854 :=
  (G.f.w888149 (g + r) _ ((G.f.w586532 (g + r)).2.1 γ).1).1 𝔩
theorem w120770 {γ : w467740 (g + r)} (h : w419489 γ) {𝔩 w431854 : Lie (g + r)} (c : w773707 (v886128 γ.1) 𝔩 w431854) :
    (∀ N, w117227 𝔩 N → w117227 w431854 N) ∧ (∀ 𝔲, v482476 g 𝔲 ≤ 𝔩 → v482476 g 𝔲 ≤ w431854) ∧ ∀ T ∈ w982834 g r, (w496948 𝔩 T → w496948 w431854 (v089970 γ.1 T)) ∧
      (w668408 𝔩 T → w668408 w431854 (v089970 γ.1 T)) ∧ v089970 γ.1 '' v460018 𝔩 T = v460018 w431854 (v089970 γ.1 T) ∧ w457948 w431854 (v089970 γ.1 T) = w457948 𝔩 T := by
  obtain ⟨-, a, -, b⟩ := l.w207139 g r _ ((l.w051665 g r).2.2.1 γ h).1
  have e : v089970 γ.1 = w913766 (v886128 γ.1) := funext ((G.f.w586532 (g + r)).1 γ.1)
  rw [e]
  exact ⟨(b _ _ c).1 γ rfl, fun 𝔲 hu A hA => (w066414 γ c A).2 (hu ((w066414 γ (a 𝔲) A).1 hA)), (b _ _ c).2.2⟩
theorem w905032 {γ : w467740 (g + r)} (h : w419489 γ) (𝔲 : Sub r) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    w773707 (v886128 γ.1) (w240665 𝔲 T) (w240665 𝔲 (v089970 γ.1 T)) := by
  rw [(G.f.w586532 (g + r)).1]; exact (l.w207139 g r _ ((l.w051665 g r).2.2.1 γ h).1).2.2.1 𝔲 T hT
theorem v974137.w626171 {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) {γ : w467740 (g + r)} (h : γ ∈ w457624 g r M) {T : w300491 (g + r)}
    (hT : T ∈ w982834 g r) : w478944 (D.θ T) (D.θ (v089970 γ.1 T)) :=
  (D.sep T hT _ (w893910 G l (w822929 l h) hT)).2 ⟨γ, h, T, w529582 _ hT, rfl⟩
omit G in
theorem w668408.w831843 {𝔥 : Lie (g + r)} {T : w300491 (g + r)} (h : w668408 𝔥 T) : w496948 𝔥 T := (((l.w556812 g r).2.2 T h.1).2.2.1 𝔥 h).1
omit G in
theorem w668408.w796677 {𝔥 : Lie (g + r)} {T T' : w300491 (g + r)} (h : w668408 𝔥 T) (h' : w668408 𝔥 T') : w457948 𝔥 T' = w457948 𝔥 T :=
  ((l.w077218 g r 𝔥 T (h.w831843 l)).2.1 T' (h.w784722.2 h')).2.2
omit G in
theorem w668408.w731507 {𝔥 : Lie (g + r)} {T : w300491 (g + r)} (h : w668408 𝔥 T) : v804134 T ≤ 𝔥 := ((l.w556812 g r).2.2 T h.1).2.1 𝔥 h.2.2
omit G in
theorem w668408.w682124 {𝔮 𝔟 : Lie (g + r)} {T : w300491 (g + r)} (h : w668408 𝔮 T) (hb : w496948 𝔟 T) : w668408 (𝔮 ⊓ 𝔟.normalizer) T :=
  ((l.w556812 g r).2.2 T h.1).1.up (le_inf (h.w731507 l) ((((l.w556812 g r).2.2 T h.1).2.2.2.1 𝔟 hb.2.1).1 hb))
    fun A a => h.2.1 A a.1
omit G in
theorem w875499 {𝔩 𝔨 : Lie (g + r)} {T : w300491 (g + r)} (h : w496948 𝔩 T) (h' : w496948 𝔨 T) (s : v460018 𝔩 T ⊆ v460018 𝔨 T) :
    w457948 𝔩 T ≤ w457948 (𝔩 ⊓ 𝔨) T := ((l.w077218 g r 𝔩 T h).2.2.2.1 𝔨 h').2.2.2.1.1 s

theorem w293358 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hg : w767388 g M c 𝒯) (w841755 : w521616 g r M 𝒯)
    {𝔮 : Lie (g + r)} {T₀ : w300491 (g + r)} (h₀ : w668408 𝔮 T₀) (N : ℕ) : ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧
    ∀ p ∈ w059429 (w457624 g r M) (v460018 𝔮 T₀), ∀ 𝔫, w496948 𝔫 p → w117227 𝔫 N → ∃ w557982 ∈ 𝒩, ∃ γ ∈ w457624 g r M, w668408 𝔮 (v089970 γ.1 p) ∧
      w496948 w557982 (v089970 γ.1 p) ∧ v460018 w557982 (v089970 γ.1 p) = v089970 γ.1 '' v460018 𝔫 p ∧ ∀ 𝔲, v482476 g 𝔲 ≤ 𝔫 → v482476 g 𝔲 ≤ w557982 := by
  classical
  obtain ⟨N₀, hN₀⟩ := (l.w269173 g r).1 𝔮
  obtain ⟨𝒩, hf, hN⟩ := (l.w269173 g r).2.1 c (max N N₀) hg.red.1
  obtain ⟨S, hS⟩ := w841755.fin
  choose w391106 hcj using w648601 (g := g) (r := r) G
  let dl : Lie (g + r) × w467740 (g + r) → w467740 (g + r) := fun x =>
    if h : ∃ δ, w419489 δ ∧ x.2⁻¹ * δ ∈ w457624 g r M ∧ w773707 (v886128 δ.1) 𝔮 x.1 then h.choose else 1
  refine ⟨(fun x : (Lie (g + r) × w467740 (g + r)) × Lie (g + r) => w391106 (dl x.1)⁻¹ x.2) '' ((𝒩 ×ˢ (S : Set _)) ×ˢ 𝒩),
    ((hf.prod S.finite_toSet).prod hf).image _, ?_⟩
  rintro p ⟨γ₁, h₁, T, hT, rfl⟩ 𝔫 hn hz
  have i₁ := w822929 l h₁
  obtain ⟨δ, hδ, hr⟩ := (l.w176739 g r).2.2.2.2.2.2 c hg.red.2 T hT.1
  have hε : w419489 (δ * γ₁⁻¹) := w698765 l hδ (w208700 l i₁)
  have w936624 : v089970 (δ * γ₁⁻¹).1 (v089970 γ₁.1 T) = v089970 δ.1 T := by
    rw [w963817 G l (w208700 l i₁) hδ hn.1, w303234 G l i₁ hT.1]
  have w150603 := w120770 G l hδ (hcj δ 𝔮)
  have w564880 := (w150603.2.2 T hT.1).2.1 (h₀.w784722.1 hT)
  have w246276 := (hN _ _ hr (w622667 (w150603.1 _ hN₀) (le_max_right _ _))).1 w564880
  have w482155 := w120770 G l hε (hcj _ 𝔫)
  obtain ⟨n1, -, w570428, -⟩ := w482155.2.2 _ hn.1
  rw [w936624] at n1 w570428
  obtain ⟨𝔩, w222759, -, w110838, wl, ul⟩ := (hN _ _ hr (w622667 (w482155.1 _ hz) (le_max_left _ _))).2 (n1 hn)
  obtain ⟨γ', hγ', -, hc⟩ := (hS δ hδ).2
  have ex : ∃ δ', w419489 δ' ∧ γ'⁻¹ * δ' ∈ w457624 g r M ∧ w773707 (v886128 δ'.1) 𝔮 (w391106 δ 𝔮) := ⟨δ, hδ, hc, hcj δ 𝔮⟩
  have e0 : dl (w391106 δ 𝔮, γ') = ex.choose := dif_pos ex
  obtain ⟨d1, d2, d3⟩ := ex.choose_spec
  rw [← e0] at d1 d2 d3
  generalize hδ₀ : dl (w391106 δ 𝔮, γ') = δ₀ at d1 d2 d3
  have i0 := w208700 l d1
  have e1 : v089970 (δ₀⁻¹ * (δ * γ₁⁻¹)).1 (v089970 γ₁.1 T) = v089970 δ₀⁻¹.1 (v089970 δ.1 T) := by rw [w963817 G l hε i0 hn.1, w936624]
  have w344057 := w120770 G l i0 (hcj δ₀⁻¹ 𝔩)
  refine ⟨w391106 δ₀⁻¹ 𝔩, ⟨((w391106 δ 𝔮, γ'), 𝔩), ⟨⟨w246276, hγ'⟩, w222759⟩, by simp only [hδ₀]⟩, δ₀⁻¹ * (δ * γ₁⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · have : δ₀⁻¹ * (δ * γ₁⁻¹) = (γ'⁻¹ * δ₀)⁻¹ * (γ'⁻¹ * δ) * γ₁⁻¹ := by group
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ d2) hc) (Subgroup.inv_mem _ h₁)
  · rw [e1]; exact ((w120770 G l i0 (w066414 δ₀ d3)).2.2 _ w564880.1).2.1 w564880
  · rw [e1]; exact (w344057.2.2 _ w564880.1).1 w110838
  · rw [e1, ← (w344057.2.2 _ w564880.1).2.2.1, wl, ← w570428, Set.image_image]
    exact Set.image_congr fun x hx => (w963817 G l hε i0 hx.1).symm
  · exact fun 𝔲 hu => w344057.2.1 𝔲 (ul 𝔲 (w482155.2.1 𝔲 hu))
end

namespace v974137
variable {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → w300491 (g + r)} {q q' : w300491 (g + r)}
theorem v164908 {T : w300491 (g + r)} (h : T ∈ w982834 g r) : D.θ T ≠ 0 := D.model.ne T h
variable {D}
theorem w977758.congr (h : D.w977758 K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.v807956 K (p m) ∧ p m ∈ D.v807956 K (a m)) :
    D.w977758 K 𝒰 a q := ⟨h.1, fun f hf => (h.2 f hf).trans
  ⟨fun x => (x.and e).mono fun _ y => y.2.1.2 f hf y.1, fun x => (x.and e).mono fun _ y => y.2.2.2 f hf y.1⟩⟩
theorem w977758.up (h : D.w977758 K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.v807956 K q ∧ p m ∈ D.v807956 K (a m)) :
    D.w977758 K 𝒰 a q := ⟨h.1, fun f hf => ⟨fun x => e.mono fun _ y => y.1.2 f hf x,
  fun x => (h.2 f hf).2 ((x.and e).mono fun _ y => y.2.2.2 f hf y.1)⟩⟩
theorem w977758.v477196 (h : D.w977758 K 𝒰 p q) (hq : q' ∈ w982834 g r) (e : w478944 (D.θ q) (D.θ q')) : D.w977758 K 𝒰 p q' :=
  ⟨hq, fun f hf => (w858241 hf e).trans (h.2 f hf)⟩
theorem w977758.w175212 (h : D.w977758 K 𝒰 p q) (h' : D.w977758 K 𝒰 p q') : D.v807956 K q' = D.v807956 K q := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [h.2 f hf, h'.2 f hf]
theorem w977758.v509008 (h : D.w977758 K 𝒰 p q) {V : Set (w300491 (g + r))} (hV : F.v556251 (w982834 g r) (F.w704162 D.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem w977758.v105279 (h : D.w977758 K 𝒰 p q) {E : Subfield ℂ} (hE : E ≤ K) : D.w977758 E 𝒰 p q :=
  ⟨h.1, fun f hf => h.2 f (w951817 _ hE hf)⟩
abbrev Spec (D : v974137 g r M 𝔲) : Prop := F.Spec (w982834 g r) D.θ D.w060384 D.v657442 D.w632472 (ex (1 / (2 * M ^ 2)))
abbrev w293545 (D : v974137 g r M 𝔲) (W : Set (w300491 (g + r))) : ℕ := F.dim (w982834 g r) D.w357546 W
def w851393 (D : v974137 g r M 𝔲) : Prop := D.Spec ∧ ∀ 𝔥 T, w668408 𝔥 T → v482476 g 𝔲 ≤ 𝔥 →
  F.dim (w982834 g r) D.w357546 (w059429 (w457624 g r M) (v460018 𝔥 T)) + Module.finrank ℚ 𝔲 = w457948 𝔥 T
theorem w523262 (G : w486896) (hs : D.Spec) (K : Subfield ℂ) [hK : IsAlgClosed K] {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    D.w342001 (D.v807956 K T) = D.w293545 (D.v657442 T) - D.w293545 (D.v807956 K T) :=
  ((G.f.w913482 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K hK T hT).2 _ (w930791 _ _ hT) subset_rfl
theorem w090634 (l : w326116) (ha : D.w851393) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    D.w293545 (D.v657442 T) + Module.finrank ℚ 𝔲 = w457948 (w240665 𝔲 T) T :=
  ha.2 _ T (((l.w556812 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1 le_sup_right
theorem w318652 (G : w486896) (D : v974137 g r M 𝔲) : F.w937705 (w982834 g r) D.w357546 := (G.f.w602140 _ _ _ D.θ D.𝒯 D.model).1
theorem w522308 (G : w486896) (D : v974137 g r M 𝔲) {W W' : Set (w300491 (g + r))} (h : W ⊆ W') : D.w293545 W ≤ D.w293545 W' :=
  (G.f.w398042 _ _ _ (D.w318652 G)).2.2.2.1 W W' h
theorem w880715 (G : w486896) (hs : D.Spec) {S : Set (w300491 (g + r))} (h : D.w060384 S) :
    F.v556251 (w982834 g r) (F.w704162 D.θ F.w340002) S :=
  ((G.f.w177008 _ _ (w982834 g r) D.θ).1 S (hs.sub S h).1.1).2.1 _ (hs.sub S h).2
end v974137

theorem w823449 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.w937705 X (F.w357546 θ)) {K : Set ℂ} {V : Set A}
    (hV : F.v556251 X (F.w704162 θ K) V) (h0 : (0 : ℂ) ∈ K) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ K ∧ F.v556251 X (F.w704162 θ t) V := by
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩
    (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, (hs.trans hT).trans (w951817 θ (Set.subset_univ _)), rfl⟩)
  have hc : ∀ f : s, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
      f.1 = fun τ => eval (θ τ) P := fun f => hT (hs f.2)
  choose k P h1 h2 h3 using hc
  have := hf.to_subtype
  refine ⟨insert 0 (⋃ f, (fun m => (P f).coeff m) '' ((P f).support : Set _)),
    (Set.finite_iUnion fun f => (Finset.finite_toSet _).image _).insert 0, ?_, s, fun f hf' => ?_, ?_⟩
  · rintro _ (rfl | h)
    · exact h0
    · obtain ⟨f, m, -, rfl⟩ := Set.mem_iUnion.1 h
      exact h2 f m
  · refine ⟨_, P ⟨f, hf'⟩, h1 _, fun m => ?_, h3 ⟨f, hf'⟩⟩
    by_cases h : (P ⟨f, hf'⟩).coeff m = 0
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨_, m, mem_support_iff.2 h, rfl⟩)
  · refine Set.Subset.antisymm (fun τ h => ⟨h.1, fun f hf' => h.2 f (hs hf')⟩) fun τ h => ⟨h.1, fun f hf' => ?_⟩
    have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
      fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
    exact (this h).2 f (Or.inl rfl)

theorem w091721 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.v089376 X θ σ p p')
    (hp : ∀ c₀ i, θ p i / θ p c₀ ∈ F.w340002) (c₀ i : κ) : θ p' i / θ p' c₀ ∈ F.w340002 := by
  obtain ⟨s, hs, e⟩ := h.2.2
  have : θ p' i / θ p' c₀ = σ (θ p i / θ p c₀) := by
    simp only [e, Pi.smul_apply, smul_eq_mul, map_div₀, mul_div_mul_left _ _ hs]
  rw [this]; exact w105842 σ (hp c₀ i)

theorem w477538 {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → κ → ℂ} {y : ℕ → κ' → ℂ} {ξ : κ → ℂ}
    {υ : κ' → ℂ} (h : w978083 K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)) :
    w978083 K 𝒰 (fun m (k : κ × κ') => x m k.1 * y m k.2) fun k => ξ k.1 * υ k.2 := by
  simpa using h.v011456 (fun k : κ × κ' => X (.inl k.1) * X (.inr k.2)) fun k => (w701656 K _).mul (w701656 K _)
theorem w638543 {κ : Type} {P : MvPolynomial (κ × κ) ℂ} {k : ℕ} (h : P.IsHomogeneous k) (x y : κ → ℂ) (s t : ℂ) :
    eval (fun e => x e.1 / s * (y e.2 / t)) P = (s * t)⁻¹ ^ k * eval (fun e => x e.1 * y e.2) P := by
  rw [← w145791 h]; congr 2; ext e; simp only [Pi.smul_apply, smul_eq_mul]; ring
end w228282
