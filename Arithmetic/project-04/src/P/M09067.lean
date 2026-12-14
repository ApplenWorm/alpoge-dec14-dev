import P.M40020

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607)

section w198344

variable {B G : Type} [TopologicalSpace B] [Group G]

private def w993481 (_ : w290987) (K : B → B → G) (_ : w538774 K) (F : Type) [MulAction G F] [Nonempty F] :
    Type := B × F

variable (hC : w290987) (K : B → B → G) (hK : w538774 K)

private def w993481.mk {F : Type} [MulAction G F] [Nonempty F] (x : B) (f : F) : w993481 hC K hK F := (x, f)

@[instance_reducible]
private def w392593 (F : Type) [MulAction G F] [Nonempty F] : TopologicalSpace (w993481 hC K hK F) :=
  Classical.choose (hC B G F K hK)

attribute [local instance] w392593

private lemma w421227 (F : Type) [MulAction G F] [Nonempty F] :
    IsCoveringMap (fun p : w993481 hC K hK F => p.1) :=
  (Classical.choose_spec (hC B G F K hK)).1

private lemma w987765 {F : Type} [MulAction G F] [Nonempty F] (p : w993481 hC K hK F) :
    𝓝 p = map (fun x => w993481.mk hC K hK x (K p.1 x • p.2)) (𝓝 p.1) :=
  (Classical.choose_spec (hC B G F K hK)).2 p.1 p.2

private lemma w673027 {F F' : Type} [MulAction G F] [Nonempty F] [MulAction G F'] [Nonempty F']
    (h : F → F') (hh : ∀ (g : G) f, h (g • f) = g • h f) :
    Continuous fun p : w993481 hC K hK F => w993481.mk hC K hK p.1 (h p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  unfold ContinuousAt
  rw [w987765, w987765, tendsto_map'_iff]
  exact tendsto_map.congr fun x => (congrArg (Prod.mk x) (hh _ _)).symm

@[instance_reducible]
private def w676613 : MulAction G (w993481 hC K hK G) where
  smul g p := (p.1, p.2 * g⁻¹)
  one_smul p := by
    show (p.1, p.2 * 1⁻¹) = p
    simp only [inv_one, mul_one]
    rfl
  mul_smul g g' p := by
    show (p.1, p.2 * (g * g')⁻¹) = (p.1, p.2 * g'⁻¹ * g⁻¹)
    simp [mul_inv_rev, mul_assoc]

attribute [local instance] w676613

end w198344

private abbrev w760314 (n : ℕ) : Type := {y : v506607 n // Function.Injective y}

private lemma w057727 (n : ℕ) : IsOpen {y : v506607 n | Function.Injective y} := by
  have h : {y : v506607 n | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
    ext y
    simp [Function.Injective]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

attribute [local instance] w392593 w676613

variable {n : ℕ} (hC : w290987) (B : v219230 n) (K : w760314 n → w760314 n → B.G)
  (hK : w538774 K)

private def w413885 (j : ℕ) : w179078 n where
  E := w993481 hC K hK (B.G ⧸ B.N j)
  q p := p.1.1
  deg := (B.N j).index
  deg_pos := Nat.pos_of_ne_zero (B.residual.1 j).2.index_ne_zero
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (w057727 n) (fun p => p.1.2)
    (w421227 hC K hK _)
  card y hy := by
    have := (B.residual.1 j).2
    have h : (fun p : w993481 hC K hK (B.G ⧸ B.N j) => p.1.1) ⁻¹' {y} =
        range (fun f : B.G ⧸ B.N j => w993481.mk hC K hK ⟨y, hy⟩ f) := by
      ext p
      constructor
      · intro hp
        exact ⟨p.2, Prod.ext (Subtype.ext hp.symm) rfl⟩
      · rintro ⟨f, rfl⟩
        rfl
    have hinj : Function.Injective fun f : B.G ⧸ B.N j => w993481.mk hC K hK ⟨y, hy⟩ f :=
      fun f f' h => congrArg Prod.snd h
    rw [h, hinj.encard_range, ENat.card_eq_coe_natCard]
    rfl

private lemma w502364 :
    v431334 B.G (fun p : w993481 hC K hK B.G => p.1.1) {y : v506607 n | Function.Injective y} where
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (w057727 n) (fun p => p.1.2)
    (w421227 hC K hK _)
  cont g := w673027 hC K hK (fun f => f * g⁻¹) fun k f => mul_assoc k f g⁻¹
  inv _ _ := rfl
  surj x hx := ⟨w993481.mk hC K hK ⟨x, hx⟩ 1, rfl⟩
  trans z z' _ w583515 := by
    have h1 : z'.1 = z.1 := Subtype.ext w583515
    refine ⟨z'.2⁻¹ * z.2, Prod.ext h1.symm ?_, fun g hg => ?_⟩
    · show z.2 * (z'.2⁻¹ * z.2)⁻¹ = z'.2
      group
    · have h2 : z.2 * g⁻¹ = z'.2 := congrArg Prod.snd hg
      rw [← h2]
      group

private def w740031 (hb : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ b : w760314 n × ℝ → B.T, (∀ x, v405171 S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧
      ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))) : w871553 n where
  G := B.G
  E := w993481 hC K hK B.G
  q p := p.1.1
  principal := w502364 hC B K hK
  N := B.N
  residual := B.residual
  F := w413885 hC B K hK
  r j p := w993481.mk hC K hK p.1 (p.2 : B.G ⧸ B.N j)
  quotient j := by
    refine ⟨w673027 hC K hK (QuotientGroup.mk : B.G → B.G ⧸ B.N j) fun _ _ => rfl,
      fun p => ?_, fun _ => rfl, fun g e he => ?_⟩
    · obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective p.2
      exact ⟨w993481.mk hC K hK p.1 f, Prod.ext rfl hf⟩
    · have h : ((e.2 * g⁻¹ : B.G) : B.G ⧸ B.N j) = (e.2 : B.G ⧸ B.N j) := congrArg Prod.snd he
      rw [QuotientGroup.eq] at h
      simpa [mul_assoc] using h
  T := B.T
  t₀ := B.low ∅
  c := B.c
  w292255 := B.w292255
  w475532 := B.w475532
  fix S hS hS' := by
    obtain ⟨b, hloc, hper⟩ := hb S hS hS'
    refine ⟨fun p => p.1.2⁻¹ • b (p.1.1, p.2), fun x _ hsep => ?_, fun g e φ => ?_, fun e φ t => ?_⟩
    · have w428092 : map (fun y => w993481.mk hC K hK y (K x.1.1 y • x.1.2)) (𝓝 x.1.1) ×ˢ 𝓝 x.2 =
          map (Prod.map (fun y => w993481.mk hC K hK y (K x.1.1 y • x.1.2)) id) (𝓝 x.1.1 ×ˢ 𝓝 x.2) := by
        rw [← Filter.prod_map_map_eq', Filter.map_id]
      rw [nhds_prod_eq, w987765, w428092, eventually_map, ← nhds_prod_eq]
      filter_upwards [hloc (x.1.1, x.2) hsep] with p hp
      show (K x.1.1 p.1 * x.1.2)⁻¹ • b (p.1, p.2) = x.1.2⁻¹ • b (x.1.1, x.2)
      rw [hp, mul_inv_rev, mul_smul, inv_smul_smul]
    · show (e.2 * g⁻¹)⁻¹ • b (e.1, φ) = g • e.2⁻¹ • b (e.1, φ)
      rw [mul_inv_rev, inv_inv, mul_smul]
    · show B.c t (e.2⁻¹ • b (e.1, φ + 2 * Real.pi)) = B.c t (e.2⁻¹ • b (e.1, φ)) + 1
      rw [hper, ← B.w165163, B.w095699]

theorem w416144 : w274618 := by
  intro hB hC hK d
  obtain ⟨B⟩ := hB d
  obtain ⟨K, hKc, w594884⟩ := hK (d + 2) B
  exact ⟨w740031 hC B K hKc w594884⟩

end w439130.w705092.Order
