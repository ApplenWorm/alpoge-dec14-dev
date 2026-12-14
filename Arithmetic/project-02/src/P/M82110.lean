import P.M94889

namespace w439130.w705092.w494574.w459383
open w439130.w705092.Order w439130.w705092.v256363

section
variable {d : ℕ} {V : Type}

private theorem w196855 (i : Fin d) : gen i * gen i = (1 : Order.v895175 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem w420163 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.v895175 d) :=
  inv_eq_of_mul_eq_one_right (w196855 i)

private theorem w309017 [DecidableEq V] {e : Sym2 V} (he : e.IsDiag) (w : V) : v388146 e w = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    simp [v256363.v388146]

private theorem w654007 {e : Sym2 V} (he : e.IsDiag) {u w : V} (hu : u ∈ e) (hw : w ∈ e) :
    u = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    rw [Sym2.mem_iff, or_self] at hu hw
    rw [hu, hw]

private theorem w481939 (S : Finset (Fin d)) : v394181 S ∈ v121055 S := by
  unfold v394181 v333374
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

variable [DecidableEq V] [Fintype V] (hW : w014962) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem w535778 (v : V) (g h : Order.v895175 (d + 2)) : v380217 ε v (g * h) = v380217 ε (v380217 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem w109467 (v : V) (g h : Order.v895175 (d + 2)) :
    v809484 ε v (g * h) = v809484 ε v g * v809484 ε (v380217 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem w883942 (v : V) : v380217 ε v 1 = v := (hW d V ε v).2.1

private theorem w329541 (v : V) : v809484 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem w019945 (v : V) (i : Fin (d + 2)) : v380217 ε v (gen i) = v256363.v388146 (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem w090466 (v : V) (i : Fin (d + 2)) :
    v809484 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private theorem w148151 (v : V) (g : Order.v895175 (d + 2)) : v380217 ε v (v809484 ε v g) = v380217 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem w841470 (hS : w256095) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, v556251 ε T v) (w : V) {g g' : Order.v895175 (d + 2)} (hg : g ∈ v121055 T) (hg' : g' ∈ v121055 T)
    (h : v380217 ε w g = v380217 ε w g') : v809484 ε w g = v809484 ε w g' := by
  have w728137 : g' = g * (g⁻¹ * g') := by group
  have w890221 : v380217 ε (v380217 ε w g) (g⁻¹ * g') = v380217 ε w g := by
    rw [← w535778 hW, ← w728137, h]
  have w313712 := hS d V ε T (v380217 ε w g) hε (hT _) (g⁻¹ * g') (mul_mem (inv_mem hg) hg') w890221
  rw [w728137, w109467 hW, w313712, mul_one]

private theorem w889956 (hS : w256095) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, v556251 ε T v) (w : V) : ((fun g => v809484 ε w g) '' (v121055 T : Set (Order.v895175 (d + 2)))).Finite := by
  apply Set.Finite.of_finite_image (f := v380217 ε w) (Set.toFinite _)
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ h
  simp only [w148151 hW] at h
  exact w841470 hW ε hS hε hT w hg hg' h

end

theorem w099267 : w193704 := by
  intro w395860 erase w620653
  unfold w060294 w313642
  intro d D V _ _ j ε ε' w855606 S hclosed w139471 v
  have hW := w395860.w631696
  set T : Finset (Fin (d + 2)) := {i | j i ∈ S} with w954161
  have hε : ∀ i, ¬(ε i).IsDiag := fun i => (w855606.1 i).2
  obtain ⟨π, σ, hgen, -, -, w338499⟩ := erase d D V j ε ε' w855606
  have w413779 : ∀ g ∈ v121055 T, σ g ∈ v121055 S := by
    intro g hg
    refine (Subgroup.closure_le ((v121055 S).comap σ)).2 ?_ hg
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, w954161] at hi
    simp only [SetLike.mem_coe, Subgroup.mem_comap, (hgen i).2]
    exact Subgroup.subset_closure ⟨j i, hi, rfl⟩
  let Inv : Order.v895175 (D + 2) → Prop := fun h =>
    (∃ g ∈ v121055 T, v380217 ε v g = v380217 ε' v h ∧ v809484 ε' v h = σ (v809484 ε v g)) ∨
    ∃ p ∈ S, p ∉ Set.range j ∧ ∃ u ∈ ε' p, ∃ g ∈ v121055 T, v380217 ε v g = u ∧ ∃ g' ∈ v121055 T,
      v380217 ε u g' = v380217 ε' v h ∧ v809484 ε' v h = σ (v809484 ε v g) * gen p * σ (v809484 ε u g')
  have step : ∀ h, Inv h → ∀ i ∈ S, Inv (h * gen i) := by
    intro h hh i hi
    have hdm := w535778 hW ε' v h (gen i)
    have hlm := w109467 hW ε' v h (gen i)
    by_cases hr : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hr
      have hk : gen k ∈ v121055 T := Subgroup.subset_closure ⟨k, by simpa [w954161] using hi, rfl⟩
      have w110546 : v380217 ε' (v380217 ε' v h) (gen (j k)) = v380217 ε (v380217 ε' v h) (gen k) := by
        rw [← (hgen k).2]; exact ((w338499 _).2 _).1
      have w239942 : v809484 ε' (v380217 ε' v h) (gen (j k)) = σ (v809484 ε (v380217 ε' v h) (gen k)) := by
        rw [← (hgen k).2]; exact ((w338499 _).2 _).2
      rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g, hg, hgu, g', hg', hd, hx⟩
      · refine Or.inl ⟨g * gen k, mul_mem hg hk, ?_, ?_⟩
        · rw [w535778 hW, hdm, w110546, hd]
        · rw [hlm, w239942, w109467 hW, map_mul, hx, hd]
      · refine Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g' * gen k, mul_mem hg' hk, ?_, ?_⟩
        · rw [w535778 hW, hdm, w110546, hd]
        · rw [hlm, w239942, w109467 hW, map_mul, hx, hd]
          simp only [mul_assoc]
    · have hdiag := w855606.2 i hr
      have w110546 : v380217 ε' (v380217 ε' v h) (gen i) = v380217 ε' v h := by
        rw [w019945 hW, w309017 hdiag]
      by_cases hm : v380217 ε' v h ∈ ε' i
      · have w239942 : v809484 ε' (v380217 ε' v h) (gen i) = gen i := by simp [w090466 hW, hm]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g,           hg, hgu, g', hg', hd, hx⟩
        · refine Or.inr ⟨i, hi, hr, v380217 ε' v h, hm, g, hg, hd,        1, one_mem _, ?_, ?_⟩
          · rw [w883942 hW, hdm, w110546]
          · rw [hlm, w239942, hx, w329541 hW, map_one, mul_one]
        · have hpi : p = i := w139471 p hp i hi hpr hr u hu (σ g')        (w413779 g' hg')
            (by rw [((w338499 u).2 g').1, hd]; exact hm)
          subst hpi
          have hud : u = v380217 ε' v h := w654007 hdiag                  hu hm
          have w313712 : v809484 ε u g' = 1 := w620653 d V ε T u hε (hclosed u) g' hg' (by rw [hd, hud])
          refine Or.inl ⟨g, hg, ?_, ?_⟩
          · rw [hgu, hdm, w110546, hud]
          · rw [hlm, w239942, hx, w313712, map_one, mul_one, mul_assoc,   w196855, mul_one]
      · have w239942 : v809484 ε' (v380217 ε' v h) (gen i) = 1 := by simp [w090466 hW, hm]
        have he : v809484 ε' v (h * gen i) = v809484 ε' v h := by rw  [hlm, w239942, mul_one]
        have hd' : v380217 ε' v (h * gen i) = v380217 ε' v h := by    rw [hdm, w110546]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu,          g, hg, hgu, g', hg', hd, hx⟩
        · exact Or.inl ⟨g, hg, by rw [hd', hd], by rw [he,            hx]⟩
        · exact Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g',            hg', by rw [hd', hd], by rw [he, hx]⟩
  have hinv : ∀ h ∈ v121055 S, Inv h := by
    intro h hh
    refine Subgroup.closure_induction_right (p := fun h _ => Inv h) ?_ ?_ ?_ hh
    · exact Or.inl ⟨1, one_mem _, by rw [w883942 hW, w883942 hW],
        by rw [w329541 hW, w329541 hW, map_one]⟩
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      exact step x hx i hi
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      rw [w420163]
      exact step x hx i hi
  have hF : (σ '' ((fun g => v809484 ε v g) '' (v121055 T : Set (Order.v895175 (d + 2)))) ∪
      ⋃ p : Fin (D + 2), ⋃ u : V, Set.image2 (fun a b => σ a * gen p * σ b)
        ((fun g => v809484 ε v g) '' (v121055 T : Set (Order.v895175 (d + 2))))
        ((fun g => v809484 ε u g) '' (v121055 T : Set (Order.v895175 (d + 2))))).Finite :=
    ((w889956 hW ε w620653 hε hclosed v).image σ).union
      (Set.finite_iUnion fun _ => Set.finite_iUnion fun u =>
        (w889956 hW ε w620653 hε hclosed v).image2 _ (w889956 hW ε w620653 hε hclosed u))
  by_contra hnc
  refine Set.infinite_range_of_injective ((w395860.chain D V ε' S v).1 hnc).1 (hF.subset ?_)
  rintro _ ⟨n, rfl⟩
  rcases hinv _ (zpow_mem (w481939 S) n) with
    ⟨g, hg, -, hx⟩ | ⟨p, -, -, u, -, g, hg, rfl, g', hg', -, hx⟩
  · exact Or.inl ⟨_, ⟨g, hg, rfl⟩, hx.symm⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨v380217 ε v g,
      ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, hx.symm⟩⟩⟩)

end w439130.w705092.w494574.w459383
