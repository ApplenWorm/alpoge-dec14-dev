import P.M03498
import P.M92955

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w105140

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

theorem w718779 (hl : w533583) : Nonempty (w877358 Ω F) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : w030724 Ω F).w059386
  have hm : w345138 Ω [x] := by
    intro u hu c e
    simp only [List.mem_singleton] at hu
    subst hu
    exact hx (e ▸ isAlgebraic_algebraMap c)
  have hd := ((hl Ω F).2.2 x hm).2
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : w269440 Ω ({1, x} : Finset F) = 0 := Finsupp.ext fun P => (IsEmpty.false P).elim
  rw [h0] at hd
  simp [v211053.v957260] at hd

theorem w884945 (hb : Base) (hl : w533583) (E : v211053 Ω F)
    (hE : 2 * (w236986 Ω F : ℤ) ≤ E.v957260) :
    ∃ S₀ : Finset F, w534867 S₀ ∧ Submodule.span Ω (S₀ : Set F) = w169090 Ω E ∧
      w269440 Ω S₀ = E := by
  have := hb.1.w581873 Ω F E
  have hiff := hb.1.w335429 Ω F
  obtain ⟨P₀⟩ := w718779 (Ω := Ω) (F := F) hl
  set b := Module.finBasis Ω (w169090 Ω E)
  set S₀ : Finset F := Finset.univ.image fun i => ((b i : w169090 Ω E) : F) with w209012
  have hmem : ∀ s ∈ S₀, s ∈ w169090 Ω E := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact (b i).2
  have w477261 : Submodule.span Ω (S₀ : Set F) = w169090 Ω E := by
    apply le_antisymm (Submodule.span_le.2 hmem)
    intro f hf
    have h1 : (⟨f, hf⟩ : w169090 Ω E) ∈ Submodule.span Ω (Set.range b) := by
      rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (w169090 Ω E).subtype) h1
    rw [← Submodule.span_image] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hrank := (hb.1.w905596 Ω F E P₀ hE)
  have hnz : w534867 S₀ := by
    have hpos : 0 < Module.finrank Ω (w169090 Ω E) := by omega
    let i : Fin (Module.finrank Ω (w169090 Ω E)) := ⟨0, hpos⟩
    refine ⟨(b i : F), Finset.mem_image_of_mem _ (Finset.mem_univ i), fun h => b.ne_zero i ?_⟩
    exact Subtype.ext h
  refine ⟨S₀, hnz, w477261, ?_⟩
  obtain ⟨w257914, -, w800715⟩ := (hl Ω F).1 S₀ hnz
  ext P
  apply le_antisymm
  · obtain ⟨s, hs, hs0, w472461⟩ := (w800715 P).2
    rcases (hiff E s).1 (hmem s hs) P with h | h
    · exact absurd h hs0
    · omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : ∀ s ∈ S₀, s ∈ w169090 Ω (E - Finsupp.single P 1) := by
      intro s hs
      refine (hiff _ s).2 fun P' => ?_
      rcases eq_or_ne P' P with rfl | w713276
      · rcases (hiff _ s).1 (w257914 s hs) P' with h | h
        · exact Or.inl h
        · right
          simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
          omega
      · rcases (hiff E s).1 (hmem s hs) P' with h | h
        · exact Or.inl h
        · right
          simpa [Finsupp.single_apply, w713276.symm] using h
    have := hb.1.w581873 Ω F (E - Finsupp.single P 1)
    have hle : w169090 Ω E ≤ w169090 Ω (E - Finsupp.single P 1) := w477261 ▸ Submodule.span_le.2 hsub
    have h1 := Submodule.finrank_mono hle
    have h2 := hb.1.w905596 Ω F E P hE
    omega

end w105140

theorem w105140 : w980227 := by
  intro hb hl Ω F _ _ _ _ J _ S hS
  obtain ⟨P⟩ := w105140.w718779 (Ω := Ω) (F := F) hl
  have hsum : 0 ≤ ∑ j, (w269440 Ω (S j)).v957260 := Finset.sum_nonneg fun j _ => (hS j).2.le
  have hE : v211053.v957260 (Finsupp.single P (2 * (w236986 Ω F : ℤ) + ∑ j, (w269440 Ω (S j)).v957260) :
      v211053 Ω F) = 2 * (w236986 Ω F : ℤ) + ∑ j, (w269440 Ω (S j)).v957260 := w221478 _ _
  obtain ⟨S₀, hnz, w477261, w672845⟩ := w105140.w884945 hb hl _ (by rw [hE]; omega)
  refine ⟨S₀, fun j => ⟨hnz, (hS j).1, by rw [w672845, w477261], (hS j).2, ?_⟩⟩
  rw [w672845, hE]
  have := Finset.single_le_sum (f := fun j => (w269440 Ω (S j)).v957260)
    (fun j _ => (hS j).2.le) (Finset.mem_univ j)
  omega

end w439130.w893729.w657597
