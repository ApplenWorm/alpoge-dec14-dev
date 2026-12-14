module

public import P.M47387
public import P.M25147

@[expose] public section

open MeasureTheory
noncomputable section
namespace w357961
variable {L : Type*} [w694147 L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem w560912.w880964.w727204 {x x' : w560912 L} (h : w560912.w880964 x x') :
    w481926 {S | w560912.w911999 x x' S} := by
  obtain ⟨hb, ht, hs, hi, hc⟩ := h.w426676
  exact ⟨ht, hb, fun a ha b hb => hs ha hb, fun a ha b hb => hi ha hb, fun a ha => hc ha⟩

namespace w481926
variable (h : w481926 𝒟) (C : w420018 Ω L)

@[reducible] def w454229 : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨MeasurableSet.empty, by rw [C.w476128]; exact h.bot,
    by rw [Set.compl_empty, C.w600719]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := ⟨MeasurableSet.iUnion fun n => (hE n).1,
    by rw [C.w644102 fun n => (hE n).1]; exact h.v763523 fun n => (hE n).2.1,
    by rw [Set.compl_iUnion, C.w067334 fun n => (hE n).1.compl]
       exact h.v884146 fun n => (hE n).2.2⟩

theorem w151324 {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (w807418 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.w454229 C] g := by
  refine @measurable_of_Ici ℝ Ω _ _ _ (h.w454229 C) _ _ _ g fun a => ?_
  have hlt : {ω | a ≤ g ω}ᶜ = ⋃ n : ℕ, {ω | -(a - 1 / (n + 1)) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, neg_le_neg_iff]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  change MeasurableSet {ω | a ≤ g ω} ∧ C.cell {ω | a ≤ g ω} ∈ 𝒟 ∧ C.cell {ω | a ≤ g ω}ᶜ ∈ 𝒟
  refine ⟨measurableSet_le measurable_const hg, up a, ?_⟩
  rw [hlt, C.w644102 (E := fun n : ℕ => {ω | -(a - 1 / (n + 1)) ≤ -g ω})
    fun n => measurableSet_le measurable_const hg.neg]
  exact h.v763523 fun n => w807418 _

include h in
theorem w480638 {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (w807418 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟)
    {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have hm : Measurable[h.w454229 C] g :=
    (@measurable_pi_iff Ω J (fun _ => ℝ) (h.w454229 C) _ g).2 fun i =>
      h.w151324 C (measurable_pi_iff.1 hg i) (up i) (w807418 i)
  obtain ⟨-, hc, -⟩ := hm hF
  exact hc
end w481926

end w357961
