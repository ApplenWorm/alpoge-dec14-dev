import P.M36065
import P.M54676

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w918523 : w132836 := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R hS hq
  have nd : ∀ β, β ∈ E ∨ S.w224517 β ∈ E → β ∈ S.v259673 := fun β hβ =>
    hβ.elim (fun h => (hE _ h).1) fun h => S.w093545.mp (hE _ h).1
  have d0 : ∀ β, β ∈ E ∨ S.w224517 β ∈ E → S.d β.1 = 0 := fun β hβ => ((hq β (nd β hβ)).mp hβ).1
  have v2 : ∀ β, β ∈ E ∨ S.w224517 β ∈ E → S'.val (e.ι β.1) = 2 := fun β hβ => by
    have h1 := (h L S).1 β.1
    rw [d0 β hβ, (hS _).2 (d0 β hβ)] at h1
    rw [R.val]
    omega
  have nb : ∀ β, (∃ ε ∈ E, (β = ε ∨ β = S.w224517 ε) ∧ (S'.w224517 (e.up β)).1 = new ε) ∨
      (¬(β ∈ E ∨ S.w224517 β ∈ E) ∧ (S'.w224517 (e.up β)).1 = e.ι (S.w224517 β).1) := by
    intro β
    by_cases h1 : β ∈ E
    · exact .inl ⟨β, h1, .inl rfl, (R.cut β h1).1⟩
    by_cases h2 : S.w224517 β ∈ E
    · exact .inl ⟨_, h2, .inr (S.w460929 β).symm, by simpa [S.w460929] using (R.cut _ h2).2⟩
    · exact .inr ⟨not_or.mpr ⟨h1, h2⟩, by rw [R.keep β h1 h2, e.fst]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨β, rfl, hβ⟩, rfl⟩
    exact ⟨(e.w236986 _).trans ((hS _).2 (d0 β hβ)), .inr (v2 β hβ)⟩
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ ⟨_, ⟨δ, rfl, hδ⟩, h2⟩
    obtain ⟨β, rfl⟩ := e.w069986 β' _ h1.symm
    rcases nb β with ⟨ε, hε, -, h3⟩ | ⟨h3, h4⟩
    · exact (R.w215328 ε hε).1 _ (h2.trans h3)
    · refine h3 ((hq β ((R.nodes β).mp hn)).mpr ⟨?_, ?_⟩)
      · rw [← e.ι.injective (h1.trans (e.fst β))]
        exact d0 γ hγ
      · rw [← e.ι.injective (h2.trans h4)]
        exact d0 δ hδ
  · rintro β' hn ⟨_, ⟨γ, rfl, hγ⟩, h1⟩ - hf
    obtain ⟨f1, f2, -, w207706⟩ := (h L S').2.2.2.1 β' hn (h1 ▸ v2 γ hγ)
    have h2 := (w207706 _ (S'.w093545.mpr f1)).mpr (.inr rfl)
    obtain ⟨γ₁, g1⟩ := e.w069986 _ _ h1.symm
    obtain ⟨γ₂, g2⟩ := e.w069986 _ _ (h2.trans h1.symm)
    have ne : γ₂ ≠ γ₁ := fun h => f2 (S'.w818513 (by rw [← g1, ← g2, h]))
    have w118672 : γ₂.1 = γ₁.1 := e.ι.injective (by rw [← e.fst, ← e.fst, g1, g2, h2])
    have h3 := (w207706 (e.up γ) ((R.nodes γ).mpr (nd γ hγ))).mp ((e.fst γ).trans h1)
    rw [← g1, ← g2] at h3
    have h4 : (S'.w224517 (e.up γ₂)).1 = (S'.w224517 (e.up γ₁)).1 := by rw [g1, g2, S'.w460929, S'.w460929, hf]
    rcases nb γ₁ with ⟨ε, hε, a1, a2⟩ | ⟨a1, a2⟩ <;> rcases nb γ₂ with ⟨ε', hε', w747348, w583709⟩ | ⟨w747348, w583709⟩
    · obtain rfl : ε' = ε := R.inj hε' hε (by rw [← a2, ← w583709, h4])
      have w163234 := S.other ε' (S.w842525.mp (hE _ hε).1)
      rcases a1 with rfl | rfl <;> rcases w747348 with rfl | rfl
      exacts [ne rfl, w163234 w118672, w163234 w118672.symm, ne rfl]
    · exact (R.w215328 ε hε).1 _ (by rw [← a2, ← w583709, h4])
    · exact (R.w215328 ε' hε').1 _ (by rw [← a2, ← w583709, h4])
    · rcases h3 with h3 | h3
      exacts [a1 (e.up.injective h3 ▸ hγ), w747348 (e.up.injective h3 ▸ hγ)]

end w439130.w902588.w281130
