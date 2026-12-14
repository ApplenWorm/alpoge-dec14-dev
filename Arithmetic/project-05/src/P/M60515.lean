module
public import P.M29544
public import P.M04861

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

namespace w346057

def w355885 {F : Type} [Field F] [NumberField F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : v178736 ρ) (ω : w473788 ρ) (G : ω.w606158) (hs : ω.v862333) (hc : ω.v556251) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] : w192698 where
  k := F
  r := r
  ι := ι
  ρ := ρ
  homogeneous := hρ
  ω := ω
  G := G
  spanning := hs
  closed := hc
  E := E

theorem w587165 {F : Type} [Field F] [NumberField F] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : v178736 ρ) (ω : w473788 ρ) (G : ω.w606158) (hs : ω.v862333) (hc : ω.v556251) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F) :
    (w355885 hρ ω G hs hc E).w050137 (Sum.elim ρ σ) ω.c := by
  let S := w355885 hρ ω G hs hc E
  refine ⟨fun (a i : Fin S.ω.g) => if a = i then (1 : S.E) else 0, fun L _ _ _ _ o x ho hx w689345 => ?_⟩
  have w660186 : S.ω.w402805 o x := ⟨ho, hx, fun i => w689345 (Sum.inl i)⟩
  refine ⟨w660186, fun D => ⟨fun a => ?_, fun i b hb => ?_⟩⟩
  · symm
    refine (Fintype.sum_eq_single a fun b hb => ?_).trans ?_
    · have h : ¬ a = b := fun h => hb h.symm
      simp only [h, if_false, zero_smul]
    · simp only [if_true, one_smul]
      rfl
  · exact w473788.w741879 S.homogeneous w660186 hb i (D.restrictScalars S.k)

end w346057

open w346057 in
theorem w389673 : w346057 := by
  intro G hG g F _ _ r ι ι' _ _ ρ hρ ω w265480 hs hc σ hσ hcard w457600 w274796 E _ _ _ z P hP w365465
  have hσ' : v178736 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [hρ i, hσ i]
  have w439582 : Fintype.card (ι ⊕ ι') + r + ω.g ≤ g := by
    rw [Fintype.card_sum]; omega
  have hd : ∀ i, (Sum.elim ρ σ i).totalDegree ≤ g := by
    rintro (i | i)
    exacts [w457600 i, w274796 i]
  have hcd : ∀ a b l, (ω.c a b l).totalDegree ≤ g := fun a b l =>
    ((ω.homogeneous a b l).totalDegree_le).trans (by omega)
  have hon : P.w662836 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [P.2.1 i, w365465 i]
  rcases hG (w355885 hρ ω w265480 hs hc E) g ω.g (ι ⊕ ι') (Sum.elim ρ σ) ω.c hσ' (w587165 hρ ω w265480 hs hc E σ) w439582
    hd hcd z P hP hon with ⟨H, hH, w767865⟩ | h
  · exact Or.inl ⟨H, hH, fun b hb i => w767865 b hb (Sum.inr i)⟩
  · refine Or.inr (h.trans (le_of_eq ?_))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w300917, add_assoc]
    rfl

end w387988.w430892
