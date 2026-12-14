module
public import P.M04352

@[expose] public section

namespace w387988.w875162.w445806

open w351061 Matrix MvPolynomial

namespace w762925

variable {p : ℕ}

noncomputable def w711596 (u : v864631)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → v864631) : w314900 p → v864631
  | none => u / 2
  | some (false, h, a) => x h a
  | some (true, h, a) => y h a

theorem w672623 (Λ : PeriodPair) (u : v864631)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → v864631) (hu : (u : ℂ) = Λ.g₂)
    (hxy : ∀ h a, (x h a : ℂ) = Λ.weierstrassP (w734033 Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (w734033 Λ h a))
    (P : MvPolynomial (w314900 p) ℤ) :
    ((aeval (w711596 u x y) P : v864631) : ℂ) = aeval (w050872 Λ) P := by
  have w573381 : (fun v => ((w711596 u x y v : v864631) : ℂ)) = w050872 Λ := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp only [w711596, w050872, IntermediateField.coe_div, hu]
      rfl
    · exact (hxy h a).1
    · exact (hxy h a).2
  rw [← w573381]
  exact comp_aeval_apply (w711596 u x y)
    (IntermediateField.val (algebraicClosure ℚ ℂ)).toRingHom.toIntAlgHom P

theorem w921200 (σ : v864631 ≃ₐ[ℚ] v864631) (u : v864631)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → v864631) (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hu : σ u = u) (hg : ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g))
    (P : MvPolynomial (w314900 p) ℤ) :
    σ (aeval (w711596 u x y) P) = aeval (w711596 u x y) (rename (w129967 g) P) := by
  have w573381 : (fun v => σ (w711596 u x y v)) = w711596 u x y ∘ w129967 g := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp [w711596, w129967, hu, map_ofNat]
    · exact (hg h a).1
    · exact (hg h a).2
  rw [aeval_rename, ← w573381]
  exact comp_aeval_apply (w711596 u x y) σ.toAlgHom.toRingHom.toIntAlgHom P

end w762925

open w762925 in
theorem w661194 : w762925 := by
  intro hfix hshift p _ L j Λ A Q N S b a k hL hS
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hL
  set P := w231546 Q S b a k
  have hmem : aeval (w711596 (u : v864631) x y) P ∈ L := by
    refine hfix L _ fun σ w519287 => ?_
    obtain ⟨g, hgA, hunit, hg⟩ := hσ σ w519287
    have hu' : σ (u : v864631) = u := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp w519287 u u.2
    rw [w921200 σ _ x y g hu' hg,
      hshift p Q N S b a k g hunit fun i m => hS i m g hgA hunit]
  exact ⟨⟨_, hmem⟩, w672623 Λ _ x y hu hxy P⟩

end w387988.w875162.w445806
