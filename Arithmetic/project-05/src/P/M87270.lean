module
public import P.M45519
public import P.M55468

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655

private theorem w724674 {G : ℕ → ℕ} (hG : w767388 G) (w094007 : w564646 G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, w854558 m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (w698149 : ι → E) (hspec : w309589 E W w698149)
    (hrel : ∀ h : MvPolynomial ι ℤ, v992012 (G^[50] m) h → aeval w698149 h = 0 → aeval W h = 0)
    (σ : E →+* E) (a b : κ → ι) (hab : ∀ j, w698149 (b j) = σ (w698149 (a j))) : w440010 (W ∘ a) (W ∘ b) := by
  let B : w198150 := { K := Ω₁, τ := T', y := fun t => W t, indep := hind }
  refine w094007 B m κ (W ∘ a) ⟨hcard, hκ, fun j => hsize (a j)⟩ Ω₁ (W ∘ b) fun h hb h0 => ?_
  have h1 : aeval (w698149 ∘ a) h = 0 := by
    have e1 : aeval W (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (W ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    have e2 : aeval w698149 (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (w698149 ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    rw [← e2]
    exact hspec _ (by rw [e1, h0])
  have h2 : aeval (w698149 ∘ b) h = 0 := by
    have e : (w698149 ∘ b) = fun j => σ.toIntAlgHom ((w698149 ∘ a) j) := funext fun j => hab j
    rw [e, ← MvPolynomial.comp_aeval_apply]
    simp [h1]
  have h3 := hrel (rename b h) ((hb.mono (hG.w324033 (by norm_num : 1 ≤ 50) le_rfl)).rename b)
    (by rw [aeval_rename]; exact h2)
  rwa [aeval_rename] at h3

theorem w083346 {G : ℕ → ℕ} (hG : w767388 G) (w094007 : w564646 G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, w854558 m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (w698149 : ι → E) (hspec : w309589 E W w698149)
    (hrel : ∀ h : MvPolynomial ι ℤ, v992012 (G^[50] m) h → aeval w698149 h = 0 → aeval W h = 0)
    (σ : E ≃+* E) (a b : κ → ι) (hab : ∀ j, w698149 (b j) = σ (w698149 (a j))) :
    ∃ s : Ω₁ ≃+* Ω₁, ∀ j, s (W (a j)) = W (b j) :=
  w007338 (W ∘ a) (W ∘ b)
    (w724674 hG w094007 W T' hind m hsize hcard hκ w698149 hspec hrel σ a b hab)
    (w724674 hG w094007 W T' hind m hsize hcard hκ w698149 hspec hrel σ.symm.toRingHom b a fun j => by
      rw [hab j]; simp)

end w387988.w430892.w642734
