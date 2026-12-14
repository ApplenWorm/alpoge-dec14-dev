import P.M31198

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.w911996.w276448
open v476208

theorem w427817 {R : Type} [CommRing R] {Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΨ : w575226 1 Ψ) {j : ℕ}
    {y : R⸨X⸩} (hy : w371391 j y) : w371391 j (Ψ y) := by
  obtain ⟨h1, h2⟩ := hΨ (-(j : ℤ)) y hy.2
  refine ⟨?_, h1⟩
  rw [h2, hy.1]
  simp

theorem w598414 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) (h : w707149 a b y z F) : w707149 a b (Ψ y) (Ψ z) F := by
  refine ⟨?_, h.2⟩
  have e : (![Ψ y, Ψ z] : Fin 2 → R⸨X⸩) = fun i => Ψ (![y, z] i) := by
    ext i
    fin_cases i <;> rfl
  rw [e, ← MvPolynomial.comp_aeval_apply, h.1, map_zero]

theorem w923031 (cells : v174840) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ}
    (D' : w569116 L g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hD' : D'.v225906) (hN : D'.v645707)
    (hdisc : ∀ p ∈ w767092 g, O.valuation (D'.c p.1 p.2) < 1) (j : ℕ) (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) :
    ∀ n, (D'.f j).coeff n ∈ O := by
  have w283160 := cells.w930249.w814691 L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hchain : v524605 g D'.ring D'.f := ⟨hN.1, fun i hi => ⟨hmem i, w283160.2.1 i hi.1⟩⟩
  have hw : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1),
      w799828 (O.toSubring : Set L) i ((4 * g + 2) ^ 2) (D'.f i) := by
    intro i hi w w500811
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp only [Nat.cast_zero, zero_sub]
      rw [(w283160.2.1 i hi.1).1]
      exact O.toSubring.one_mem
    · have hp : ((i, (w : ℤ)) : ℕ × ℤ) ∈ w767092 g :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr ⟨show (1 : ℤ) ≤ w by exact_mod_cast hw0,
          show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) by exact_mod_cast w500811⟩⟩
      exact (O.valuation_le_one_iff _).mp (hdisc _ hp).le
  exact fun n => ((cells.w930249.generate L O.toSubring g D' hg hs hD').1 D'.f hchain hw).1 j hj n

theorem w722058 (cells : v174840) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : w569116 O g)
    (D' : w569116 L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hD' : D'.v225906) (hiso : (D.map O.subtype).v463352 D' 1 Φ)
    (j : ℕ) (hj : 2 * g ≤ j) :
    w371391 j (D'.f j) ∧ D'.f j ∈ D'.ring ∧ Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧
      w371391 j (Φ.symm (D'.f j)) := by
  have hmono := (cells.w930249.w814691 L g D' hD').2.1 j hj
  have hmem : D'.f j ∈ D'.ring := Algebra.subset_adjoin (Set.mem_range_self j)
  have hsymm : w575226 1 Φ.symm := by
    have := (((cells.w930249.w700253 L).2 1).2 Φ hiso.1).1
    rwa [inv_one] at this
  refine ⟨hmono, hmem, ?_, w427817 hsymm hmono⟩
  have w455385 := hmem
  rw [← hiso.2] at w455385
  obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.mp w455385
  have hx' : Φ.symm (D'.f j) = x := by
    rw [← hxe]
    simp
  rw [hx']
  exact hx

theorem w131308 (cells : v174840) {L : Type} [Field L] {g : ℕ} (D' : w569116 L g) (hg : 0 < g)
    (hD' : D'.v225906) (Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩) (j : ℕ) (hj : 2 * g ≤ j) :
    ∃ F : MvPolynomial (Fin 2) L, w707149 j (j + 1) (D'.f j) (D'.f (j + 1)) F ∧
      w707149 j (j + 1) (Ψ (D'.f j)) (Ψ (D'.f (j + 1))) F := by
  have w283160 := cells.w930249.w814691 L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hcop : j.Coprime (j + 1) := by simp
  obtain ⟨F, hF⟩ := (cells.w930249.relation L j (j + 1) (D'.f j) (D'.f (j + 1)) (by omega) (by omega) hcop
    (w283160.2.1 j hj) (w283160.2.1 (j + 1) (by omega))).2.2.2 g D' inferInstance hD' (hmem j) (hmem (j + 1))
  exact ⟨F, hF, w598414 Ψ hF⟩

end w439130.w705092.w541206.w911996.w276448
