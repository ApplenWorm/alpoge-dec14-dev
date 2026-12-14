import P.M31198
import P.M86224
import P.M86603
import P.M82235
import P.M53934
import P.M32458

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w541206.w911996
open v476208

private lemma w819176 (cells : v174840) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : w569116 O g)
    (D' : w569116 L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hg : 0 < g) (hs : IsUnit (small g : O))
    (hD' : D'.v225906) (hN : D'.v645707) (hiso : (D.map O.subtype).v463352 D' 1 Φ)
    (hdisc : ∀ p ∈ w767092 g, O.valuation (D'.c p.1 p.2) < 1) :
    ∃ F : ℕ → MvPolynomial (Fin 2) L,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧ w371391 j (Φ.symm (D'.f j))) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g),
        w707149 j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
          ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1 := by
  classical
  have w331450 : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ, 0 < w → w ≤ (4 * g + 2) ^ 2 →
      O.valuation ((D'.f i).coeff ((w : ℤ) - i)) < 1 := fun i hi w hw hw' =>
    hdisc (i, (w : ℤ)) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi,
      Finset.mem_Icc.mpr ⟨by show (1 : ℤ) ≤ w; exact_mod_cast hw,
        by show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ); exact_mod_cast hw'⟩⟩)
  let Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩ := Φ.symm
  let F : ℕ → MvPolynomial (Fin 2) L := fun j =>
    if h : 2 * g ≤ j then Classical.choose (w276448.w131308 cells D' hg hD' Ψ j h) else 0
  have w633061 : ∀ j (h : 2 * g ≤ j), w707149 j (j + 1) (D'.f j) (D'.f (j + 1)) (F j) ∧
      w707149 j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) := by
    intro j h
    have := Classical.choose_spec (w276448.w131308 cells D' hg hD' Ψ j h)
    simp only [F, h, ↓reduceDIte]
    exact this
  refine ⟨F, fun j hj => ?_, fun j hj => ?_⟩
  · have := w276448.w722058 cells O D D' Φ hD' hiso j hj.1
    exact ⟨this.2.2.1, this.2.2.2⟩
  · obtain ⟨h1, h2⟩ := w633061 j hj.1
    obtain ⟨w110581, w246939⟩ := hj
    have hj1 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨w110581, by omega⟩
    have hj2 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    have hab : j * (j + 1) ≤ (4 * g + 2) ^ 2 := by nlinarith
    have w387345 := w752407.w339129 cells.w930249.w700253 cells.w930249.relation O j (j + 1)
      (D'.f j) (D'.f (j + 1)) (F j) (by omega) (by omega) (by simp)
      (w276448.w722058 cells O D D' Φ hD' hiso j w110581).1
      (w276448.w722058 cells O D D' Φ hD' hiso (j + 1) (by omega)).1
      (w276448.w923031 cells O D' hg hs hD' hN hdisc j hj1)
      (w276448.w923031 cells O D' hg hs hD' hN hdisc (j + 1) hj2)
      (fun w hw hw' => w331450 j hj1 w hw (hw'.trans hab))
      (fun w hw hw' => w331450 (j + 1) hj2 w hw (hw'.trans hab)) h1
    exact ⟨h2, w387345.1, w387345.2⟩

theorem w808933 : w686617 := by
  intro cells w518406 w290733 L _ O g D D' Φ hg hs hD hD' hN hiso hdisc
  obtain ⟨F, hY, hF⟩ := w819176 cells O D D' Φ hg hs hD' hN hiso hdisc
  have w406475 := w985002.w939481 O D (fun j => Φ.symm (D'.f j)) F cells w518406 w290733 hg hs hD hY hF
  obtain ⟨Z, w512847, hrel⟩ := w520771.w365932 O cells D hD (fun j => Φ.symm (D'.f j)) hY w406475 F hF
  exact w047029.w591062 _ (w520771.v635489 O hs) Z w512847 hrel

end w439130.w705092.w541206.w911996
