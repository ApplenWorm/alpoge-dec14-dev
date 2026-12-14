module
public import P.M90321
public import P.M83547
public import P.M55214
public import P.M06791
public import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w357961.w080701.w063112 w883580.Field
namespace w467794
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w542618 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {V : Fin 2 → w131897 → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.w428852 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.w990484 ω S G n V β q := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, -, w895930⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hQ, hω, -⟩ := id hreg
  obtain ⟨hS, w903318, w817782, hΛ⟩ := id hQ
  have w980083 : Loc (V 0) := hloc 0
  have w319100 : Loc (V 1) := hloc 1
  have w234599 : ∀ m μ, ((c m μ : ℝ≥0) : ℝ) ≤ S := fun m μ => (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hab : ∀ α, w849085 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have w700477 : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact w234599 m μ
  have hst : w263960 ω S n (fun _ => ![a, c]) :=
    ⟨fun P _ => ⟨hab, w700477⟩, by norm_num <;> linarith, hn⟩
  have w795422 := w178017.w463243.v182645 hst h w883580.w467794.w138126
  have w887369 : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ w883580.w467794.w138126.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have w329077 : V ∘ w883580.w467794.w138126.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [w887369, w329077] at w795422
  have w721131 : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → w131897 → ZMod m}, (w369767 fun o α => E α o) →
      w369767 (E 0) ∧ w369767 (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (w546029 (piFinTwoEquiv fun _ => ZMod m))
    have h2 : w369767 (v908891 (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(w250976.1 h2).1, (w250976.1 h2).2.1⟩
  have w313712 : ∀ {Γ : Type} [Fintype Γ] {Z : w131897 → Γ}, w369767 Z → w369767 fun o (_ : Unit) => Z o := by
    intro Γ _ Z w512847
    exact w512847.comp (w546029 (Equiv.funUnique Unit Γ).symm)
  have w446516 : w.w733139 ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [w980083, w319100], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := w895930 P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, w234599 m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (w546029 (w883580.w467794.w138126.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : w.w733139 ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => w980083, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := w895930 P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, w313712 (w721131 hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → w131897 → ZMod ((P : ℕ) ^ n)) (E' : Unit → w131897 → ZMod ((P : ℕ) ^ n)),
      w.w098394 P n (v918804 S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (v908891 (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := w895930 P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (w546029 (w883580.w467794.w138126.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (w733382 (E 1) fun x _ => x)
        (w733382 (v908891 (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → 𝓞 L), (fun _ => p.2 : Unit → ZMod _)))
  have w551031 := w178017.w463243.drop hreg w446516 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) w795422
  have hX : w369767 fun o (_ : Unit) => U o := w313712 hU
  have w006830 : (fun _ : Unit => V 0) = fun α : Unit => w.w623945 β ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [w006830] at w551031
  have w508644 : w263960 ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact w178017.w249892 w508644 hω hX w551031

end w467794
end w883580.Field.v690086
