module
public import P.M68442
public import P.M99648
public import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 w357961.w080701.w063112
namespace w467794

def w138126 : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

theorem w542618 (w : w178017) {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ} {V : Fin 2 → w131897 → ℤ}
    {q w357067 : ℕ} [NeZero q] (hR : w428852 ω S n V q w357067) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w990484 w ω S G n V q := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, w895930⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, w903318, w817782, hΛ⟩ := id hreg
  have w713276 : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.w654244
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := w713276
  have w463675 : w357067 ≠ 0 := by
    rintro rfl
    exact (w895930 P₀ hP₀).1 (dvd_zero _)
  have w980083 : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have w319100 : Loc (V 1) := by
    have hL := ((w980083.w205776 g).v908891 w980083).comp fun p : ℤ × ℤ => (p.1 - p.2) / (w357067 : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, v908891] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast w463675)]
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
  have w795422 := w178017.w463243.v182645 hst h w138126
  have w887369 : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ w138126.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have w329077 : V ∘ w138126.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [w887369, w329077] at w795422
  have w286148 : ∀ P ∈ ω.S, ∃ E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V ∧ Indep (E 1) (v908891 (V 0) (E 0)) :=
    fun P hP => (w895930 P hP).2
  have w721131 : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → w131897 → ZMod m}, (w369767 fun o α => E α o) →
      w369767 (E 0) ∧ w369767 (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (w546029 (piFinTwoEquiv fun _ => ZMod m))
    have h2 : w369767 (v908891 (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(w250976.1 h2).1, (w250976.1 h2).2.1⟩
  have w313712 : ∀ {m : ℕ} [NeZero m] {Z : w131897 → ZMod m}, w369767 Z → w369767 fun o (_ : Unit) => Z o := by
    intro m _ Z w512847
    exact w512847.comp (w546029 (Equiv.funUnique Unit (ZMod m)).symm)
  have w446516 : w733139 ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [w980083, w319100], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := w286148 P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, w234599 m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (w546029 (w138126.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : w733139 ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => w980083, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := w286148 P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, w313712 (w721131 hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → w131897 → ZMod ((P : ℕ) ^ n)) (E' : Unit → w131897 → ZMod ((P : ℕ) ^ n)),
      w098394 (v918804 S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (v908891 (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := w286148 P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (w546029 (w138126.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (w733382 (E 1) fun x _ => x)
        (w733382 (v908891 (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → ℤ), (fun _ => p.2 : Unit → ZMod _)))
  have w551031 := w178017.w463243.drop hreg w446516 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) w795422
  have hX : w369767 fun o (_ : Unit) => U o := w313712 hU
  have w006830 : (fun _ : Unit => V 0) = fun α : Unit => w136914 ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [w006830] at w551031
  have w508644 : w263960 ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact w178017.w249892 w508644 hX w551031

end w467794
end w883580
