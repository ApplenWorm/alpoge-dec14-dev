module
public import P.M26792
public import P.M80765
public import P.M11148
public import P.M60577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w481681
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

theorem w917052 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]

open Classical in
theorem w276961 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ}
    {ζ : ℝ} (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes}
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.w231743 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {S t e : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 (v908891 (E 0) (E 1)))
    {G : Subgroup w328301} [Fintype G] {ε₁ δ' δ η w009972 ζ' : ℝ}
    (F : v893965.w862803 (w.sys P h7) n (E 0) (T.w311448 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om (w.w451229 Y N') G
      (T.w440205 β P n (w.w481891 Y S) k) (w.w716396 β (H' := w.w481891 Y S)) (w.w967804 β (H' := w.w481891 Y S))
      (T.w900871 β P (H' := w.w481891 Y S)) (T.v276258 P n) (T.v080436 β N') ε₁ δ' δ S η w009972 ζ' (1 / (w.w481891 Y S : ℝ)))
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ w.w481891 Y S)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (w115161 : ∀ b : Bool × (w.D → Fin (w.w481891 Y S)),
      NumberField.house ((T.v272779 (w.w716396 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (w561876 : ∀ b : Bool × (w.D → Fin (w.w481891 Y S)), T.v272779 (w.w716396 β b) ≠ 0)
    (w787951 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.w481891 Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (w031684 : (k : ℝ) * (k + 1) / w.w481891 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × (w.D → Fin (w.w481891 Y S))) × G =>
        ¬ (T.w226157 β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ w115161 w561876 x).w767388 P).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin (w.w481891 Y S))) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × (w.D → Fin (w.w481891 Y S))) × G,
        if (T.w226157 β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ w115161 w561876 x).w767388 P then
          dist ((T.w226157 β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ w115161 w561876 x).w747386 P
              (w.A.res P) (w.v886128.v896483 P n ![om, om] E))
            (w.v886128.v896483 P n ![w883580.w321511 (w610601 t ((k : ℝ) * t)) e om, w883580.w136937 e om] E)
        else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin (w.w481891 Y S))) × G) ≤ S⁻¹ ^ 8 := by
  classical
  set H' := w.w481891 Y S with w837062
  set w218667 := T.w226157 (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ w115161 w561876 with w252782
  set w705812 : (Fin k → (Bool × (w.D → Fin H')) × G) → Prop := fun x =>
    w618067 (v893965.w102199 (P : ℕ) (T.v276258 P n ∘ w.w716396 β) G) (v893965.w739813 (P : ℕ) (T.w440205 β P n H' k)) x
    with w536993
  have w553870 : ∀ x, w705812 x → (w218667 x).w767388 P := fun x hx =>
    (T.w182490 β hY hN hD hk hθ hθ₁ w115161 w561876 hIn hP hn F.lifts.off x).2
      (by rw [T.w974163 β hk hx]; exact hx)
  have w531659 := v893965.w345553 (G := G) (k := k) F.lifts.atom F.lifts.off
  have := F.lifts.w825256
  have w773853 : (0 : ℝ) < Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := by
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have w190203 : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have w094685 : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right w190203 hS2
      _ ≤ S⁻¹ ^ 8 / 2 := w031684
  have w010421 : ((Finset.univ.filter fun x => ¬ w705812 x).card : ℝ) /
      Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤ (k : ℝ) * (k + 1) / H' := by
    refine w531659.trans (le_of_eq ?_)
    rw [mul_one_div]
  have w487421 : ((Finset.univ.filter fun x => ¬ (w218667 x).w767388 P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ w705812 x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (w553870 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (w218667 x).w767388 P).card : ℝ) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)
        ≤ (Finset.univ.filter fun x => ¬ w705812 x).card / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) :=
          div_le_div_of_nonneg_right w487421 w773853.le
      _ ≤ (k : ℝ) * (k + 1) / H' := w010421
      _ ≤ S⁻¹ ^ 8 := by have : (0 : ℝ) ≤ S⁻¹ ^ 8 := by positivity
                        linarith
  · have hi₀ : i₀ ≤ n := by
      have h1 := F.hyps.w917391
      have h2 : (0 : ℝ) < 1 / (2 * e) := by have := F.hyps.w126749; positivity
      exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
    have hom : w849085 n om := w883580.Cone.w329844.w650086 F.hyps.w321324 hi₀
    have hst := w883580.w957514.w028869 F.hyps
    set w276290 := w255659 (w.sys P h7) n (w883580.w154282.w218785 t ((k : ℝ) * t) e om) (E 0) ⊞₂
      w255659 (w.sys P h7) n (w883580.w154282.w356057 e om) (T.w311448 P n (E 1)) with w080178
    have w291635 : w.v886128.v896483 P n ![w883580.w321511 (w610601 t ((k : ℝ) * t)) e om, w883580.w136937 e om] E =
        (w.core P).v133105 w276290 := by
      rw [T.w667503 h7 hIn hP hn hst.1 hst.2 hE, w080178, (w.core P).w046540]
      rfl
    set d : (Fin k → (Bool × (w.D → Fin H')) × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (w504988 (P : ℕ) (v893965.w102199 (P : ℕ) (T.v276258 P n ∘ w.w716396 β) G)
          (v893965.w733407 (w.sys P h7) n om (E 0) (T.w311448 P n (E 1)) t e (w.w451229 Y N') G (T.v080436 β N' ∘ w.w716396 β))
            y).v892529 ((0 : w702044 (P : ℕ)) : OnePoint (w702044 (P : ℕ)))) w276290 with hd
    have w424931 : ∀ x, (w218667 x).w767388 P → dist ((w218667 x).w747386 P (w.A.res P) (w.v886128.v896483 P n ![om, om] E))
        (w.v886128.v896483 P n ![w883580.w321511 (w610601 t ((k : ℝ) * t)) e om, w883580.w136937 e om] E) =
          d (T.w400846 β hk x) := by
      intro x hx
      rw [w252782, T.w333719 β h7 hIn hP hn hom hE hY hN hD hk hθ hθ₁ w115161 w561876 x hx, w291635,
        (w.core P).w188693.dist_eq]
    have w347446 : ∀ y, d y ≤ 20 * S ^ 2 := fun y => v893965.w034479 F y
    have w579870 : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have w264161 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have w220495 : ∀ x, (if (w218667 x).w767388 P then dist ((w218667 x).w747386 P (w.A.res P) (w.v886128.v896483 P n ![om, om] E))
        (w.v886128.v896483 P n ![w883580.w321511 (w610601 t ((k : ℝ) * t)) e om, w883580.w136937 e om] E) else 0) ≤
        (if w705812 x then d x else 0) + (if w705812 x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (w218667 x).w767388 P <;> by_cases hx : w705812 x
      · rw [if_pos hg, if_pos hx, if_pos hx, w424931 x hg, T.w974163 β hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, w424931 x hg, zero_add]; exact w347446 _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact w579870 x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact w264161
    have hsum := Finset.sum_le_sum fun x
      (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × (w.D → Fin H')) × G))) => w220495 x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × (w.D → Fin H')) × G, if w705812 x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ w705812 x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have w359813 := v893965.w650813 F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at w359813
    have hj := w917052 (fun x => if w705812 x then d x else 0)
      (fun x => by by_cases hx : w705812 x <;> simp only [hx, if_true, if_false] <;> [exact w579870 x; exact le_rfl])
    have hsq : ∀ x, (if w705812 x then d x else 0) ^ 2 = if w705812 x then d x ^ 2 else 0 := fun x => by
      by_cases hx : w705812 x <;> simp [hx]
    simp only [hsq] at hj
    have e1 : (10 : ℝ) ^ 6 * S ^ 4 * (δ + ζ' + 1 / (k : ℝ) + 1 / t + (k : ℝ) ^ 3 * (1 / (H' : ℝ))) =
        10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H') := by ring
    have hA : (∑ x, if w705812 x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤
        S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans w787951)
      rw [← e1]
      exact w359813
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ w705812 x).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ w705812 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left w010421 w264161
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := w031684
    calc _ ≤ ((∑ x, if w705812 x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ w705812 x).card) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := div_le_div_of_nonneg_right hsum w773853.le
      _ = (∑ x, if w705812 x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ w705812 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring

end w883580.Field.v690086.w481681
