module
public import P.M33057
public import P.M51302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w022487

private theorem w962403 (w : w178017 L) : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem w597227 (w : w178017 L) {ω : v052466} (hω : w.w231743 ω) (f : v921748 L → ℝ) (hf : ∀ q, 0 ≤ f q)
    {B K : ℝ} (hK : 0 < K) (hB : ∀ T : Finset (v921748 L), ∑ q ∈ T, f q * w.w866283 q ≤ B) :
    ω.w953472 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.w467740, f (w.w526876 P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.w467740 then f (w.w526876 P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := w962403 w
  have hT := hB (ω.S.attach.image fun P => w.w526876 P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : v921748 L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.w526876 P.1 (hω P.2)) * w.w866283 (w.w526876 P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), w883580.Field.Ext.w866283, w178017.w526876]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine v052466.w953472.mono ω (v052466.w965994 ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

private theorem w813966 (n : ℕ) : Real.log ((max n 1 : ℕ) : ℝ) = Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [max_eq_left h]

private theorem w080649 {x : ℤ} {H : ℕ} (hx : |x| ≤ (H : ℤ)) :
    NumberField.house (((x : 𝓞 L)) : L) ≤ (H : ℝ) := by
  have hc : (((x : 𝓞 L)) : L) = (x : L) := by push_cast; rfl
  rw [hc, NumberField.house_intCast]
  exact_mod_cast hx

end w022487

open w022487 in
theorem w613624 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {k : ℕ} (E : w.w555175 k) (Q : ℕ) {M : ℝ}
    (hM : w.w113777 w.w809109 E (Q + k) ≤ M) :
    ω.w953472 (((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.w492462 : ℝ) + 1) * M) / ω.Λ)) fun P =>
      ∀ hP : P ∈ w.w467740, ∀ E' : w904492.v999155 (w.A.res P).M k, E.w540751 (w.w526876 P hP) E' →
        dist (w.v040221 P ((E.h w.W.mass).v892529 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).v892529 (((Q : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.v040221 P ((E.h w.W.mass).v892529 ((-((v : ℕ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).v892529 ((-((v : ℕ) : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1 := by
  classical
  have w181890 : (0 : ℝ) ≤ (E.w492462 : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.w492462 : ℝ) + 1)) with w423438
  have w541066 : 0 < K := by rw [w423438]; positivity
  set Hp : ℕ := max (Q + k) 1 with hHp
  have w615317 : 1 ≤ Hp := le_max_right _ _
  have hMb : w.w113777 w.w809109 E Hp ≤ M := by
    have he : w.w113777 w.w809109 E Hp = w.w113777 w.w809109 E (Q + k) := by
      simp only [hHp, v166225.w113777, w813966]
    rw [he]
    exact hM
  let pt : Option (Fin k) → ℤ := fun o => match o with
    | none => (Q : ℤ)
    | some v => -((v : ℕ) : ℤ)
  have w167635 : ∀ o, |pt o| ≤ (Hp : ℤ) := by
    intro o
    have h1 : ((Q + k : ℕ) : ℤ) ≤ (Hp : ℤ) := by exact_mod_cast le_max_left (Q + k) 1
    cases o with
    | none =>
      simp only [pt, Nat.abs_cast]
      push_cast at h1
      omega
    | some v =>
      simp only [pt, abs_neg, Nat.abs_cast]
      have w573381 := v.isLt
      push_cast at h1
      omega
  have h1 : |(1 : ℤ)| ≤ (Hp : ℤ) := by rw [abs_one]; exact_mod_cast w615317
  have key : ∀ o : Option (Fin k), ω.w953472 ((Fintype.card w.D : ℝ) * (4 * ((E.w492462 : ℝ) + 1) * M) / ω.Λ) fun P =>
      ∀ hP : P ∈ w.w467740, ∀ E' : w904492.v999155 (w.A.res P).M k, E.w540751 (w.w526876 P hP) E' →
        dist (w.v040221 P ((E.h w.W.mass).v892529 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).v892529 (((pt o : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1 := by
    intro o
    have hp0 : ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
      intro h
      have h2 := congrArg Prod.snd h
      simp at h2
    obtain ⟨-, -, err, w801486, w715613, hdist⟩ := w.w949725.node E ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) Hp hp0
      w615317 (w080649 (w167635 o)) (w080649 h1)
    have hm := w597227 w hω err w801486 w541066 fun T => (w715613 T).trans hMb
    refine v052466.w953472.mono ω hm (le_of_eq ?_) ?_
    · rw [w423438]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.w077387
      have h4 : (4 * ((E.w492462 : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP hSp E' w745764
      have w713276 : ((w.w526876 P hSp).1.ι (((pt o : ℤ) : 𝓞 L)), (w.w526876 P hSp).1.ι (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
        intro h
        have h2 := congrArg Prod.snd h
        simp at h2
      have h2 := hdist (w.w526876 P hSp) E' w745764 w713276
      have hc1 : (((pt o : ℤ) : 𝓞 L) : L) = ((pt o : ℤ) : L) := by push_cast; rfl
      have w009678 : (((1 : ℤ) : 𝓞 L) : L) = ((1 : ℤ) : L) := by push_cast; rfl
      have hi1 : (w.w526876 P hSp).1.ι (((pt o : ℤ) : 𝓞 L)) = ((pt o : ℤ) : w637941 P) := map_intCast _ _
      have w264240 : (w.w526876 P hSp).1.ι (((1 : ℤ) : 𝓞 L)) = ((1 : ℤ) : w637941 P) := map_intCast _ _
      dsimp only at h2
      rw [hc1, w009678, hi1, w264240] at h2
      have w418967 : w.v040221 P ((E.h w.W.mass).v892529 (((pt o : ℤ) : L), ((1 : ℤ) : L))) =
          w.w420401 (w.w526876 P hSp) (E.v565840.v892529 (((pt o : ℤ) : L), ((1 : ℤ) : L))) := by
        simp only [w178017.v040221, dif_pos hSp]
        rfl
      rw [w418967]
      have hlt : 4 * (E.w492462 : ℝ) * err (w.w526876 P hSp) < 1 := by
        have hP' := hP hSp
        have w860464 : 4 * (E.w492462 : ℝ) * err (w.w526876 P hSp) ≤ 4 * (E.w492462 : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP'.le (by positivity)
        have h3 : 4 * (E.w492462 : ℝ) * K < 1 := by
          rw [w423438]
          have hpos : (0 : ℝ) < 4 * ((E.w492462 : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hsq : dist (w.w420401 (w.w526876 P hSp) (E.v565840.v892529 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).v892529 (((pt o : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ^ 2 ≤ 1 :=
        (lt_of_le_of_lt h2 hlt).le
      exact (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 hsq
  have w264725 := v052466.w600634 ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => (Fintype.card w.D : ℝ) * (4 * ((E.w492462 : ℝ) + 1) * M) / ω.Λ) _ (fun o _ => key o)
  refine v052466.w953472.mono ω w264725 (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP hSp E' w745764
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) hSp E' w745764
    · simpa [pt] using hP (some v) (Finset.mem_univ _) hSp E' w745764

end w883580.Field.v690086
