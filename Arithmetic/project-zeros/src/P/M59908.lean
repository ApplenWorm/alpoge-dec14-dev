module

public import P.M45825

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w033922

open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w474775 (E : w541013 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (w683382 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q)
    (w698149 : ι → w131897 → w778835 E.w.D q') (w568087 : ℕ) (hF : E.w820842 w568087 w683382 m q q' X w698149) (r N : ℕ)
    (hq : q' = N * E.P ^ r) : w225675 (E.w343060 w683382 N X w698149) ≤ 2 * E.Z ^ w568087 := by
  obtain ⟨hm1, w677183, hU, -, -, w132521, w681019, -⟩ := hF
  have hcard : ∀ (n : ℕ) [NeZero n], Fintype.card (w778835 E.w.D n) = n ^ Fintype.card E.w.D := by
    intro n _
    simp only [w778835, Fintype.card_fun, ZMod.card]
  have w755456 : w369767 (fun o => fun b => w698149 b o) :=
    w949131 (E := fun o => fun k => X k o) (E' := fun o => fun b => w698149 b o) hU
  have eA : (fun o => fun k => E.w377375 w683382 X w698149 k o) =
      (fun u : (κ → w778835 E.w.D q) × (ι → w778835 E.w.D q') =>
        fun k => w251105 (E.w.v072991 1) (u.1 k) (-w136914 (E.w.v072991 1) (u.2 (w683382 k)))) ∘
        (fun o => ((fun k => X k o), fun b => w698149 b o)) := rfl
  have w240417 : (fun o => fun b => w909024 (E.w.v072991 1) N (E.w.w623945 1 (w698149 b) o)) =
      (fun t : ι → w778835 E.w.D q' => fun b => w909024 (E.w.v072991 1) N (w136914 (E.w.v072991 1) (t b))) ∘
        (fun o => fun b => w698149 b o) := rfl
  have hA : Loc (fun o => fun k => E.w377375 w683382 X w698149 k o) := by
    rw [eA]; exact Loc.comp hU.1 _
  have hN : Loc (fun o => fun b => w909024 (E.w.v072991 1) N (E.w.w623945 1 (w698149 b) o)) := by
    rw [w240417]; exact Loc.comp w755456.1 _
  have w119855 : H (fun o => fun b => w909024 (E.w.v072991 1) N (E.w.w623945 1 (w698149 b) o)) ≤ E.w874025 ι q' := by
    have hf : w704569 (fun o => fun b => w909024 (E.w.v072991 1) N (E.w.w623945 1 (w698149 b) o)) (fun o => fun b => w698149 b o) := by
      rw [w240417]
      exact fun ω ω' h =>
        congrArg (fun t : ι → w778835 E.w.D q' => fun b => w909024 (E.w.v072991 1) N (w136914 (E.w.v072991 1) (t b))) h
    refine (w899499 w755456.1 hf).trans (le_of_eq ?_)
    rw [w755456.H, w541013.w874025, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have w775326 : H (fun o => fun k => E.w377375 w683382 X w698149 k o) ≤ E.w874025 κ q := by
    obtain ⟨I, hI⟩ := id hA
    rw [w507745 hI]
    refine (w932335.w340130 _).trans (le_of_eq ?_)
    rw [w541013.w874025, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hsq : w225675 (E.w343060 w683382 N X w698149) ^ 2 ≤ 2 * E.Z ^ w568087 := by
    have e : E.w343060 w683382 N X w698149 = w851296 E.w.W (v908891 (fun o => fun b => w909024 (E.w.v072991 1) N (E.w.w623945 1 (w698149 b) o))
        (fun o => fun k => E.w377375 w683382 X w698149 k o)) := rfl
    rw [e, w761826 (Loc.v908891 hN hA)]
    linarith [w011795 hN hA]
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hm1) w677183
  have w806963 : (1 : ℝ) ≤ E.Z ^ w568087 := one_le_pow₀ w081952
  by_contra hc
  push_neg at hc
  have h2 := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * E.Z ^ w568087) hc
  nlinarith

end w920300.w033922

end
