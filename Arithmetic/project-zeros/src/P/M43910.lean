module

public import P.M26907
public import P.M46758

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w497097.w235113 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B}
    {K₀ Q cH w908345 w402844 w066321 : ℕ} (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (g : ℕ → (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * g (p.1.1.P : ℕ) (R.L' p).w196953 =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P * ∑ c, w761053 L c P * g P c := by
  classical
  open w920300.w913471 in
  have hA : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * g (p.1.1.P : ℕ) (R.L' p).w196953 =
      ∑ q ∈ R.supp with K₀ < (q.1.P : ℕ), w231743.w.w866283 q * g (q.1.P : ℕ) (w552273 q) := by
    rw [w497097.w361913, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_attach R.supp (fun q => if K₀ < (q.1.P : ℕ) then
        w231743.w.w866283 q * g (q.1.P : ℕ) (w552273 q) else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [w363618 p.1 (R.L' p).w196953 (R.L' p).frob]
    · rfl
  have hmaps : ∀ q ∈ R.supp.filter (fun q => K₀ < (q.1.P : ℕ)),
      (q.1.P : ℕ) ∈ (Finset.Iic (R.q₀ ^ 2)).filter (fun P => P.Prime ∧ K₀ < P) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases (R.mem_supp q).1 hq.1 with h | h
    · exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h.2, q.1.P.2, hq.2⟩
    · exact absurd hq.2 (by rw [h]; exact not_lt.2 R.w423972)
  rw [hA, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨w704251, hPprime, hKP⟩ : P ≤ R.q₀ ^ 2 ∧ P.Prime ∧ K₀ < P := by
    rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
  have : Fact P.Prime := ⟨hPprime⟩
  have w926297 : ¬ (P : ℤ) ∣ NumberField.discr L := by
    intro hdvd
    have w713276 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (P : ℤ) ≤ |NumberField.discr L| :=
      Int.le_of_dvd (abs_pos.2 w713276) ((dvd_abs _ _).2 hdvd)
    have h2 := R.w155178
    omega
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) := Nat.finite_of_card_ne_zero (by
    rw [w379014 (L := L) P w926297]; exact Module.finrank_pos.ne')
  have : Fintype (𝓞 L →+* AlgebraicClosure (ZMod P)) := Fintype.ofFinite _
  have hB : ∑ q ∈ (R.supp.filter fun q => K₀ < (q.1.P : ℕ)) with (q.1.P : ℕ) = P,
      w231743.w.w866283 q * g (q.1.P : ℕ) (w552273 q) =
      ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P),
        Real.log P / Fintype.card w231743.w.D * g P (w950633 w926297 ι) := by
    symm
    refine Finset.sum_bij (fun ι _ => (⟨⟨⟨P, hPprime⟩, ι⟩, w926297⟩ : v921748 L)) ?_ ?_ ?_ ?_
    · intro ι _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inl ⟨hKP, w704251⟩), hKP⟩, rfl⟩
    · intro a _ b _ h
      injection h with h1
      injection h1
    · intro q hq
      obtain ⟨⟨P', ι'⟩, hg'⟩ := q
      have hP' : P' = ⟨P, hPprime⟩ := Subtype.ext (Finset.mem_filter.1 hq).2
      subst hP'
      exact ⟨ι', Finset.mem_univ _, rfl⟩
    · intro ι _
      rfl
  rw [hB, ← Finset.mul_sum, w258922 w926297 (g P), Module.finrank_eq_card_basis w231743.w.b]
  have w579870 : (Fintype.card w231743.w.D : ℝ) ≠ 0 := by
    have : 0 < Fintype.card w231743.w.D := by
      rw [← Module.finrank_eq_card_basis w231743.w.b]; exact Module.finrank_pos
    exact_mod_cast this.ne'
  field_simp

end w920300
