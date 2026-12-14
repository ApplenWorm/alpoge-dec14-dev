module
public import P.M16869

@[expose] public section

noncomputable section
namespace w439130.V.v801307
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217
open w439130.v896959 (w168457 w627752)

private theorem w166390 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    w271546 p (fun _ : ν => n) K 1 (k : ℝ) ≤ w271546 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  w606670.2 fun b hb => (w606670.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem w304678 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (h : k ≤ k') : w783971 p K n k r ≤ w783971 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w166390 h))

private theorem w363468.mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : w363468 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    w363468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, w152520, w606593, hH⟩ := h
  refine ⟨𝒳, h1.trans (w166390 hk), h2, fun Q hQ => ?_, H, w152520, w606593,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (w304678 _ hk) _) (w166390 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, w166390 hk hB, SetLike.le_def.1 (mul_le_mul' (w304678 _ hk) (w166390 hk)) hB'⟩

private theorem w980936.mono {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : w980936 den num k ρ J c z τ M) (hk : k ≤ k') (w513829 : 0 ≤ J) :
    w980936 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  w330723 := h.w330723
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) w513829)⟩

theorem w640797 : w246640 := by
  intro w727006 w378697 bound w652370 γ α β σ _ _ _ _ den num e u n k d κ hn hk r hr
  classical
  obtain ⟨w982008, w070265, -⟩ := bound γ α den
  choose w685173 w238911 _ using fun l => bound γ α (num l)
  obtain ⟨t, ht⟩ := w378697 n (w982008 + ∑ l, w685173 l) hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hk'⟩ := ht k κ a
  obtain ⟨ρ, hρ, w137697⟩ := w652370 γ α β σ den num e u n (max k k') d a a κ E hn r hr
  refine ⟨ρ, hρ, fun F _ _ hd J γ' c z τ M hP hγ hnorm w887369 => ?_⟩
  have w513829 : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((w727006 F).1.trans hP.discr)) hρ.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := ((w727006 F).2 (z l) (z l)).2.2.2.1.trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have w532320 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine w137697 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (hP.mono (le_max_left _ _) w513829.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp w729626 s hden
    have hsum : ∀ l, w685173 l ≤ w982008 + ∑ l, w685173 l := fun l =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
    exact (hk' p (w080701.w702044 p) α β σ (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
      (k : ℝ) ((w070265 _ _).trans (Nat.le_add_right _ _)) (fun l => (w238911 l _ _).trans (hsum l)) hden hτ
      (w887369 p (lt_of_le_of_lt (le_max_left _ _) hp) w729626 s)).mono (le_max_right _ _)

end w439130.V.v801307
