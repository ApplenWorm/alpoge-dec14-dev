module
public import P.M69356

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w816072
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : w424533 ρ)

def w157457 (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b b' : Fin (r + 1)) :
    Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Ideal.span ({X (Sum.inl b) - 1, X (Sum.inr b') - 1} ∪ Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun i => rename Sum.inr (ρ i)))

theorem w039295 (I : Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)) (q) :
    aeval (fun v => Ideal.Quotient.mk I (X v)) q = Ideal.Quotient.mk I q :=
  (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k I)) q).symm

theorem w057069 {b b' : Fin (r + 1)} (hb : T.w449565 b) :
    ∃ P : T.w300491 (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ w157457 ρ b b'),
      T.w588642 P b fun l => Ideal.Quotient.mk _ (X (Sum.inl l)) := by
  refine T.w360555 hb ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (w157457 ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (w157457 ρ b b') (X (Sum.inl l))) =
      (fun v => Ideal.Quotient.mk (w157457 ρ b b') (X v)) ∘ Sum.inl from rfl, ← aeval_rename, w039295,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem w723489 {b b' : Fin (r + 1)} (hb' : T.w449565 b') :
    ∃ Q : T.w300491 (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ w157457 ρ b b'),
      T.w588642 Q b' fun l => Ideal.Quotient.mk _ (X (Sum.inr l)) := by
  refine T.w360555 hb' ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (w157457 ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (w157457 ρ b b') (X (Sum.inr l))) =
      (fun v => Ideal.Quotient.mk (w157457 ρ b b') (X v)) ∘ Sum.inr from rfl, ← aeval_rename, w039295,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

def w588340 (b b' : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) (hx : x b = 1)
    (hy : y b' = 1) (w992962 : ∀ i, aeval x (ρ i) = 0) (w046161 : ∀ i, aeval y (ρ i) = 0) :
    (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ w157457 ρ b b') →ₐ[k] L :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim x y)) fun a ha => by
    have hle : w157457 ρ b b' ≤ RingHom.ker (aeval (Sum.elim x y) : _ →ₐ[k] L) := by
      refine Ideal.span_le.mpr ?_
      rintro t (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · simp [hx]
      · simp [hy]
      · simp [aeval_rename, w992962]
      · simp [aeval_rename, w046161]
    exact hle ha

theorem w273894 {L : Type} [Field L] [Algebra k L] {P : T.w300491 L} {x : Fin (r + 1) → L} (h : T.v753664 P x)
    {b : Fin (r + 1)} (hb : T.w449565 b) (hxb : x b ≠ 0) : T.w588642 P b ((x b)⁻¹ • x) := by
  obtain ⟨j, hj, hP⟩ := h
  have h' := T.smul (u := x j / x b) hb hP (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
  convert h' using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem w258677 {L : Type} [Field L] [Algebra k L] {P : T.w300491 L} {j : Fin (r + 1)} {v : Fin (r + 1) → L}
    (h : T.w588642 P j v) {u : L} (hu : u ≠ 0) : T.v753664 P (u • v) := by
  have w573381 : v j = 1 := (T.w400288 h).1
  refine ⟨j, by simp [w573381, hu], ?_⟩
  convert h using 1
  ext l
  simp [w573381, hu]

end w816072
end w387988.w430892
