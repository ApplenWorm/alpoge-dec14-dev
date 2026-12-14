module
public import P.M62262
import P.M99787
import P.M71202

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain w351061 w804548

variable {F : Type} [Field F] [NumberField F]

private lemma w696981 {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

open Classical in
private def w767741 (β : F) (x : Fin 2 → F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if x 1 ≠ 0 ∧ x 0 ≠ β * x 1 then
    (w241348 (v449027 x - β)).filter fun v ↦ v.valuation F (v449027 x - β) < 1
  else ∅

private lemma w414812 (x : Fin 2 → F) : 0 ≤ w433031 x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

private lemma w767921 (β : F) (x : Fin 2 → F) :
    w698540 (w767741 β x) ≤ w433031 x + (ht β + 1) := by
  classical
  unfold w767741
  split_ifs with h
  · obtain ⟨h1, h0⟩ := h
    have hy : v449027 x - β ≠ 0 := by
      rw [v449027, sub_ne_zero, Ne, div_eq_iff h1]
      exact h0
    have hT := w005070 hy
      ((w241348 (v449027 x - β)).filter fun v ↦ v.valuation F (v449027 x - β) < 1) 1
      fun v w573381 ↦ w696981 (by simpa using hy) (Finset.mem_filter.mp w573381).2
    have hsub := w727055 (v449027 x) β
    rw [w432796 F x h1] at hsub
    have w463900 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    push_cast at hT
    linarith
  · simp only [w698540, Finset.sum_empty, zero_div]
    have := w414812 x
    have := w552000 β
    linarith

private lemma w786032 {β : F} {x : Fin 2 → F} {v : HeightOneSpectrum (𝓞 F)}
    (h0 : x 0 ≠ β * x 1) (w573381 : w472901 v β x) : v ∈ w767741 β x := by
  classical
  have h1 : x 1 ≠ 0 := by
    rintro h
    rw [w472901, h, map_zero] at w573381
    exact not_lt_zero w573381
  have hy : v449027 x - β = (x 0 - β * x 1) / x 1 := by
    rw [v449027]
    field_simp
  have hlt : v.valuation F (v449027 x - β) < 1 := by
    rw [hy, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr h1)]
    exact w573381
  have w713276 : v449027 x - β ≠ 0 := by
    rw [hy]
    exact div_ne_zero (sub_ne_zero.mpr h0) h1
  simp only [w767741, ne_eq, h1, h0, not_false_eq_true, and_self, ↓reduceIte,
    Finset.mem_filter, w172054 w713276]
  exact ⟨hlt.ne, hlt⟩

theorem w450918 : w943430 := by
  intro F _ _ x β N
  classical
  refine ⟨(Finset.range N).biUnion fun m ↦ w767741 β (x m), ?_, ?_⟩
  · induction N with
    | zero => simp [w698540]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
      have hu := w079263 (w767741 β (x N))
        ((Finset.range N).biUnion fun m ↦ w767741 β (x m))
      have hN := w767921 β (x N)
      push_cast
      linarith
  · intro v w573381 m hm h0 w562577
    exact w573381 (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, w786032 h0 w562577⟩)

end w387988.w206840
