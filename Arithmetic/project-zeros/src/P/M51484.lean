module

public import P.M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w237017 (η : ℝ) (ψ : ℕ → ℕ) (s n : ℕ) (hψ : ∀ j, ψ j ≤ n) (a b : ℝ) :
    IntervalIntegrable (fun u => w697876 η (fun j => (ψ j : ℝ)) s u * Real.exp (-u)) MeasureTheory.volume a b := by
  have hm : Measurable (w697876 η (fun j => (ψ j : ℝ)) s) := by
    unfold w697876
    have hfl : Measurable (fun u : ℝ => ⌊(u - s * η) / η⌋₊) :=
      ((measurable_id.sub_const _).div_const _).nat_floor
    exact Measurable.ite measurableSet_Ici ((measurable_from_nat (f := fun j : ℕ => (ψ j : ℝ))).comp hfl) measurable_const
  have hc : IntervalIntegrable (w697876 η (fun j => (ψ j : ℝ)) s) MeasureTheory.volume a b := by
    refine (intervalIntegrable_const (c := (n : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [w697876]
    split_ifs
    · simp only [Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast hψ _
    · simp
  exact hc.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem w497097.w259077 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
    (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) : ∑ p ∈ R.w937470, w231743.w.w866283 p = Real.log Q := by
  obtain ⟨w472213, hQp⟩ : ∃ w472213 : Nat.Primes, (w472213 : ℕ) = Q := ⟨⟨Q, R.w325845⟩, rfl⟩
  subst hQp
  have : Fact (w472213 : ℕ).Prime := ⟨w472213.2⟩
  have w926297 : w767388 L w472213 := R.w984533
  have hfin : Finite (𝓞 L →+* w637941 w472213) := by
    apply Nat.finite_of_card_ne_zero
    rw [w379014 (L := L) (w472213 : ℕ) R.w984533]
    exact Module.finrank_pos.ne'
  let _ : Fintype (𝓞 L →+* w637941 w472213) := Fintype.ofFinite _
  have hD : (Fintype.card w231743.w.D : ℝ) ≠ 0 := by
    rw [← Module.finrank_eq_card_basis w231743.w.b]
    exact_mod_cast Module.finrank_pos.ne'
  have hcard : R.w937470.card = Fintype.card w231743.w.D := by
    rw [← Module.finrank_eq_card_basis w231743.w.b, ← w379014 (L := L) (w472213 : ℕ) R.w984533,
      Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun ι _ => (⟨⟨w472213, ι⟩, w926297⟩ : v921748 L)) ?_ ?_ ?_
    · intro ι _
      exact Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inr rfl), rfl⟩
    · intro ι _ ι' _ h
      exact eq_of_heq (Pair.mk.inj (Subtype.mk.inj h)).2
    · intro p hp
      obtain ⟨⟨P, ι⟩, g⟩ := p
      have hP : P = w472213 := Subtype.ext (Finset.mem_filter.1 hp).2
      subst hP
      exact ⟨ι, Finset.mem_univ _, rfl⟩
  have w220495 : ∀ p ∈ R.w937470, w231743.w.w866283 p = Real.log (w472213 : ℕ) / Fintype.card w231743.w.D := by
    intro p hp
    simp only [Ext.w866283, (Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl w220495, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp

theorem w497097.w480389 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B}
    {K₀ Q cH w908345 w402844 w066321 : ℕ} (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) :
    ∑ ν : Fin w231743.N, w917169 (Real.log w231743.x) (R.S (.inl ν)) = ∑ b, w917169 (Real.log w231743.x) (w231743.w664428 b) := by
  have hI : ∀ ν τ, IntervalIntegrable
      (fun u => w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u * Real.exp (-u))
      MeasureTheory.volume 0 (Real.log w231743.x) := fun ν τ =>
    w237017 w231743.η (w231743.ψ ν τ) (w231743.start ν) (w231743.num ν) (w231743.w267505 ν τ) _ _
  have hb : ∀ b, w917169 (Real.log w231743.x) (w231743.w664428 b) =
      ∑ τ, ∑ ν ∈ Finset.univ.filter (fun ν => w231743.w683382 ν = b),
        ∫ u in (0 : ℝ)..Real.log w231743.x, w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u * Real.exp (-u) := by
    intro b
    unfold w917169
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun ν _ => hI ν τ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [w177254.w664428, w738418, Finset.sum_mul]
  calc ∑ ν : Fin w231743.N, w917169 (Real.log w231743.x) (R.S (.inl ν))
      = ∑ τ, ∑ ν : Fin w231743.N,
          ∫ u in (0 : ℝ)..Real.log w231743.x, w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u * Real.exp (-u) := by
        simp only [w917169, w497097.S]
        exact Finset.sum_comm
    _ = ∑ τ, ∑ b, ∑ ν ∈ Finset.univ.filter (fun ν => w231743.w683382 ν = b),
          ∫ u in (0 : ℝ)..Real.log w231743.x, w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u * Real.exp (-u) :=
        Finset.sum_congr rfl fun τ _ => (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ b, w917169 (Real.log w231743.x) (w231743.w664428 b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (hb b).symm

theorem w497097.w028976 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
    (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) :
    ∃ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 := by
  have := w231743.w107780
  obtain ⟨E, J, -, hE, -⟩ := w945056 ((R.w558414 → w778835 w231743.w.D w231743.q) × (Fin w231743.I → w778835 w231743.w.D R.q')) ∅
  exact ⟨fun k o => (E o).1 k, fun b o => (E o).2 b, hE⟩

end w920300
