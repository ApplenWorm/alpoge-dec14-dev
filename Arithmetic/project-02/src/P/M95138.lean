import P.M49747
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.RamificationInertia.Basic

noncomputable section

open NumberField Module IsDedekindDomain

namespace w439130.w705092.w738162

section Infinite

variable {F E : Type} [Field F] [Field E] [Algebra F E]

private lemma w370217 (w : InfinitePlace E) (v : InfinitePlace F) :
    w.LiesOver v ↔ w.comap (algebraMap F E) = v := by
  refine ⟨fun _ => InfinitePlace.LiesOver.comap_eq w v, fun h => ?_⟩
  subst h
  exact ⟨rfl⟩

variable [NumberField F] [NumberField E]

private lemma w531745 (v : InfinitePlace F) (s : Finset (InfinitePlace E))
    (hs : ∀ w, w ∈ s ↔ w.comap (algebraMap F E) = v) :
    ∑ w ∈ s, (w.mult : ℝ) = finrank F E * v.mult := by
  classical
  have h := InfinitePlace.sum_inertiaDeg_eq_finrank F E v
  have w181343 : ∀ s : Finset (InfinitePlace E), (∀ w, w ∈ s ↔ w.LiesOver v) →
      ∑ w ∈ s, v.inertiaDeg w = finrank F E := by
    intro s hs
    rw [← h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    rw [Set.mem_toFinset, hs]
    rfl
  have hs' := w181343 s (fun w => by rw [hs, w370217])
  have w098827 : ∀ w ∈ s, (w.mult : ℝ) = v.mult * v.inertiaDeg w := by
    intro w hw
    have hw' : w.comap (algebraMap F E) = v := (hs w).1 hw
    have : w.LiesOver v := (w370217 w v).2 hw'
    rw [InfinitePlace.inertiaDeg_eq_finrank v w, ← InfinitePlace.mult_mul_finrank v w]
    push_cast
    ring
  rw [Finset.sum_congr rfl w098827, ← Finset.mul_sum, ← Nat.cast_sum, hs']
  ring

private lemma w423235 (a : InfinitePlace F → ℝ) :
    ∑ w : InfinitePlace E, w.mult * a (w.comap (algebraMap F E)) =
      finrank F E * ∑ v : InfinitePlace F, v.mult * a v := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun w : InfinitePlace E => w.comap (algebraMap F E)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∀ w ∈ Finset.univ.filter (fun w : InfinitePlace E => w.comap (algebraMap F E) = v),
      (w.mult : ℝ) * a (w.comap (algebraMap F E)) = w.mult * a v := by
    intro w hw
    rw [(Finset.mem_filter.1 hw).2]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, w531745 v _ (fun w => by simp),
    mul_assoc]

end Infinite

section Finite

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private def w484477 (w : FinitePlace E) : FinitePlace F :=
  FinitePlace.mk (w.maximalIdeal.under (𝓞 F))

private def w666013 (w : FinitePlace E) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)

private lemma w001578 (w : FinitePlace E) : w666013 (F := F) w ≠ 0 :=
  (mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))).ne'

private lemma w919299 (w : FinitePlace E) (x : F) :
    w (algebraMap F E x) = w484477 w x ^ w666013 (F := F) w := by
  have : w.maximalIdeal.asIdeal.LiesOver (w.maximalIdeal.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (w.maximalIdeal.under (𝓞 F)) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

private lemma w496000 (w : FinitePlace E) (v : FinitePlace F) :
    w484477 w = v ↔ w.maximalIdeal.asIdeal ∈ v.maximalIdeal.asIdeal.primesOver (𝓞 E) := by
  rw [w484477, ← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_eq_iff,
    FinitePlace.maximalIdeal_mk, HeightOneSpectrum.ext_iff, HeightOneSpectrum.under_asIdeal]
  refine ⟨fun h => ⟨w.maximalIdeal.isPrime, ⟨h.symm⟩⟩, fun h => h.2.1.symm⟩

private lemma w357370 (v : FinitePlace F) :
    {w : FinitePlace E | w484477 w = v}.Finite := by
  have hinj : Function.Injective fun w : FinitePlace E => w.maximalIdeal.asIdeal :=
    fun _ _ h => FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  refine ((IsDedekindDomain.primesOver_finite v.maximalIdeal.asIdeal (𝓞 E)).preimage hinj.injOn).subset ?_
  intro w hw
  exact (w496000 w v).1 hw

private lemma w320049 (v : FinitePlace F) (s : Finset (FinitePlace E))
    (hs : ∀ w, w ∈ s ↔ w484477 w = v) :
    ∑ w ∈ s, w666013 (F := F) w = finrank F E := by
  have hp : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E,
    ← Ideal.sum_ramification_inertia_eq_finrank v.maximalIdeal.asIdeal (𝓞 E)]
  refine Finset.sum_bij (fun w hw => ⟨w.maximalIdeal.asIdeal, (w496000 w v).1 ((hs w).1 hw)⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro w₁ _ w₂ _ h
    exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext (congrArg Subtype.val h))
  · intro q _
    have hq : q.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp q.2
    let P : HeightOneSpectrum (𝓞 E) := ⟨q.1, q.2.1, hq⟩
    refine ⟨FinitePlace.mk P, (hs _).2 ?_, ?_⟩
    · rw [w496000, FinitePlace.maximalIdeal_mk]
      exact q.2
    · ext1
      simp [FinitePlace.maximalIdeal_mk, P]

end Finite

theorem w254182 : w262670 := by
  intro F E _ _ _ _ _
  classical
  refine ⟨fun a => w423235 (F := F) (E := E) a,
    w484477 (F := F) (E := E), fun w a => ?_, fun a ha => ?_⟩
  · rw [w919299, pow_le_one_iff_of_nonneg (apply_nonneg _ _) (w001578 w)]
  have hsupp : {w : FinitePlace E | w (algebraMap F E (a (w484477 w))) ≠ 1} =
      w484477 (E := E) ⁻¹' {v | v (a v) ≠ 1} := by
    ext w
    simp [w919299, pow_eq_one_iff_of_nonneg (apply_nonneg _ _) (w001578 w)]
  have hfin : (w484477 (E := E) ⁻¹' {v : FinitePlace F | v (a v) ≠ 1}).Finite :=
    ha.preimage' fun v _ => w357370 v
  refine ⟨hsupp ▸ hfin, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ ?_,
    finsum_eq_sum_of_support_subset (s := ha.toFinset) _ ?_]
  · rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := w484477) (t := ha.toFinset)
      (fun w hw => by simpa using hw)]
    refine Finset.sum_congr rfl fun v w573381 => ?_
    have hs : ∀ w, w ∈ hfin.toFinset.filter (fun w => w484477 w = v) ↔ w484477 w = v := by
      intro w
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (ha.mem_toFinset.1 w573381), h⟩⟩
    rw [← w320049 v _ hs, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [w919299, Real.log_pow, (hs w).1 hw]
  · intro v w573381
    simp only [Function.mem_support, Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at w573381 ⊢
    exact fun h => w573381 (by rw [h, Real.log_one])
  · intro w hw
    simp only [Function.mem_support, Set.Finite.coe_toFinset, Set.mem_preimage, Set.mem_ofPred_eq] at hw ⊢
    intro h
    apply hw
    rw [w919299, h, one_pow, Real.log_one]

end w439130.w705092.w738162
