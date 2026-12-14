import P.M38922

namespace w823596

open NumberField IsDedekindDomain Module Real

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem w838511 {I : Ideal (𝓞 F)} (o : I ≠ ⊥) : (0 : ℝ) < Ideal.absNorm I := by
  have : Ideal.absNorm I ≠ 0 := fun h => o (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

theorem w527909 {S : Finset (HeightOneSpectrum (𝓞 F))} {I : Ideal (𝓞 F)} (o : I ≠ ⊥)
    {e : HeightOneSpectrum (𝓞 F) → ℕ} (h : ∀ v ∈ S, v.asIdeal ^ e v ∣ I) :
    ∑ v ∈ S, e v * w900349 v ≤ log (Ideal.absNorm I) := by
  have d : ∏ v ∈ S, v.asIdeal ^ e v ∣ I := Finset.prod_dvd_of_coprime
    (fun v _ w _ n => HeightOneSpectrum.isCoprime_pow_of_ne v w n _ _) h
  have d' := map_dvd Ideal.absNorm d
  have p := w838511 o
  have l : ((Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ e v) : ℕ) : ℝ) ≤ Ideal.absNorm I := by
    exact_mod_cast Nat.le_of_dvd (by exact_mod_cast p) d'
  rw [map_prod] at l
  simp only [map_pow] at l
  push_cast at l
  have q : ∀ v ∈ S, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ e v :=
    fun v _ => pow_pos (w838511 v.ne_bot) _
  refine le_trans (le_of_eq ?_) (log_le_log (Finset.prod_pos q) l)
  rw [log_prod fun v a => (q v a).ne']
  simp only [log_pow, w900349]

variable [Algebra F E]

theorem w090184 :
    v341924 E = log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 E))) + finrank F E * v341924 F := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) E (𝓞 E)
  have p : (0 : ℝ) < (discr F).natAbs := by exact_mod_cast w082721 (F := F)
  rw [w341084, w341084, h]
  push_cast
  rw [log_mul (w838511 differentIdeal_ne_bot).ne' (by simpa using pow_ne_zero _ p.ne'),
    log_pow]

theorem w991542 (w : HeightOneSpectrum (𝓞 E)) :
    w900349 w = w.asIdeal.inertiaDeg (𝓞 F) * w900349 (w.under (𝓞 F)) := by
  have := w.isPrime
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  rw [w900349, w900349, ← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal]
  push_cast
  rw [log_pow]

theorem w360147 (v : HeightOneSpectrum (𝓞 F)) (T : Finset (HeightOneSpectrum (𝓞 E)))
    (h : ∀ w, w ∈ T ↔ w.under (𝓞 F) = v) :
    ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = finrank F E := by
  have := v.isMaximal
  have := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 E))
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E,
    ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 E)]
  refine Finset.sum_bij
    (fun w a => ⟨w.asIdeal, w.isPrime, ⟨by rw [← (h w).1 a]; rfl⟩⟩) (fun _ _ => Finset.mem_univ _)
    (fun w _ w' _ e => HeightOneSpectrum.ext (congrArg Subtype.val e)) ?_ fun _ _ => rfl
  rintro ⟨q, a, b⟩ -
  exact ⟨⟨q, a, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q⟩,
    (h _).2 (HeightOneSpectrum.ext b.over.symm), rfl⟩

theorem w309477 (S : Finset (HeightOneSpectrum (𝓞 F))) (T : Finset (HeightOneSpectrum (𝓞 E)))
    (h : ∀ w, w ∈ T ↔ w.under (𝓞 F) ∈ S) :
    ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 F) * w900349 w = finrank F E * ∑ v ∈ S, w900349 v ∧
      ∑ w ∈ T, w900349 w ≤ finrank F E * ∑ v ∈ S, w900349 v ∧ ∑ v ∈ S, w900349 v ≤ ∑ w ∈ T, w900349 w ∧
        finrank F E * ∑ v ∈ S, w900349 v ≤ ∑ w ∈ T, w900349 w + (v341924 E - finrank F E * v341924 F) := by
  classical
  have m : ∀ w ∈ T, w.under (𝓞 F) ∈ S := fun w => (h w).1
  have k : ∀ v ∈ S, ∀ w, w ∈ T.filter (fun w => w.under (𝓞 F) = v) ↔ w.under (𝓞 F) = v :=
    fun v a w => by
      rw [Finset.mem_filter]
      exact ⟨fun b => b.2, fun b => ⟨(h w).2 (b ▸ a), b⟩⟩
  have f670928 : ∀ w : HeightOneSpectrum (𝓞 E), 0 < w.asIdeal.ramificationIdx (𝓞 F) := fun w =>
    have := w.isPrime
    Ideal.ramificationIdx_pos _ _
  have a : ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 F) * w900349 w = finrank F E * ∑ v ∈ S, w900349 v := by
    rw [← Finset.sum_fiberwise_of_maps_to m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v a => ?_
    rw [← w360147 v _ (k v a)]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w b => ?_
    rw [w991542 (F := F) w, (k v a w).1 b, mul_assoc]
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [← a]
    refine Finset.sum_le_sum fun w _ => le_mul_of_one_le_left (w300179 w) ?_
    exact_mod_cast f670928 w
  · rw [← Finset.sum_fiberwise_of_maps_to m]
    refine Finset.sum_le_sum fun v a => ?_
    have n : (T.filter (fun w => w.under (𝓞 F) = v)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro e
      have := w360147 v _ (k v a)
      rw [e, Finset.sum_empty] at this
      exact (finrank_pos (R := F) (M := E)).ne this
    obtain ⟨w, b⟩ := n
    refine le_trans ?_ (Finset.single_le_sum (fun w _ => w300179 w) b)
    rw [w991542 (F := F) w, (k v a w).1 b]
    have := w.isPrime
    refine le_mul_of_one_le_left (w300179 v) ?_
    exact_mod_cast Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  · have d : ∀ w ∈ T, w.asIdeal ^ (w.asIdeal.ramificationIdx (𝓞 F) - 1) ∣
        differentIdeal (𝓞 F) (𝓞 E) := fun w _ => by
      have := w.isPrime
      have := (w.under (𝓞 F)).isMaximal
      have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
      refine pow_sub_one_dvd_differentIdeal (𝓞 F) (p := (w.under (𝓞 F)).asIdeal) _ _
        (w.under (𝓞 F)).ne_bot (Ideal.dvd_iff_le.2 ?_)
      rw [← Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 F)).ne_bot]
      exact Ideal.le_pow_ramificationIdx'
    have l := w527909 differentIdeal_ne_bot d
    rw [← a, w090184 (F := F) (E := E), add_sub_cancel_right]
    refine le_trans (le_of_eq ?_) (add_le_add_right l _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Nat.cast_sub (f670928 w)]
    push_cast
    ring

end w823596
