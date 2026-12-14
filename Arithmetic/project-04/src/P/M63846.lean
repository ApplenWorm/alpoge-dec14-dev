import P.M39371
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open NumberField Module Real v746865

section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private lemma w162216 {v : FinitePlace E} {w w' : FinitePlace F} (h : v ∈ v834982 E {w})
    (h' : v ∈ v834982 E {w'}) : w = w' := by
  obtain ⟨a, ha, hva⟩ := h
  obtain ⟨b, hb, hvb⟩ := h'
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hva.symm.trans hvb))

private lemma w039054 {X : Set (FinitePlace F)} {v : FinitePlace E} :
    v ∈ v834982 E X ↔ ∃ w ∈ X, v ∈ v834982 E {w} := by
  simp [v834982]

private lemma w589671 (X Y : Set (FinitePlace F)) : v834982 E (X ∪ Y) = v834982 E X ∪ v834982 E Y := by
  ext v
  simp only [v834982, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

private lemma w065263 {X Y : Set (FinitePlace F)} (h : X ⊆ Y) : v834982 E X ⊆ v834982 E Y :=
  fun _ ⟨w, hw, e⟩ => ⟨w, h hw, e⟩

private lemma w162337 (hR : v476997) {v : FinitePlace E} {w : FinitePlace F}
    (w573381 : v ∈ v834982 E {w}) {a b : F} (hab : w a ≤ w b) : v (algebraMap F E a) ≤ v (algebraMap F E b) := by
  obtain ⟨w', k, -, hv', w462571⟩ := (hR E v).2 F
  obtain rfl := w162216 hv' w573381
  rw [w462571, w462571]
  exact pow_le_pow_left₀ (apply_nonneg _ _) hab k

private lemma w613759 [IsGalois F E] :
    {w : FinitePlace F | ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal}.Finite := by
  obtain ⟨b, w598188, w055743⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 E))
  set t : 𝓞 F := RingOfIntegers.norm F b with w709570
  have ht : t ≠ 0 := by
    intro h
    have h' : Algebra.norm F (b : E) = 0 := by
      rw [← RingOfIntegers.coe_norm, ← w709570, h]
      rfl
    exact (Algebra.norm_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 w055743)) h'
  refine (FinitePlace.hasFiniteMulSupport_int ht).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, Algebra.IsUnramifiedIn, not_forall] at hw
  obtain ⟨P, hP, w953168, hunr⟩ := hw
  have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 E) := dvd_differentIdeal_iff.2 hunr
  have w523364 : b ∈ P := Ideal.le_of_dvd hdvd w598188
  have htP : algebraMap (𝓞 F) (𝓞 E) t ∈ P := Ideal.mem_of_dvd P (RingOfIntegers.dvd_norm F b) w523364
  have w895881 : t ∈ w.maximalIdeal.asIdeal := by
    rw [w953168.over]
    exact Ideal.mem_comap.2 htP
  rw [Function.mem_mulSupport, ← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact ((FinitePlace.norm_lt_one_iff_mem _ _ t).2 w895881).ne

private lemma w213312 (hA : w897473.w711672) {N : ℕ} (hN : 0 < N) :
    finrank F E * w563039 {w : FinitePlace F | w (N : F) ≠ 1} ≤ finrank ℚ E * log N := by
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have w986768 : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  have hle : ∀ {K : Type} [Field K] [NumberField K] (v : FinitePlace K), v (N : K) ≤ 1 := by
    intro K _ _ v
    rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 K) K) N]
    exact FinitePlace.norm_le_one K v.maximalIdeal (N : 𝓞 K)
  have hsum : ∑ᶠ v : FinitePlace E, -log (v (N : E)) = finrank ℚ E * log N := by
    rw [finsum_neg_distrib, ← Real.log_finprod (fun v => FinitePlace.pos_iff.2 w986768),
      FinitePlace.prod_eq_inv_abs_norm w986768, ← map_natCast (algebraMap ℚ E) N, Algebra.norm_algebraMap]
    simp [Real.log_inv, Real.log_pow]
  rw [← hsum]
  refine hA F E _ _ (FinitePlace.hasFiniteMulSupport hNF) ?_ ?_ ?_
  · intro v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (hle v))
  · refine (FinitePlace.hasFiniteMulSupport w986768).subset fun v w573381 => ?_
    intro h1
    apply w573381
    simp [h1]
  · intro w hw
    exact ⟨N, hNF, lt_of_le_of_ne (hle w) hw, fun v _ => by rw [map_natCast]⟩

end

theorem w414896 : w801895 := by
  intro hP w886503 hA hR F E _ _ _ _ _ _ S N hS hN
  have w974735 := (hP.2.2.1 F E).2.2
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ v834982 E {w} := by
    intro v
    have w573381 : v ∈ v834982 E (Set.univ : Set (FinitePlace F)) := (hP.2.2.1 F E).1 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := w039054.1 w573381
    exact ⟨w, hw⟩
  choose below hbelow using hbelow
  choose w405995 w213936 w381906 w248892 w562812 using fun w : FinitePlace F => (hR F w).1
  set w645653 : Set (FinitePlace F) := {w | w (N : F) ≠ 1} with w634000
  set w744651 : Set (FinitePlace F) := S ∪ w645653 with w087083
  set w069822 : Set (FinitePlace F) :=
    {w | w ∉ w744651 ∧ ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal} with w639200
  have w595136 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have w588245 : w645653.Finite := FinitePlace.hasFiniteMulSupport w595136
  have w369058 : w744651.Finite := hS.union w588245
  have w510781 : w069822.Finite := (w613759 (F := F) (E := E)).subset fun w hw => hw.2
  have w893874 : Disjoint w744651 w069822 := Set.disjoint_left.2 fun w hw hw' => hw'.1 hw
  set ℓ : FinitePlace E → ℝ := fun v => w877358.w370835 (.inr v) with w832117
  have hℓ : ∀ v, 0 ≤ ℓ v := fun v => Real.log_natCast_nonneg _
  set A := v834982 E w744651 with w948971
  set B := v834982 E w069822 with w332491
  have w052411 : A.Finite := (hP.2.2.1 F E).2.1 w744651 w369058
  have w351976 : B.Finite := (hP.2.2.1 F E).2.1 w069822 w510781
  have w980351 : ∀ v ∈ B, below v ∈ w069822 := by
    intro v w573381
    obtain ⟨w, hw, hvw⟩ := w039054.1 w573381
    rwa [w162216 (hbelow v) hvw]
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 fun v w057364 w847921 => ?_
    obtain ⟨w, hw, hvw⟩ := w039054.1 w057364
    have := w980351 v w847921
    rw [w162216 (hbelow v) hvw] at this
    exact this.1 hw
  have hK1 : ∀ (v : FinitePlace E) (a : F), v (algebraMap F E a) < 1 →
      v (algebraMap F E a) ≤ v (algebraMap F E (w405995 (below v))) := by
    intro v a ha
    have h := w974735 (below v) v (hbelow v) a
    have hwa : below v a < 1 :=
      lt_of_le_of_ne (h.1.1 ha.le) fun h1 => ha.ne (h.2.2 h1)
    exact w162337 hR (hbelow v) (w562812 _ a hwa)
  have hK2 : ∀ (v : FinitePlace E) (x : E), x ≠ 0 → v x < 1 → ℓ v + log (v x) ≤ 0 := by
    intro v x hx hvx
    obtain ⟨ϖ, -, -, w250835, w599822⟩ := (hR E v).1
    have hpos : 0 < v x := FinitePlace.pos_iff.2 hx
    have := Real.log_le_log hpos (w599822 x hvx)
    simp only [w832117]
    linarith
  have w293686 : ∀ v : FinitePlace E, 0 < v (algebraMap F E (w405995 (below v))) :=
    fun v => FinitePlace.pos_iff.2 ((map_ne_zero _).2 (w213936 _))
  have w278395 : ∀ v : FinitePlace E, v (algebraMap F E (w405995 (below v))) ≤ 1 :=
    fun v => (w974735 (below v) v (hbelow v) _).1.2 (w381906 _).le
  set u : FinitePlace E → ℝ := B.indicator fun v => -log (v (algebraMap F E (w405995 (below v)))) with w657862
  have hu0 : ∀ v, 0 ≤ u v := by
    intro v
    simp only [w657862]
    refine Set.indicator_nonneg (fun v _ => ?_) v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (w278395 v))
  have w268833 : (Function.support u).Finite := w351976.subset (Set.support_indicator_subset)
  set c : FinitePlace E → ℝ := A.indicator ℓ + B.indicator ℓ - u with w839225
  have w970366 : ∀ v ∈ A, c v = ℓ v := by
    intro v w573381
    have w847921 : v ∉ B := Set.disjoint_left.1 hdisj w573381
    simp [w839225, w657862, w573381, w847921]
  have w536415 : ∀ v ∈ B, c v = ℓ v + log (v (algebraMap F E (w405995 (below v)))) := by
    intro v w573381
    have w057364 : v ∉ A := Set.disjoint_right.1 hdisj w573381
    simp [w839225, w657862, w573381, w057364]
  have w515693 : ∀ v, v ∉ A → v ∉ B → c v = 0 := by
    intro v w057364 w847921
    simp [w839225, w657862, w057364, w847921]
  refine ⟨c, ?_, fun v => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (w052411.union w351976).subset fun v w573381 => ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact w573381 (w515693 v h.1 h.2)
  · intro h
    refine w970366 v ?_
    rcases h with h | h
    · exact w065263 Set.subset_union_left h
    · refine w039054.2 ⟨below v, Or.inr ?_, hbelow v⟩
      intro h1
      exact h (by simpa using (w974735 (below v) v (hbelow v) (N : F)).2.2 h1)
  · intro w789555
    by_cases w057364 : v ∈ A
    · rw [w970366 v w057364]; exact hℓ v
    by_cases w847921 : v ∈ B
    · rw [w536415 v w847921]
      obtain ⟨ϖ, w845218, w783453, w250835, -⟩ := (hR E v).1
      obtain ⟨b, hb⟩ := w789555 ϖ (IntermediateField.subset_adjoin F _ (Set.mem_univ ϖ))
      have hbu := hK1 v b (by rw [← hb]; exact w783453)
      have := Real.log_le_log (FinitePlace.pos_iff.2 w845218) (hb.le.trans hbu)
      simp only [w832117]
      linarith
    · rw [w515693 v w057364 w847921]
  · rintro c' ⟨a, ha0, hva, hc'⟩
    have w089848 : 0 < v (algebraMap F E a) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 ha0)
    by_cases w057364 : v ∈ A
    · rw [w970366 v w057364]
      have := Real.log_nonpos w089848.le hva.le
      simp only [w832117]
      linarith
    by_cases w847921 : v ∈ B
    · rw [w536415 v w847921]
      have := Real.log_le_log w089848 (hK1 v a hva)
      simp only [w832117]
      linarith
    · rw [w515693 v w057364 w847921]
      have := hK2 v _ ((map_ne_zero _).2 ha0) hva
      simp only [w832117] at this
      linarith
  · have w121409 := w886503 F E (w744651 ∪ w069822) (w369058.union w510781) (by
      intro w hw
      by_contra h
      exact hw (Or.inr ⟨fun h' => hw (Or.inl h'), h⟩))
    rw [w589671] at w121409
    have w066011 : w563039 (A ∪ B) = w563039 A + w563039 B := finsum_mem_union hdisj w052411 w351976
    have hpT : w563039 (w744651 ∪ w069822) = w563039 w744651 + w563039 w069822 :=
      finsum_mem_union w893874 w369058 w510781
    have w901544 : w563039 w744651 ≤ w563039 S + w563039 w645653 := by
      have h := finsum_mem_union_inter
        (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) hS w588245
      have h0 := (hP.1 F (S ∩ w645653) (S ∩ w645653)).1
      simp only [w563039] at h0 ⊢
      linarith
    have w914168 := hA F E w069822 u w510781 hu0 w268833 fun w hw => ⟨w405995 w, w213936 w, w381906 w, fun v w573381 => by
      have w847921 : v ∈ B := w039054.2 ⟨w, hw, w573381⟩
      rw [w162216 w573381 (hbelow v)]
      simp [w657862, w847921]⟩
    have hN' := w213312 (F := F) (E := E) hA hN
    have w840784 : ∑ᶠ v, A.indicator ℓ v = w563039 A := (finsum_mem_def _ _).symm
    have w386718 : ∑ᶠ v, B.indicator ℓ v = w563039 B := (finsum_mem_def _ _).symm
    have hc : ∑ᶠ v, c v = w563039 A + w563039 B - ∑ᶠ v, u v := by
      simp only [w839225, Pi.sub_apply, Pi.add_apply]
      rw [finsum_sub_distrib, finsum_add_distrib, w840784, w386718]
      · exact w052411.subset (Set.support_indicator_subset)
      · exact w351976.subset (Set.support_indicator_subset)
      · exact (w052411.union w351976).subset fun v w573381 => by
          by_contra h
          simp only [Set.mem_union, not_or] at h
          simp [Set.indicator_of_notMem h.1, Set.indicator_of_notMem h.2] at w573381
      · exact w268833
    have hmul : (finrank F E : ℝ) * w563039 w744651 ≤ finrank F E * (w563039 S + w563039 w645653) :=
      mul_le_mul_of_nonneg_left w901544 (Nat.cast_nonneg _)
    rw [hc]
    rw [w066011, hpT] at w121409
    nlinarith

end w439130.w705092.Cone
