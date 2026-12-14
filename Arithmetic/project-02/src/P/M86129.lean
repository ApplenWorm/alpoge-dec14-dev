import P.M65392
import P.M01325

noncomputable section

open w439130.V.w052580 w439130.w843849.w853740

namespace w439130.w633140.w969155

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : v827334 L K} {b : Fin (X.M + 1)}

theorem w310463 {R : Set K} {ι : Type} [Fintype ι] [Unique ι] (z : ι → K) (w : K) :
    w ∈ v814383 R z ↔ ∃ c ∈ R, w = c * z default :=
  ⟨fun ⟨c, hc, h⟩ => ⟨c default, hc _, by simpa using h⟩, fun ⟨c, hc, h⟩ => ⟨fun _ => c, fun _ => hc, by simpa using h⟩⟩

theorem w672910 (q : PrimeSpectrum (X.w667821 b)) (g : X.w667821 b) (hg : g ∈ q.asIdeal)
    (h : ∀ a ∈ q.asIdeal, ∃ t ∉ q.asIdeal, ∃ c, t * a = c * g) : v814383 (X.w461946 b q) ![(g : K)] = v692533 X b q := by
  ext w
  rw [w310463]
  constructor
  · rintro ⟨c, ⟨s, hs, hc⟩, rfl⟩
    exact ⟨s, ⟨_, hc⟩ * g, hs, q.asIdeal.mul_mem_left _ hg, by simp [mul_assoc]⟩
  · rintro ⟨s, a, hs, ha, hw⟩
    obtain ⟨t, ht, c, hc⟩ := h a ha
    have hc' : (t : K) * a = c * g := congrArg Subtype.val hc
    have h1 := w475423 hs
    have h2 := w475423 ht
    refine ⟨c * (s : K)⁻¹ * (t : K)⁻¹, (v807956 q).mul_mem ((v807956 q).mul_mem (w784135 q c.2)
      (w085385 hs)) (w085385 ht), ?_⟩
    rw [← hw] at hc'
    simp only [Matrix.cons_val_fin_one]
    field_simp
    linear_combination hc'

theorem w116988 (Δ : w546665 X) [Unique (Fin Δ.count)] [Unique (Fin Δ.size)]
    [IsPrincipalIdealRing (X.w667821 b)] (e : X.w667821 b) (he : Squarefree e) (hΔ : ∀ j l, w399135 Δ b j l = e)
    (q : PrimeSpectrum (X.w667821 b)) : ∃ (z : Fin 1 → K) (ι : _), w669663 Δ b q z ι := by
  obtain ⟨P, hP⟩ := (IsPrincipalIdealRing.principal q.asIdeal).principal
  have hmem : ∀ a, a ∈ q.asIdeal ↔ ∃ c, c * P = a := fun a => by rw [hP]; exact Ideal.mem_span_singleton'
  have h1 : (1 : X.w667821 b) ∉ q.asIdeal := fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hq : e ∈ q.asIdeal
  · obtain ⟨h, hh⟩ := (hmem e).1 hq
    have w504241 : h ∉ q.asIdeal := fun hn => by
      obtain ⟨c, hc⟩ := (hmem h).1 hn
      have hu : IsUnit P := he P ⟨c, by rw [← hh, ← hc]; ring⟩
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((hmem P).2 ⟨1, one_mul _⟩) hu)
    refine ⟨![(e : K)], fun _ => some 0, w672910 q e hq fun a ha => ?_,
      fun j j' _ _ _ => Subsingleton.elim j j', fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨h, w504241, c, by rw [← hh, ← hc]; ring⟩
    · ext w
      simp [w310463, hΔ]
  · refine ⟨![(P : K)], fun _ => none, w672910 q P ((hmem P).2 ⟨1, one_mul _⟩) fun a ha => ?_,
      fun j j' _ h _ => by simp at h, fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨1, h1, c, by rw [hc, one_mul]⟩
    · ext w
      rw [w310463, w310463, hΔ]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * e, (v807956 q).mul_mem hc (w784135 q e.2), by simp⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * (e : K)⁻¹, (v807956 q).mul_mem hc (w085385 hq), by simp [w475423 hq]⟩

theorem w867373 {A : Subalgebra L K} {s : K} (hs : Transcendental L s) (hA : A = Algebra.adjoin L {s}) :
    ∃ φ : Polynomial L ≃ₐ[L] A, ∀ P, (φ P : K) = Polynomial.aeval s P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA
  subst hA
  exact ⟨AlgEquiv.ofInjective _ (transcendental_iff_injective.1 hs), fun _ => rfl⟩

theorem w644204 (s : K) (v : Fin 2 → K) (h : ∀ i, v i = 1 ∨ v i = s) (hs : ∃ i, v i = s) :
    Algebra.adjoin L (Set.range v) = Algebra.adjoin L {s} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hs))
  rintro _ ⟨i, rfl⟩
  rcases h i with h | h <;> rw [h]
  exacts [one_mem _, Algebra.subset_adjoin rfl]

def w042391 : w546665 v532100 :=
  ⟨1, 1, fun _ _ => w013820, fun _ => 6, 2, fun _ => 1, two_pos, w956611.homogeneous, w956611.proper⟩

theorem w816636 (b : Fin 2) : ∃ (s : RatFunc ℚ) (ε : ℚ), Transcendental ℚ s ∧ v532100.w667821 b = Algebra.adjoin ℚ {s} ∧
    ε ≠ 0 ∧ ∀ j l, w399135 w042391 b j l = Polynomial.aeval s (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have he : ∀ j l, w399135 w042391 b j l = w347568 / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b ^ 6 := fun j l => by
    rw [← w500697]; rfl
  have hc : v532100.w667821 b = Algebra.adjoin ℚ (Set.range fun i : Fin 2 =>
    (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) i / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b) := rfl
  rw [hc]
  simp only [he]
  fin_cases b
  · refine ⟨RatFunc.X, 1, RatFunc.transcendental_X, w644204 _ _ (fun i => ?_) ⟨1, by simp⟩, one_ne_zero,
      fun _ _ => by simp [w347568]⟩
    fin_cases i <;> simp
  · refine ⟨RatFunc.X⁻¹, -1, fun h => RatFunc.transcendental_X (K := ℚ) (IsAlgebraic.inv_iff.1 h),
      w644204 _ _ (fun i => ?_) ⟨0, by simp⟩, by norm_num, fun _ _ => ?_⟩
    · fin_cases i <;> simp [hX]
    · simp [w347568]
      field_simp

theorem w533889 : w466639 w042391 1 := by
  refine ⟨⟨v929462, ?_⟩, fun b => ?_, fun _ => one_le_two, fun b q _ => ?_⟩
  · have hind : AlgebraicIndependent ℚ v929462 :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
    have hr : Set.range v929462 = {RatFunc.X} := Set.range_const
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top, hr,
      RatFunc.adjoin_X]
    infer_instance
  · obtain ⟨s, ε, hs, hA, -⟩ := w816636 b
    obtain ⟨φ, -⟩ := w867373 hs hA
    have : Algebra.Smooth ℚ (Polynomial ℚ) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv φ
  · obtain ⟨s, ε, hs, hA, hε, he⟩ := w816636 b
    obtain ⟨φ, hφ⟩ := w867373 hs hA
    have : IsPrincipalIdealRing (v532100.w667821 b) := IsPrincipalIdealRing.of_surjective φ φ.surjective
    let _ : Unique (Fin w042391.count) := inferInstanceAs (Unique (Fin 1))
    let _ : Unique (Fin w042391.size) := inferInstanceAs (Unique (Fin 1))
    refine w116988 w042391 (φ (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1))) ?_
      (fun j l => by rw [he, hφ]) q
    have hsq : Squarefree (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C (1 : ℚ))) :=
      (associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 hε.isUnit)).squarefree_iff.2
        (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
    intro a ⟨c, hc⟩
    have := hsq (φ.symm a) ⟨φ.symm c, by rw [← map_mul, ← map_mul, ← hc, φ.symm_apply_apply]⟩
    simpa using this.map φ

end w439130.w633140.w969155

namespace w439130.w633140

theorem w669644 : w868163 := by
  intro h h₂
  obtain ⟨h₁, -⟩ := h ℚ (RatFunc ℚ) v532100 w969155.w042391 1 w969155.w533889
  refine ⟨RatFunc ℚ, inferInstance, w058709, v532100, w969155.w042391, rfl, fun _ => rfl, w969155.w533889,
    fun hs => h₁.1 hs ⟨1, 2, v929462, coeff, (h₂ _ _ _ _ 1 1 2 v929462 coeff w969155.w533889).2 w463426⟩,
    fun G e _ hG => ?_⟩
  have h0 : v243971 G = 0 := Polynomial.funext fun t => by
    have := hG (![1, t] : Fin 2 → ℚ) (w490328 t)
    simpa using (w487203 G t).symm.trans this
  exact (w487203 G RatFunc.X).trans (by rw [h0, map_zero])

end w439130.w633140
