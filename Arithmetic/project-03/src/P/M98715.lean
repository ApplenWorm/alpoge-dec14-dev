module
public import P.M99488
public import P.M75680
public import P.M16253

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w217716
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Nat

namespace w796349

theorem v559863 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : w886516 w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [← not_lt, ← not_lt, (w'.valuation L').one_lt_val_iff ((map_ne_zero _).2 hc),
    (w.valuation L).one_lt_val_iff hc, ← map_inv₀]
  exact not_congr (h c⁻¹)

theorem w274840 {L L₂ L₃ : Type} [Field L] [NumberField L] [Field L₂] [NumberField L₂]
    [Field L₃] [NumberField L₃] (f : L →+* L₂) (f' : L₂ →+* L₃) {w : HeightOneSpectrum (𝓞 L)}
    {w₂ : HeightOneSpectrum (𝓞 L₂)} {w₃ : HeightOneSpectrum (𝓞 L₃)}
    (h : @w886516 L L₂ _ _ _ _ f.toAlgebra w w₂)
    (h' : @w886516 L₂ L₃ _ _ _ _ f'.toAlgebra w₂ w₃) :
    @w886516 L L₃ _ _ _ _ (f'.comp f).toAlgebra w w₃ :=
  fun c => (h' (f c)).trans (h c)

theorem w916673 {K : Type} [Field K] (V : Subring K) (hV : ∀ x : K, x ∈ V ∨ x⁻¹ ∈ V)
    {S : Set K} (hS : S ⊆ V) {y : K} (hy : IsIntegral (Algebra.adjoin ℤ S) y) : y ∈ V := by
  let V' : ValuationSubring K := { V with mem_or_inv_mem' := hV }
  have hle : (Algebra.adjoin ℤ S).toSubring ≤ V'.toSubring := fun s hs =>
    Algebra.adjoin_le (S := subalgebraOfSubring V) hS hs
  obtain ⟨p, hp, hpy⟩ := hy
  have hyV : IsIntegral V' y :=
    ⟨p.map (Subring.inclusion hle), hp.map _, by rw [Polynomial.eval₂_map]; exact hpy⟩
  obtain ⟨v, w573381⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyV
  exact w573381 ▸ v.2

variable {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)

theorem w654291 :
    IntermediateField.adjoin L (Set.range (w944897 hM ρ)) = ⊤ := by
  apply IntermediateField.lift_injective (w508860 hM ρ)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem w027409 (hρ : ρ (X (w450659 hM)) ≠ 0) :
    w944897 hM ρ (w450659 hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem w642184 {l δ : ℕ} (hl : l.Prime) (hδ : l ≤ δ) (g : ℕ) :
    (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ δ ! ^ (6 * g) := by
  haveI := Fact.mk hl
  have w573381 : 1 ≤ padicValNat l δ ! :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero δ) (Nat.dvd_factorial hl.pos hδ)
  have h₁ : (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ l ^ (padicValNat l δ ! * (6 * g)) := by
    rw [← pow_mul]
    exact pow_dvd_pow l (by nlinarith)
  have h₂ : l ^ (padicValNat l δ ! * (6 * g)) ∣ δ ! ^ (6 * g) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd pow_padicValNat_dvd _
  exact h₁.trans h₂

end w796349

open w796349 in
theorem w194174 (w351038 : w791599) : w796349 := by
  have w064394 := w327550
  have w095606 := w402121
  intro w719167 hUp w577631 w947722 g M hM L _ _ F _ _ ρ δ hρ w795580 halg ⟨x, hx⟩ w
  obtain ⟨L₂, _, _, _, K₂, _, _, _, _, _, _, w₂, a, hw₂, htop, ha, hx₀, hind, hint⟩ :=
    w719167 L (w508860 hM ρ) g (w935068 g M) (w944897 hM ρ) (w450659 hM) x w
      (w654291 hM ρ) (w027409 hM ρ hρ) hx
  obtain ⟨hfin, hle⟩ := w795580 L₂ K₂ a htop hind
  have : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  have hsq : (algebraMap L₂ K₂).comp (algebraMap L L₂) =
      (algebraMap (w508860 hM ρ) K₂).comp (algebraMap L (w508860 hM ρ)) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hreg := w064394 L (w508860 hM ρ) L₂ K₂ (algebraMap _ K₂) halg hsq htop
  obtain ⟨l, hl, w815067⟩ := w308253 w₂
  obtain ⟨r, hr0, hr, hD⟩ : ∃ r : ℕ, r ≠ 0 ∧ r ^ g ∣ δ ! ^ (6 * g) ∧ ¬w567142 K₂ w₂
      (fun L₃ K₃ _ _ _ _ _ w₃ => ¬∃ (u₀ : Fin g → L₃) (O : Subalgebra (𝓞 L₃) K₃),
        (∀ i, w₃.valuation L₃ (u₀ i) ≤ 1) ∧ w449565 w₃ O fun i =>
          (algebraMap K₂ K₃ (w587932 hM ρ (a i.succ) / w587932 hM ρ (a 0)) -
            algebraMap L₃ K₃ (u₀ i)) / (r : K₃)) := by
    rcases lt_or_ge δ l with hδ | hδ
    · exact ⟨1, one_ne_zero, by simp, w577631 L₂ K₂ g δ l w₂ _ hl w815067 hδ hreg hind hfin hle⟩
    · exact ⟨_, pow_ne_zero _ hl.ne_zero, w642184 hl hδ g,
        w947722 L₂ K₂ g δ l w₂ _ hl w815067 trivial hreg hind hfin hle⟩
  by_contra hgoal
  apply hD
  intro L₃ K₃ _ _ _ _ _ _ w₃ hcomp w448920 hP
  obtain ⟨u₀, O, w407711, hO⟩ := hP
  apply hgoal
  letI : Algebra L L₃ := ((algebraMap L₂ L₃).comp (algebraMap L L₂)).toAlgebra
  have hw₃ : w886516 w w₃ := w274840 (algebraMap L L₂) (algebraMap L₂ L₃) hw₂ w448920
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := w095606 L L₃ w w₃ hw₃
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L' K' _ _ _ _ _ b w330850 j hj w' hw'
  have w246939 : j = b.comp a₁ := RingHom.ext fun t =>
    (algebraMap L' K').injective (RingHom.congr_fun (hj.trans w330850.1) t)
  subst w246939
  obtain ⟨β, hβ, w557776⟩ := hL₁ L' b w' hw'
  have : FiniteDimensional L L₃ := Module.Finite.of_restrictScalars_finite ℚ L L₃
  have hpq : (algebraMap L₃ K₃).comp (algebraMap L L₃) =
      ((algebraMap K₂ K₃).comp (algebraMap (w508860 hM ρ) K₂)).comp
        (algebraMap L (w508860 hM ρ)) := by
    ext t
    have h1 := RingHom.congr_fun hcomp.1 (algebraMap L L₂ t)
    have h2 := RingHom.congr_fun hsq t
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    show algebraMap L₃ K₃ (algebraMap L₂ L₃ (algebraMap L L₂ t)) = _
    rw [← h1, h2]
  have hT₀ : ∀ e : L₂, algebraMap L₂ K₂ e ∈ (Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (w508860 hM ρ) K₂)))).comap
        (algebraMap K₂ K₃) := fun e => by
    rw [Subfield.mem_comap, ← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
    exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
  have hgen : IntermediateField.adjoin L₂ (Set.range (algebraMap (w508860 hM ρ) K₂)) ≤
      Subfield.toIntermediateField _ hT₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨θ, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨θ, rfl⟩)
  have w682047 : Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (w508860 hM ρ) K₂))) = ⊤ := by
    rw [eq_top_iff, ← hcomp.2.2, Subfield.closure_le]
    rintro _ (⟨t, rfl⟩ | ⟨y, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨t, rfl⟩)
    · exact hgen (by rw [htop]; trivial)
  obtain ⟨κ, w450747, w493947, w827205⟩ := w351038 L (w508860 hM ρ) L₃ K₃ L' K' (algebraMap L₃ K₃)
    ((algebraMap K₂ K₃).comp (algebraMap _ K₂)) (b.comp a₁) (algebraMap L' K') (algebraMap _ K') β
    halg hpq w682047 w330850 hβ
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₃ L')
  letI : Algebra L₃ L' := β.toAlgebra
  letI : Algebra K₃ K' := κ.toAlgebra
  obtain ⟨O', w494166, w018397⟩ := hUp L₃ K₃ g w₃ O _ hO L' K' w' w827205 w557776
  have w745081 : ∀ j, (w587932 hM ρ (fun c => β (algebraMap L₂ L₃ (a j c))) : K') =
      κ (algebraMap K₂ K₃ (w587932 hM ρ (a j))) := by
    intro j
    simp only [w587932, map_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    · have h1 := RingHom.congr_fun w493947 (algebraMap L₂ L₃ (a j c))
      have h2 := RingHom.congr_fun hcomp.1 (a j c)
      simp only [RingHom.comp_apply] at h1 h2
      rw [h2, h1]
    · exact (RingHom.congr_fun w450747 (w944897 hM ρ c)).symm
  have : CharZero K₃ := charZero_of_injective_algebraMap (algebraMap L₃ K₃).injective
  have hV : ∀ y : K₂, y ∈ O.toSubring.comap (algebraMap K₂ K₃) ∨
      y⁻¹ ∈ O.toSubring.comap (algebraMap K₂ K₃) := fun y => by
    simp only [Subring.mem_comap, map_inv₀]
    exact hO.smooth.1 _
  have w939350 : {t | ∃ e : L₂, w₂.valuation L₂ e ≤ 1 ∧ t = algebraMap L₂ K₂ e} ∪
      Set.range (fun j : Fin g => w587932 hM ρ (a j.succ) / w587932 hM ρ (a 0)) ⊆
        O.toSubring.comap (algebraMap K₂ K₃) := by
    rintro _ (⟨e, he, rfl⟩ | ⟨i, rfl⟩)
    · show algebraMap K₂ K₃ (algebraMap L₂ K₂ e) ∈ O
      rw [← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
      exact (hO.above _).2 ((v559863 w448920 e).2 he)
    · show algebraMap K₂ K₃ (w587932 hM ρ (a i.succ) / w587932 hM ρ (a 0)) ∈ O
      have hr' : (r : K₃) ≠ 0 := Nat.cast_ne_zero.2 hr0
      rw [show algebraMap K₂ K₃ (w587932 hM ρ (a i.succ) / w587932 hM ρ (a 0)) =
        (r : K₃) * ((algebraMap K₂ K₃ (w587932 hM ρ (a i.succ) / w587932 hM ρ (a 0)) -
          algebraMap L₃ K₃ (u₀ i)) / r) + algebraMap L₃ K₃ (u₀ i) by field_simp; ring]
      exact O.add_mem (O.mul_mem (natCast_mem O r) (hO.mem i)) ((hO.above _).2 (w407711 i))
  have w869306 : ∀ c, algebraMap K₂ K₃ (algebraMap (w508860 hM ρ) K₂ (w944897 hM ρ c) /
      w587932 hM ρ (a 0)) ∈ O := fun c => w916673 _ hV w939350 (hint c)
  refine ⟨fun j c => β (algebraMap L₂ L₃ (a j c)), fun i => β (u₀ i), r, O', hr,
    fun j c => (v559863 w557776 _).2 ((v559863 w448920 _).2 (ha j c)), ?_, ?_, ?_⟩
  · rw [w745081]
    exact (map_ne_zero κ).2 ((map_ne_zero _).2 hx₀)
  · intro c
    rw [← (RingHom.congr_fun w450747 (w944897 hM ρ c) :), w745081]
    show κ _ / κ _ ∈ O'
    rw [← map_div₀]
    refine w018397 _ ?_
    rw [RingHom.comp_apply, ← map_div₀]
    exact w869306 c
  · convert w494166 using 1
    funext i
    have w027911 : algebraMap L' K' (β (u₀ i)) = κ (algebraMap L₃ K₃ (u₀ i)) :=
      (RingHom.congr_fun w493947 (u₀ i)).symm
    simp only [Function.comp_apply, w745081]
    rw [w027911]
    show _ = κ _
    rw [map_div₀ κ, map_sub κ, map_div₀ (algebraMap K₂ K₃), map_div₀ κ, map_natCast]

public theorem w907452 : w796349 :=
  w194174 w796349.w258352

end w439130.w611278.w681870.w217716
