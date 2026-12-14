module
public import P.M89174
public import P.M78151
public import P.M11298
public import P.M31054
public import P.M46523
public import P.M32321

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w217716.w039529
open NumberField IsDedekindDomain MvPolynomial

variable {g M : ℕ} {hM : 0 < M} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}

theorem w027409 (hρ : ρ (X (w450659 hM)) ≠ 0) :
    w944897 hM ρ (w450659 hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem w843169 : IntermediateField.adjoin L (Set.range (w944897 hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (w508860 hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem w336447 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    [Algebra (w508860 hM ρ) K'] (j : L →+* L')
    (hj : (algebraMap L' K').comp j =
      (algebraMap (w508860 hM ρ) K').comp (algebraMap L (w508860 hM ρ)))
    (a : w935068 g M → L) :
    w587932 hM ρ (fun c => j (a c)) = algebraMap (w508860 hM ρ) K'
      (∑ c, algebraMap L (w508860 hM ρ) (a c) * w944897 hM ρ c) := by
  simp only [w587932, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← RingHom.comp_apply (algebraMap L' K') j, hj, RingHom.comp_apply]

theorem w011520 (a : w935068 g M → L) :
    w587932 hM ρ (L' := L) (K' := w508860 hM ρ) a =
      ∑ c, algebraMap L (w508860 hM ρ) (a c) * w944897 hM ρ c := by
  simp [w587932]

theorem w829734 (hρ : ρ (X (w450659 hM)) ≠ 0) :
    ∑ c, algebraMap L (w508860 hM ρ)
      (if c = w450659 hM then 1 else 0) * w944897 hM ρ c = 1 := by
  simp [apply_ite, ite_mul, w027409 hρ]

theorem w708520 (hA : w365929) (hP : w069399) (hU : w406793)
    (hG : w060234) : w039529 := by
  intro w214339 _ w186936 _ g M hM L _ _ F _ _ ρ δ hρ w795580 halg w592256
  obtain ⟨w435247, hind, hint⟩ := hA L (w508860 hM ρ) g _ (w944897 hM ρ)
    w843169 w592256
  obtain ⟨u, hu⟩ : ∃ u : Fin g → w508860 hM ρ,
      u = fun j => ∑ c, algebraMap L _ (w435247 j c) * w944897 hM ρ c := ⟨_, rfl⟩
  rw [← hu] at hind hint
  let a' : Fin (g + 1) → w935068 g M → L :=
    Fin.cons (fun c => if c = w450659 hM then 1 else 0) w435247
  have w799991 : ∑ c, algebraMap L (w508860 hM ρ) (a' 0 c) * w944897 hM ρ c = 1 :=
    w829734 hρ
  have w120992 : ∀ i, ∑ c, algebraMap L (w508860 hM ρ) (a' i.succ c) *
      w944897 hM ρ c = u i := fun i => by simp [a', hu]
  have hu' : (fun i : Fin g => w587932 hM ρ (L' := L) (K' := w508860 hM ρ)
      (a' i.succ) / w587932 hM ρ (a' 0)) = u := by
    funext i
    rw [w011520, w011520, w799991, div_one, w120992]
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u))
      (w508860 hM ρ) := by
    have h := (w795580 L (w508860 hM ρ) a' (by simp) (by rw [hu']; exact hind)).1
    rwa [hu'] at h
  have w802162 : IsTranscendenceBasis L u := by
    obtain ⟨x, hx⟩ := w592256
    exact hind.isTranscendenceBasis_of_trdeg_le_of_finite hx.cardinalMk_eq_trdeg.ge
  obtain ⟨θ, f, A, B, D, hadj, w295639, w432456, w358853, hD⟩ := hP L _ g u hind hfin
  obtain ⟨S, hS⟩ := hG L (w508860 hM ρ) g u θ f A B D (w935068 g M)
    (Fin g × w935068 g M) (w944897 hM ρ) (fun p => w435247 p.1 p.2) w802162 halg hadj w432456 hD
    hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hc : w765773 b (algebraMap L (w508860 hM ρ)) (algebraMap L' K')
      (algebraMap (w508860 hM ρ) K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨w105903, w322553, w833937, hf, hB', w348618, w093420, he, hs⟩ :=
    hS L' K' b (algebraMap _ K') hc w' hw'
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap (w508860 hM ρ) K').comp
    (algebraMap L (w508860 hM ρ))).toAlgebra
  haveI : IsScalarTower L (w508860 hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hj x).symm
  let a'' : Fin (g + 1) → w935068 g M → L' := fun i c => b (a' i c)
  have w745081 : ∀ i, w587932 hM ρ (K' := K') (a'' i) = algebraMap _ K'
      (∑ c, algebraMap L (w508860 hM ρ) (a' i c) * w944897 hM ρ c) :=
    fun i => w336447 b hj (a' i)
  have hT : (fun i : Fin g => w587932 hM ρ (K' := K') (a'' i.succ) /
      w587932 hM ρ (K' := K') (a'' 0)) = algebraMap _ K' ∘ u := by
    funext i
    rw [w745081, w745081, w799991, map_one, div_one, w120992]
    rfl
  have htop := w115538.w994791 b hc
  have w184031 : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap _ K' ∘ u))) K' := by
    have h := (w795580 L' K' a'' htop (by rw [hT]; exact w105903)).1
    rwa [hT] at h
  obtain ⟨O, w741284, w764786, hrank⟩ := w214339 L' K' g (algebraMap _ K' ∘ u) w' w105903
    (Algebra.IsAlgebraic.of_finite _ _)
  have w638319 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) w358853
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨w107972, hres⟩ := hU L' K' g (algebraMap _ K' ∘ u) (algebraMap _ K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O w322553 (w295639.map _) w833937 w638319
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using w348618 d)
    (by obtain ⟨d, hd⟩ := w093420; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    w741284 w764786 hrank
  obtain ⟨O', w716877, w003287⟩ := w186936 L' K' g w' O (algebraMap _ K' ∘ u) w105903 w184031 w741284 w107972 hres
  refine ⟨a'', 0, 1, O', by simp, ?_, ?_, ?_, ?_⟩
  · intro i c
    refine Fin.cases ?_ (fun i => ?_) i
    · by_cases h : c = w450659 hM <;> simp [a'', a', h]
    · simpa [a'', a'] using he (i, c)
  · rw [w745081, w799991, map_one]
    exact one_ne_zero
  · intro c
    rw [w745081, w799991, map_one, div_one, ← SetLike.mem_coe, w716877]
    exact hs O w741284 c
  · convert w003287 using 1
    rw [← hT]
    funext i
    simp

end w439130.w611278.w681870.w217716.w039529

namespace w439130.w611278.w681870.w217716

public theorem w065730 : w039529 :=
  w039529.w708520 w039529.w425308 w039529.w477814
    w039529.w793029 w039529.v037842

end w439130.w611278.w681870.w217716
