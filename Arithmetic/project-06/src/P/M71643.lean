import P.M81678
import P.M90260

noncomputable section
namespace w439130.w660845.w118774
open NumberField Polynomial IntermediateField Module w845435 D

def w431179 {R : Type} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

theorem w268822 {R : Type} [CommRing R] (p : R[X][X]) : w691968 (w431179 p) = p := by
  have h : (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]).comp w431179 = RingHom.id _ := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [w431179]
  exact DFunLike.congr_fun h p

variable {K : Type} [Field K] [NumberField K]

theorem w242303 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (f : 𝓞 K →+* w340002) (g : (𝓞 K)[X][X]) (Q : Fin 2 → Ω) :
    MvPolynomial.aeval Q (w431179 (g.map (mapRingHom f))) = g.eval₂ (eval₂RingHom ((algebraMap w340002 Ω).comp f) (Q 0)) (Q 1) := by
  have h : (MvPolynomial.aeval Q).toRingHom.comp (w431179.comp (mapRingHom (mapRingHom f))) =
      eval₂RingHom (eval₂RingHom ((algebraMap w340002 Ω).comp f) (Q 0)) (Q 1) := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [w431179]
  exact DFunLike.congr_fun h g

def w005858 (κ : ℕ) (A : w340002) (hA : A ≠ 0) : MvPolynomial (Fin 2) w340002 ≃ₐ[w340002] MvPolynomial (Fin 2) w340002 :=
  have w732227 : (MvPolynomial.C A * MvPolynomial.C A⁻¹ : MvPolynomial (Fin 2) w340002) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hA, map_one]
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + (κ : MvPolynomial (Fin 2) w340002) * MvPolynomial.C A⁻¹ * MvPolynomial.X 1,
      MvPolynomial.C A⁻¹ * MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - (κ : MvPolynomial (Fin 2) w340002) * MvPolynomial.X 1,
      MvPolynomial.C A * MvPolynomial.X 1])
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        ring
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) w340002) * w732227)
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        linear_combination ((κ : MvPolynomial (Fin 2) w340002) * MvPolynomial.X 1) * w732227
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) w340002) * w732227)

theorem w549377 (f : 𝓞 K →+* w340002) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (N κ : ℕ) (hN : 1 ≤ N)
    (hG : G₀.totalDegree ≤ N) (hA : f ((w487488 G₀ N).eval (κ : 𝓞 K)) ≠ 0)
    (hirr : Irreducible (MvPolynomial.map f G₀)) :
    Irreducible (w431179 ((w381272 G₀ N ((w487488 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) := by
  set A := f ((w487488 G₀ N).eval (κ : 𝓞 K)) with w948971
  have heq : w431179 ((w381272 G₀ N ((w487488 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f)) =
      MvPolynomial.C (A ^ (N - 1)) * w005858 κ A hA (MvPolynomial.map f G₀) := by
    refine MvPolynomial.funext fun P ↦ ?_
    have h1 : MvPolynomial.eval P (w431179 ((w381272 G₀ N ((w487488 G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) =
        (w381272 G₀ N ((w487488 G₀ N).eval (κ : 𝓞 K)) κ).eval₂ (eval₂RingHom f (P 0)) (P 1) :=
      w242303 (Ω := w340002) f (w381272 G₀ N ((w487488 G₀ N).eval (κ : 𝓞 K)) κ) P
    rw [h1, map_mul, MvPolynomial.eval_C]
    have h2 := w767951 f G₀ N (κ : 𝓞 K) hN hG (P 0) (A⁻¹ * P 1)
    rw [← w948971, mul_inv_cancel_left₀ hA] at h2
    have h3 : MvPolynomial.eval P (w005858 κ A hA (MvPolynomial.map f G₀)) =
        MvPolynomial.eval₂ f ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] G₀ := by
      have h4 : (MvPolynomial.eval P).comp (w005858 κ A hA : MvPolynomial (Fin 2) w340002 →ₐ[w340002] _).toRingHom =
          MvPolynomial.eval ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] := by
        refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
        · simp [w005858]
        · fin_cases j
          · simp [w005858]
            ring
          · simp [w005858]
      have h5 := DFunLike.congr_fun h4 (MvPolynomial.map f G₀)
      simp only [RingHom.coe_comp, Function.comp_apply] at h5
      rw [MvPolynomial.eval_map] at h5
      exact h5
    rw [h3]
    have hNN : A ^ N = A * A ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hNN, mul_assoc] at h2
    exact mul_left_cancel₀ hA h2
  rw [heq]
  refine (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ hA)).map MvPolynomial.C)).mpr ?_
  exact (MulEquiv.irreducible_iff (w005858 κ A hA)).mpr hirr

theorem w666885 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (f : 𝓞 K →+* w340002) (g : (𝓞 K)[X][X])
    (w295639 : g.Monic) (x y : Ω) (A : w340002) (hA : A ≠ 0) (κ : ℕ) (hx : Transcendental w340002 x)
    (w107972 : g.eval₂ (eval₂RingHom ((algebraMap w340002 Ω).comp f) (x - κ * y)) (algebraMap w340002 Ω A * y) = 0) :
    Transcendental w340002 (x - κ * y) := by
  intro halg
  have hint : IsIntegral w340002 (x - κ * y) := halg.isIntegral
  haveI := IntermediateField.isAlgebraic_adjoin_simple hint
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic w340002⟮x - κ * y⟯
  have hmem : x - κ * y ∈ (⊥ : IntermediateField w340002 Ω) := hbot ▸ IntermediateField.mem_adjoin_simple_self w340002 _
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hmem
  have hcomp : ((algebraMap w340002 Ω).comp (evalRingHom b)).comp (mapRingHom f) =
      eval₂RingHom ((algebraMap w340002 Ω).comp f) (x - κ * y) := by
    refine ringHom_ext (fun r ↦ ?_) ?_ <;> simp [← hb]
  have hq : ((g.map (mapRingHom f)).map (evalRingHom b)).Monic := (w295639.map _).map _
  have hqz : aeval (algebraMap w340002 Ω A * y) ((g.map (mapRingHom f)).map (evalRingHom b)) = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact w107972
  have h1 : IsAlgebraic w340002 (algebraMap w340002 Ω A * y) := ⟨_, hq.ne_zero, hqz⟩
  have hy : IsIntegral w340002 y := by
    have h := (isIntegral_algebraMap (R := w340002) (A := Ω) (x := A⁻¹)).mul h1.isIntegral
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  apply hx
  have hxe : x = algebraMap w340002 Ω b + algebraMap w340002 Ω (κ : w340002) * y := by rw [hb, map_natCast]; ring
  rw [hxe]
  exact (isIntegral_algebraMap.add (isIntegral_algebraMap.mul hy)).isAlgebraic

theorem w464133 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (x y : Ω) (A : w340002) (hA : A ≠ 0) (κ : ℕ)
    (hgen : w340002⟮x, y⟯ = ⊤) : w340002⟮x - κ * y, algebraMap w340002 Ω A * y⟯ = ⊤ := by
  set L := w340002⟮x - κ * y, algebraMap w340002 Ω A * y⟯
  have ht : x - κ * y ∈ L := subset_adjoin _ _ (by simp)
  have hay : algebraMap w340002 Ω A * y ∈ L := subset_adjoin _ _ (by simp)
  have hyL : y ∈ L := by
    have h := mul_mem (IntermediateField.algebraMap_mem L A⁻¹) hay
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  have hxL : x ∈ L := by
    have h := add_mem ht (mul_mem (IntermediateField.natCast_mem L κ) hyL)
    rwa [sub_add_cancel] at h
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

end w439130.w660845.w118774
