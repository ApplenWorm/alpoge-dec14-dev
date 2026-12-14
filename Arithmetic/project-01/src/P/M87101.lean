module
public import P.M81242

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial w439130.w966260.w930355

private theorem w610313 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : w526300 (rename f P) = w526300 P := by
  classical
  unfold w526300
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem w945174 {F₀ F : Type} [Field F₀] [Field F] [Algebra F₀ F] {𝒢 : Germ F₀} {𝒢' : Germ F}
    (ε : 𝒢.v938478 𝒢') {X L : ℕ} {f : 𝒢.K} (h : 𝒢.w799124 X L f) : 𝒢'.w799124 X L (ε.j f) := by
  obtain ⟨hA, P, hP, hS, hP0⟩ := h
  have hinj : Function.Injective (Option.map ε.e) := Option.map_injective ε.e.injective
  refine ⟨(ε.val f hA).1, rename (Option.map ε.e) P, fun h0 => hP (rename_injective _ hinj ?_), ?_, ?_⟩
  · rw [h0, map_zero]
  · exact ⟨(totalDegree_rename_le _ _).trans hS.1, (w610313 hinj P).le.trans hS.2⟩
  · have hcomp : (fun o : Option (Fin 𝒢'.s) => o.elim (ε.j f) 𝒢'.T) ∘ Option.map ε.e =
        fun o : Option (Fin 𝒢.s) => ε.j.toIntAlgHom (o.elim f 𝒢.T) := by
      funext o
      cases o <;> simp [ε.coord]
    rw [aeval_rename, hcomp, ← comp_aeval_apply, hP0, map_zero]

private def w266134 : w439130.V.v294081 ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩

private theorem w420834 :
    IsTranscendenceBasis ℚ (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun y => ?_⟩⟩
  exact isAlgebraic_algebraMap (⟨y, Subalgebra.algebraMap_mem _ y⟩ : Algebra.adjoin ℚ (Set.range Fin.elim0))

private def w642017 : Germ ℚ where
  K := ℚ
  s := 0
  T := Fin.elim0
  basis := w420834
  D := Fin.elim0
  dual i := Fin.elim0 i
  z := w266134
  isLocal _ _ _ := Subring.mem_top _
  w348245 := by simp [w266134, Subfield.closure_univ]
  mem i := Fin.elim0 i

private theorem w712624 {K : Type} [Field K] [CharZero K] (x : Fin 0 → K)
    {H : MvPolynomial (Fin 0) ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  have hc : H.coeff 0 ≠ 0 := fun h0 => hH (by rw [eq_C_of_isEmpty H, h0, map_zero])
  rw [eq_C_of_isEmpty H, aeval_C, algebraMap_int_eq, eq_intCast]
  exact Int.cast_ne_zero.mpr hc

theorem w055323 : w716025 := by
  refine ⟨fun F₀ F _ _ _ 𝒢 𝒢' ε X L f h => w945174 ε h, w642017, rfl, fun a L L' J ha hL w513829 => ?_⟩
  refine ⟨Nat.zero_le a, ha, hL, le_rfl, 0, ?_, fun H hH _ => w712624 _ hH⟩
  have w463900 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hpos : (0 : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [zero_add]
  calc ((2 ^ size L' : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left w463900 hpos
    _ ≤ J := by rw [mul_one]; exact w513829

end w439130.V.w121505
