import P.M04125
import P.M33800
import P.M83573
import P.M84576
import P.M69078

noncomputable section
namespace w439130.w660845
open NumberField Polynomial IntermediateField Module
open w845435 (w340002 w569116)
open D (w387038 w042895 w308761 w940678 v409239)

namespace w462383
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra w340002 Ω]

theorem w324167 (C : w569116 Ω) (i : K →+* w340002) (s : Ω) (P : K[X][X]) :
    C.d (P.eval₂ (eval₂RingHom ((algebraMap w340002 Ω).comp i) C.t) s) =
      (v409239 P).eval₂ (eval₂RingHom ((algebraMap w340002 Ω).comp i) C.t) s +
        (derivative P).eval₂ (eval₂RingHom ((algebraMap w340002 Ω).comp i) C.t) s * C.d s := by
  set ψ := eval₂RingHom ((algebraMap w340002 Ω).comp i) C.t with hψ
  have hρ : ∀ f : K[X], ψ f = aeval C.t (f.map i) := fun f => by rw [aeval_def, eval₂_map]; rfl
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (v409239 P).eval₂ ψ s = ∑ j ∈ P.support, ψ (derivative (P.coeff j)) * s ^ j := by
    simp only [v409239, Polynomial.sum_def, eval₂_finsetSum, eval₂_monomial]
  have w694113 : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, w694113, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hρ (P.coeff j), Derivation.map_aeval, C.w503969, derivative_map, ← hρ,
    ← hρ]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem w184920 [NumberField K] {F : w387038 K} {n : ℕ} (hF : F.IsHomogeneous n) : D.v074802 (w940678 F) ≤ D.v088786 F := by
  classical
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 1) F.support := fun m hm m' hm' h => by
    have h1 := D.w980936.w697161 hF hm
    have h2 := D.w980936.w697161 hF hm'
    have h3 : m 1 = m' 1 := h
    ext j
    fin_cases j
    · show m 0 = m' 0
      omega
    · exact h3
  have w734129 : ∀ j, (w940678 F).coeff j = ∑ m ∈ F.support, if j = m 1 then F.coeff m else 0 := fun j => by
    rw [D.w163648, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
  have hsub : (w940678 F).support ⊆ F.support.image fun m => m 1 := fun j hj => by
    rw [Polynomial.mem_support_iff, w734129] at hj
    obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_image.2 ⟨m, hm, (ite_ne_right_iff.1 h).1.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => D.w991617.w091275 _).trans ?_
  rw [Finset.sum_image hinj]
  refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
  rw [w734129, Finset.sum_eq_single_of_mem m hm fun m' hm' w713276 => if_neg fun h => w713276 (hinj hm' hm h.symm), if_pos rfl]

theorem v449027 (i : K →+* w340002) [Algebra.IsAlgebraic K (AlgebraicClosure K)] (C : w569116 Ω) (s : Ω) (l : ℕ) {G : K[X][X]}
    (hm : G.Monic) (w795580 : G.natDegree = C.v838020) (h2 : 2 ≤ C.v838020) (w082701 : w340002⟮C.t, s⟯ = ⊤)
    (hs : G.eval₂ (eval₂RingHom ((algebraMap w340002 Ω).comp i) C.t) s = 0)
    (hR : ∀ A B : w340002[X], B ≠ 0 → (Algebra.norm w340002⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.v838020 < B.natDegree) :
    w225675 G (derivative G) ≠ 0 ∧ (∀ h : K[X], h ∣ w225675 G (derivative G) →
      h ∣ w225675 G ((l : K[X][X]) * derivative G - v409239 G) → h.natDegree + C.v838020 < (w225675 G (derivative G)).natDegree) ∧
      Irreducible (G.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  have : FiniteDimensional w340002⟮C.t⟯ Ω := C.finite
  let w358817 : K[X] →+* w340002⟮C.t⟯ := eval₂RingHom ((algebraMap w340002 w340002⟮C.t⟯).comp i) (AdjoinSimple.gen w340002 C.t)
  set ψ : K[X] →+* Ω := eval₂RingHom ((algebraMap w340002 Ω).comp i) C.t with w712321
  have hψ : (algebraMap w340002⟮C.t⟯ Ω).comp w358817 = ψ := Polynomial.ringHom_ext (fun r => by simp [w358817, ψ]) (by simp [w358817, ψ])
  have w000881 : ∀ P : K[X][X], aeval s (P.map w358817) = P.eval₂ ψ s := fun P => by rw [aeval_def, eval₂_map, hψ]
  have htop : w340002⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact w082701)
  have hsi : IsIntegral w340002⟮C.t⟯ s := .of_finite _ s
  have w159613 : G.map w358817 = minpoly w340002⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hm.map w358817)
      (minpoly.dvd _ s (by rw [w000881]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hm.natDegree_map, w795580, ← this]
    rfl
  have hnorm : ∀ p : w340002⟮C.t⟯[X], Algebra.norm w340002⟮C.t⟯ (AdjoinRoot.mk (minpoly w340002⟮C.t⟯ s) p) =
      Algebra.norm w340002⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly w340002⟮C.t⟯ s) ≃ₐ[w340002⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : K[X][X], w358817 (w225675 G H) = Algebra.norm w340002⟮C.t⟯ (H.eval₂ ψ s) := fun H => by
    rw [w225675, D.w662468 w358817 hm, w159613, hnorm, w000881]
  have hd := w324167 C i s G
  rw [← w712321, hs, map_zero] at hd
  have hf : ((l : K[X][X]) * derivative G - v409239 G).eval₂ ψ s = (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    rw [eval₂_sub, eval₂_mul, eval₂_natCast]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← w000881, ← derivative_map, w159613]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  have hΔ : w358817 (w225675 G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hρ : ∀ P, ((w358817 P : w340002⟮C.t⟯) : Ω) = aeval C.t (P.map i) := fun P => by
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => f P) hψ
  refine ⟨fun h => hΔ (by rw [h, map_zero]), ?_, ?_⟩
  · rintro h ⟨k, hk⟩ ⟨m, hm'⟩
    have hΦ := hres ((l : K[X][X]) * derivative G - v409239 G)
    rw [hf, map_mul, ← hres, hk, hm', map_mul, map_mul, mul_assoc] at hΦ
    rw [hk, map_mul] at hΔ
    have w062960 := mul_left_cancel₀ (left_ne_zero_of_mul hΔ) hΦ
    have w767044 : h ≠ 0 := fun h0 => left_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have w532320 : k ≠ 0 := fun h0 => right_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have hN := hR (m.map i) (k.map i) (Polynomial.map_ne_zero w532320) (by rw [← hρ, ← hρ, w062960]; push_cast; ring)
    rw [natDegree_map] at hN
    rw [hk, natDegree_mul w767044 w532320]
    omega
  · let _ : Algebra K w340002 := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] w340002 := IsAlgClosed.lift
    let w979515 : (AlgebraicClosure K)[X] →+* w340002⟮C.t⟯ :=
      eval₂RingHom ((algebraMap w340002 w340002⟮C.t⟯).comp j.toRingHom) (AdjoinSimple.gen w340002 C.t)
    have hcomp : w979515.comp (mapRingHom (algebraMap K (AlgebraicClosure K))) = w358817 := by
      refine Polynomial.ringHom_ext (fun r => ?_) (by simp [w979515, w358817])
      simp only [w979515, w358817, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl
    refine Monic.irreducible_of_irreducible_map w979515 _ (hm.map _) ?_
    rw [Polynomial.map_map, hcomp, w159613]
    exact minpoly.irreducible hsi

end w462383

theorem w723584 : w462383 := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF w082701 hs hR
  have hs' : (w308761 G).eval₂ (eval₂RingHom ((algebraMap w340002 Ω).comp i) C.t) s = 0 := by
    rw [w308761, eval₂_map, ← hs]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp
  obtain ⟨h0, h1, hirr⟩ := w462383.v449027 i C s l (D.w284608 hF) (D.w476420 hF) h2 w082701 hs' hR
  have hhom : ∀ j, (G.coeff j).IsHomogeneous (a * (C.v838020 - j)) := fun j => by
    rcases le_or_gt j C.v838020 with h | h
    · exact hF.hom j h
    · rw [coeff_eq_zero_of_natDegree_lt (hF.deg ▸ h)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  refine ⟨⟨ha, h2, ⟨D.w284608 hF, D.w476420 hF, fun j => ?_⟩, h0, h1⟩, hirr, ?_, fun t₀ s₀ => ?_⟩
  · rw [D.w401135]
    exact D.w588331 (hhom j)
  · refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
      fun j _ _ => Finset.sum_nonneg fun _ _ => D.w991617.w091275 _)
    rw [D.w401135]
    exact w462383.w184920 (hhom j)
  · rw [D.w672347, w308761, eval_map, ← coe_evalRingHom, hom_eval₂, coe_evalRingHom, eval_C]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp

end w439130.w660845
