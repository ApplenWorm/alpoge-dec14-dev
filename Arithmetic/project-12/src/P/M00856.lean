import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w315120

theorem w265423 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    w016495 (fun i => f (u i)) = f (w016495 u) := by
  simp only [w016495, w324735, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem w967522 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : R × R) :
    v477196 (f P.1, f P.2) = fun i => f (v477196 P i) := by
  funext i
  fin_cases i <;> simp [v477196, map_ofNat]

end w315120

theorem w315120 : w631774 := by
  intro w116842 w645112 F _ _
  obtain ⟨d, w579870, hd⟩ := w645112
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  set R : Set (AlgebraicClosure F) := {x | (d.map (algebraMap ℚ (AlgebraicClosure F))).IsRoot x}
    with hR
  have w897961 : R.Finite := Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero w579870)
  set T : Set (AlgebraicClosure F) :=
    ⋃ x ∈ R, {y | (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + x + 2)).IsRoot y} with hT
  have w286934 : T.Finite := w897961.biUnion fun x _ =>
    Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero two_pos _)
  apply Set.Finite.of_finite_image (f := fun u : Fin 4 → F => fun i => f (u i))
  · apply ((w897961.prod w286934).image v477196).subset
    rintro _ ⟨u, ⟨h3, hsum, w340610, hnot⟩, rfl⟩
    have hs : ∑ i, f (u i) = 0 := by rw [← map_sum, hsum, map_zero]
    have ho : w016495 (fun i => f (u i)) = 0 := by
      rw [w315120.w265423, w340610, map_zero]
    obtain ⟨c, hc | ⟨P, hP, w860387⟩⟩ := (w116842 (AlgebraicClosure F) _).1 ⟨hs, ho⟩
    · exfalso
      have h := congrFun hc 3
      simp [h3] at h
    · have hc1 : c = 1 := by
        have h := congrFun w860387 3
        simp [h3, v477196, map_ofNat] at h
        exact h
      subst hc1
      rw [one_smul] at w860387
      have hPc : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
      have w432456 : P.1 ∈ R := by
        by_contra hnr
        have w713276 : Polynomial.aeval P.1 d ≠ 0 := by
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        obtain ⟨hx, hy⟩ := hd (AlgebraicClosure F) f.fieldRange P hP w713276
          (fun i => by rw [← congrFun w860387 i]; exact RingHom.mem_fieldRange_self f (u i))
        obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 hx
        obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 hy
        apply hnot
        refine ⟨(x, y), ?_, ?_⟩
        · apply f.injective
          show f (y ^ 2) = f (x ^ 3 + x + 2)
          simp only [map_pow, map_add, map_ofNat, hx, hy]
          exact hPc
        · funext i
          apply f.injective
          have h := congrFun (w315120.w967522 f (x, y)) i
          simp only at h
          rw [← h, hx, hy]
          exact (congrFun w860387 i).symm
      refine ⟨P, ⟨w432456, ?_⟩, w860387.symm⟩
      rw [hT, Set.mem_iUnion₂]
      exact ⟨P.1, w432456, by simp [Polynomial.IsRoot, hPc]⟩
  · intro u _ v _ h
    funext i
    exact f.injective (congrFun h i)

end w439130.w242815
