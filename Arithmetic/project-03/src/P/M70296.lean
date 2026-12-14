import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w691016

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem v400669 {P : ValuationSubring K} {x : K} (h : x ∉ P) : x⁻¹ ∈ P :=
  (P.mem_or_inv_mem x).resolve_left h

theorem w102670 {s : Set K} (P : ValuationSubring K) (hP : Over F P) (hs : s ⊆ P) :
    (Algebra.adjoin F s : Set K) ⊆ P := by
  let B : Subalgebra F K := { P.toSubring with algebraMap_mem' := hP }
  exact Algebra.adjoin_le (S := B) hs

theorem w173008 (w430579 : w654132) (hPa : w710782) (D : Subalgebra F K) (hD : w967832 D)
    (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K) (hc : c ≠ 0)
    (hS : ∀ P ∈ S, (D : Set K) ⊆ P) (ha : ∀ P ∈ S, a P ∈ P) (hc' : ∀ P ∈ S, c⁻¹ ∈ P) :
    ∃ f ∈ D, ∀ P ∈ S, c * (f - a P) ∈ P := by
  have : IsDedekindDomain D.toSubring := hD.w535623
  have : IsFractionRing D.toSubring K := hD.fraction
  obtain ⟨f, hf₁, hf₂⟩ := hPa K D.toSubring inferInstance inferInstance S a c hS
  refine ⟨f, ?_, hf₁⟩
  have hmem := (w430579 K D.toSubring inferInstance inferInstance).1 D.toSubring le_rfl f
    (fun W hW => by
      by_cases h : W ∈ S
      · have e : f = c⁻¹ * (c * (f - a W)) + a W := by field_simp; ring
        rw [e]
        exact add_mem (mul_mem (hc' W h) (hf₁ W h)) (ha W h)
      · exact hf₂ W h hW)
  exact hmem

end w691016

theorem w691016 : w249366 := by
  classical
  intro w047115 hPl w430579 hPa hCA M Γ Q A ψ hA hψ
  have w498694 : v510282 M.F M.K := M.function.1
  have w366857 : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  have w774950 : ψ ≠ 0 := by
    rintro rfl
    exact hψ (isAlgebraic_zero)
  obtain ⟨hcov, hsub, -, -, -⟩ := w047115 M.F M.K w498694 ψ⁻¹ w366857
  have hfin := (hPl M.F M.K w498694).1 ψ
  constructor
  · intro b hb
    obtain ⟨ch, hch, hle, -⟩ := hA.w667821
    obtain ⟨hD, -, w782524⟩ := hCA M ch hch
    have w539228 : {P : ValuationSubring M.K | Over M.F P ∧ (A : Set M.K) ⊆ P ∧ ψ ∉ P}.Finite :=
      hfin.subset fun P h => ⟨h.1, h.2.2⟩
    obtain ⟨f, w162464, hf⟩ := w691016.w173008 w430579 hPa _ hD w539228.toFinset (fun _ => b) ψ w774950
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact w691016.w102670 P hP.1 fun x hx => hP.2.1 (hle hx))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (w691016.v400669 hP.2.2) hb)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact w691016.v400669 hP.2.2)
    obtain ⟨a', ha', w741467⟩ := (w782524 f).1 w162464
    refine ⟨a', ha', a' • f, hle w741467, fun P hP w261986 w524576 => ?_⟩
    have w572634 : P ∈ w539228.toFinset := (Set.Finite.mem_toFinset _).2 ⟨hP, w261986, w524576⟩
    have hc : algebraMap M.O M.K a' ∈ P := by
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
      exact hP _
    have e : ψ * (a' • b - a' • f) = -(algebraMap M.O M.K a') * (ψ * (f - b)) := by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [e]
    exact mul_mem (neg_mem hc) (hf P w572634)
  · intro a c y hc hca
    let ap : ValuationSubring M.K → M.K := fun P =>
      if (A : Set M.K) ⊆ P then a else algebraMap M.F M.K y
    have hu0 : algebraMap M.F M.K (algebraMap M.O M.F c) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap M.F M.K).injective,
        map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)]
      exact hc
    obtain ⟨b, w639603, hb⟩ := w691016.w173008 w430579 hPa _ hcov.1 hfin.toFinset ap ψ w774950
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (w691016.v400669 hP.2))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        simp only [ap]
        split_ifs with w261986
        · have e : a = (algebraMap M.F M.K (algebraMap M.O M.F c))⁻¹ * (c • a) := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
              inv_mul_cancel₀ hu0, one_mul]
          rw [e, ← map_inv₀]
          exact mul_mem (hP.1 _) (w261986 hca)
        · exact hP.1 y)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact w691016.v400669 hP.2)
    refine ⟨b, w639603, fun P hP w261986 w524576 => ?_, fun P hP w261986 w524576 => ?_⟩
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, w524576⟩)
      simpa [ap, w261986] using h
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, w524576⟩)
      simpa [ap, w261986] using h

end w439130.w285463
