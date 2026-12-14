import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w884426

open Module IntermediateField IsLocalRing

variable {M : v827334}

def v692533 (ψ : M.K) (A : Subalgebra M.O M.K) : AddSubgroup M.K where
  carrier := {x | w138053 ψ A x}
  add_mem' {x y} hx hy := by
    have hx' : w138053 ψ A x := hx
    have hy' : w138053 ψ A y := hy
    intro P hP hA hψ
    rw [mul_add]
    exact add_mem (hx' P hP hA hψ) (hy' P hP hA hψ)
  zero_mem' := by
    intro P _ _ _
    rw [mul_zero]
    exact P.zero_mem
  neg_mem' {x} hx := by
    have hx' : w138053 ψ A x := hx
    intro P hP hA hψ
    rw [mul_neg]
    exact neg_mem (hx' P hP hA hψ)

lemma w675792 {ψ : M.K} {A : Subalgebra M.O M.K} {a x : M.K} (ha : a ∈ A)
    (hx : w138053 ψ A x) : w138053 ψ A (a * x) := by
  intro P hP hA hψ
  rw [mul_left_comm]
  exact mul_mem (hA ha) (hx P hP hA hψ)

lemma w117063 {Γ : w233111 M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    {ψ t x : M.K} (hA : w214054 Γ Q A) (ht : w148481 ψ A t) (hx : x ∈ A)
    (w573381 : w138053 ψ A x) : ∃ a' ∈ A, x = t * a' := by
  refine (ht.2 x hx).1 ?_
  refine hA.normal (x * ψ) ?_
  intro P hP w261986
  by_cases hψ : ψ ∈ P
  · exact mul_mem (w261986 hx) hψ
  · rw [mul_comm]
    exact w573381 P hP w261986 hψ

lemma w129262 {F K : Type} [Field F] [Field K] [Algebra F K] {ψ : K}
    (hψ : Transcendental F ψ) : Transcendental F ψ⁻¹ :=
  fun h => hψ (IsAlgebraic.inv_iff.mp h)

lemma w211602 (w047115 : w508443) {ψ : M.K} (hψ : Transcendental M.F ψ)
    (A : Subalgebra M.O M.K) {r : M.K} (hr : r ∈ v911682 M.F ψ⁻¹) :
    w138053 ψ A (ψ⁻¹ * r) := by
  intro P hP _ w524576
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left w524576
  have hsub := ((w047115 M.F M.K M.function.1 ψ⁻¹ (w129262 hψ)).2.1 P hP).2 hinv
  rw [← mul_assoc, mul_inv_cancel₀ hψ.ne_zero, one_mul]
  exact hsub hr

lemma w053564 {F K : Type} [Field F] [Field K] [Algebra F K] (ψ : K) : F⟮ψ⁻¹⟯ = F⟮ψ⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self F ψ)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self F ψ⁻¹)

lemma v563462 {O F ι : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [Fintype ι] (g : ι → F) (hg : ∃ i, g i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ d : ι → O, (∀ i, algebraMap O F (d i) = c * g i) ∧ ∃ i, IsUnit (d i) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => ValuationRing.valuation O F (g i)) ⟨hg.choose, Finset.mem_univ _⟩
  have w713276 : g i₀ ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hg
    have h1 := hi₀ i (Finset.mem_univ _)
    rw [h, map_zero] at h1
    exact hi ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le))
  have hint : ∀ i, ∃ d : O, algebraMap O F d = (g i₀)⁻¹ * g i := by
    intro i
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀]
    rw [inv_mul_le_one₀]
    · exact hi₀ i (Finset.mem_univ _)
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr w713276)
  choose d hd using hint
  refine ⟨(g i₀)⁻¹, inv_ne_zero w713276, d, hd, i₀, ?_⟩
  have h1 : algebraMap O F (d i₀) = algebraMap O F 1 := by
    rw [hd, inv_mul_cancel₀ w713276, map_one]
  rw [IsFractionRing.injective O F h1]
  exact isUnit_one

lemma v379560 (hPl : w262670) (w319278 : w597018) {Γ : w233111 M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} {ψ : M.K} (hA : w214054 Γ Q A) (t : Γ.V) (ht : w148481 ψ A t.1)
    (π : M.O) (hπ : π ∈ maximalIdeal M.O) :
    ∃ α : Fin (w479348 M.v760515 Q (Γ.ρ t)) → Γ.V, (∀ j, (α j).1 ∈ A) ∧
      ∀ (d : Fin (w479348 M.v760515 Q (Γ.ρ t)) → M.O) (y : M.K), y ∈ A →
        w138053 ψ A (∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y) →
          ∀ j, d j ∈ maximalIdeal M.O := by
  classical
  obtain ⟨-, -, -, hW⟩ := hPl M.v760515 Γ.L (w319278 M Γ).2.1
  have hball : ∀ σ f, f ∈ v142819 M.v760515 Q σ ↔ Q.valuation f ≤ Q.valuation σ :=
    fun σ => ((hW Q hA.base).2 σ).1
  obtain ⟨v, w573381⟩ : ∃ v : Fin (w479348 M.v760515 Q (Γ.ρ t)) → Quot (v142819 M.v760515 Q 1) (v142819 M.v760515 Q (Γ.ρ t)),
      LinearIndependent M.v760515 v := by
    by_cases hfin : FiniteDimensional M.v760515 (Quot (v142819 M.v760515 Q 1) (v142819 M.v760515 Q (Γ.ρ t)))
    · exact ⟨_, (Module.finBasis M.v760515 _).linearIndependent⟩
    · have h0 : w479348 M.v760515 Q (Γ.ρ t) = 0 := Module.finrank_of_not_finite hfin
      have : IsEmpty (Fin (w479348 M.v760515 Q (Γ.ρ t))) := by
        rw [h0]
        infer_instance
      exact ⟨fun j => (IsEmpty.false j).elim, linearIndependent_empty_type⟩
  have hlift : ∀ j, ∃ a : Γ.V, a.1 ∈ A ∧ ∃ h : Γ.ρ a ∈ v142819 M.v760515 Q 1,
      Submodule.Quotient.mk ⟨Γ.ρ a, h⟩ = v j := by
    intro j
    obtain ⟨⟨f, hf⟩, hfv⟩ := Submodule.Quotient.mk_surjective _ (v j)
    have w606310 : f ∈ (Q : Set Γ.L) := by
      have h1 := (hball 1 f).1 hf
      rw [map_one] at h1
      exact (Q.valuation_le_one_iff f).1 h1
    rw [← hA.image] at w606310
    obtain ⟨a, w772803, rfl⟩ := w606310
    exact ⟨a, w772803, hf, hfv⟩
  choose α w097204 w225469 w128750 using hlift
  refine ⟨α, w097204, fun d y hy w307406 => ?_⟩
  have hxA : ∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y ∈ A :=
    A.add_mem (A.sum_mem fun j _ => A.mul_mem (A.algebraMap_mem _) (w097204 j))
      (A.mul_mem (A.algebraMap_mem _) hy)
  obtain ⟨a', w900486, hxa⟩ := w117063 hA ht hxA w307406
  have hx1 : (∑ j, ⟨_, Γ.base (d j)⟩ * α j + ⟨_, Γ.base π⟩ * ⟨y, hA.le hy⟩ : Γ.V) =
      t * ⟨a', hA.le w900486⟩ := by
    apply Γ.V.subtype_injective
    simp only [map_add, map_sum, map_mul, ValuationSubring.subtype_apply]
    exact hxa
  have hx2 := congrArg Γ.ρ hx1
  simp only [map_add, map_sum, map_mul, Γ.const, (residue_eq_zero_iff π).mpr hπ, map_zero,
    zero_mul, add_zero] at hx2
  have w669171 : Γ.ρ ⟨a', hA.le w900486⟩ ∈ Q := by
    have : Γ.ρ ⟨a', hA.le w900486⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]
      exact ⟨_, w900486, rfl⟩
    exact this
  have hmem : ∑ j, residue M.O (d j) • Γ.ρ (α j) ∈ v142819 M.v760515 Q (Γ.ρ t) := by
    rw [hball]
    simp only [Algebra.smul_def]
    rw [hx2, map_mul]
    exact mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 w669171)
  have w579418 : ∑ j, residue M.O (d j) • v j = 0 := by
    have h1 : ∑ j, residue M.O (d j) • v j = (((v142819 M.v760515 Q (Γ.ρ t)).submoduleOf
        (v142819 M.v760515 Q 1)).mkQ (∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), w225469 j⟩ : v142819 M.v760515 Q 1))) := by
      simp only [map_sum, map_smul, Submodule.mkQ_apply, w128750]
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show ((∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), w225469 j⟩ : v142819 M.v760515 Q 1) : v142819 M.v760515 Q 1) : Γ.L)
      ∈ v142819 M.v760515 Q (Γ.ρ t)
    rw [Submodule.coe_sum]
    exact hmem
  intro j
  exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp w573381 _ w579418 j)

end w884426

theorem w884426 : w351401 := by
  intro w143018 w047115 hPl w319278 _ w638245 M ι _ Γ Q A ψ hA hinj hψ t ht
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have w422071 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
  have w452736 : π ≠ 0 := hπ.ne_zero
  have w485110 : algebraMap M.O M.K π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr w452736)
  have hl := fun i => w884426.v379560 hPl w319278 (hA i) (t i) (ht i) π w422071
  choose α w097204 w743886 using hl
  have happ : ∀ p : (Σ i, Fin (w479348 M.v760515 (Q i) ((Γ i).ρ (t i)))), ∃ b ∈ v911682 M.F ψ⁻¹,
      ∀ k, ∃ a' ∈ A k, w138053 ψ (A k) (b - (if k = p.1 then
        (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - a') := by
    intro p
    refine w638245 M ι Γ Q A ψ hA hinj hψ _ (fun k => ⟨π, w452736, ?_⟩)
    split_ifs with h
    · subst h
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ w485110, one_mul]
      exact w097204 _ _
    · rw [smul_zero]
      exact (A k).zero_mem
  choose b w457901 w w056385 hw using happ
  have w960712 : algebraMap M.O M.K π ∈ v911682 M.F ψ⁻¹ := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (v911682 M.F ψ⁻¹).algebraMap_mem _
  have w142592 : ∀ p, algebraMap M.O M.K π * b p ∈ (v911682 M.F ψ⁻¹).toSubmodule :=
    fun p => (v911682 M.F ψ⁻¹).mul_mem w960712 (w457901 p)
  have w366857 := w884426.w129262 hψ
  have w592180 := w047115 M.F M.K M.function.1 ψ⁻¹ w366857
  have hrank := w592180.2.2.2.2
  rw [w884426.w053564] at hrank
  have hind : LinearIndependent M.F (fun p => (Submodule.Quotient.mk
      (⟨algebraMap M.O M.K π * b p, w142592 p⟩ : (v911682 M.F ψ⁻¹).toSubmodule) :
      Quot (v911682 M.F ψ⁻¹).toSubmodule
        ((v911682 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra w713276
    push Not at w713276
    obtain ⟨c, -, d, hd, ⟨k₀, j₀⟩, hu⟩ := w884426.v563462 (O := M.O) g w713276
    have hg' : ((∑ p, g p • (⟨algebraMap M.O M.K π * b p, w142592 p⟩ :
        (v911682 M.F ψ⁻¹).toSubmodule) : (v911682 M.F ψ⁻¹).toSubmodule) : M.K) ∈
        (v911682 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹) := by
      have h1 : Submodule.mkQ (((v911682 M.F ψ⁻¹).toSubmodule.map
          (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
          (v911682 M.F ψ⁻¹).toSubmodule) (∑ p, g p • (⟨algebraMap M.O M.K π * b p, w142592 p⟩ :
          (v911682 M.F ψ⁻¹).toSubmodule)) = 0 := by
        rw [map_sum]
        simpa only [map_smul, Submodule.mkQ_apply] using hg
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    rw [Submodule.coe_sum] at hg'
    obtain ⟨r, hr, hr'⟩ := Submodule.mem_map.mp hg'
    rw [LinearMap.mulLeft_apply] at hr'
    have hy : ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) =
        ψ⁻¹ * (algebraMap M.F M.K c * r) := by
      rw [mul_left_comm, hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K, hd p, Submodule.coe_smul, Algebra.smul_def,
        map_mul, mul_assoc]
    have w652731 : algebraMap M.F M.K c * r ∈ v911682 M.F ψ⁻¹ :=
      (v911682 M.F ψ⁻¹).mul_mem ((v911682 M.F ψ⁻¹).algebraMap_mem c) hr
    have hvy := w884426.w211602 w047115 hψ (A k₀) w652731
    rw [← hy] at hvy
    have w032394 : w138053 ψ (A k₀) (∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
        - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀)) := by
      refine (w884426.v692533 ψ (A k₀)).sum_mem fun p _ => ?_
      refine w884426.w675792 ((A k₀).algebraMap_mem _) ?_
      have h1 := w884426.w675792 ((A k₀).algebraMap_mem π) (hw p k₀)
      have he : algebraMap M.O M.K π * b p - (if k₀ = p.1 then (α p.1 p.2).1 else 0) -
          algebraMap M.O M.K π * w p k₀ = algebraMap M.O M.K π * (b p - (if k₀ = p.1 then
          (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - w p k₀) := by
        split_ifs
        · rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ w485110, one_mul]
        · ring
      rw [he]
      exact h1
    have hsplit : ∑ p : (Σ i, Fin (w479348 M.v760515 (Q i) ((Γ i).ρ (t i)))),
        algebraMap M.O M.K (d p) * (if k₀ = p.1 then (α p.1 p.2).1 else 0) =
        ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single k₀]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hx : w138053 ψ (A k₀) (∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
        algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀) := by
      have h1 : w138053 ψ (A k₀) (_ - _) := (w884426.v692533 ψ (A k₀)).sub_mem hvy w032394
      have he : ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
          algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀ =
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) -
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
            - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀) := by
        rw [← hsplit, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [he]
      exact h1
    have hyA : ∑ p, algebraMap M.O M.K (d p) * w p k₀ ∈ A k₀ :=
      (A k₀).sum_mem fun p _ => (A k₀).mul_mem ((A k₀).algebraMap_mem _) (w056385 p k₀)
    have hmax := w743886 k₀ (fun j => d ⟨k₀, j⟩) _ hyA hx j₀
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmax) hu
  have hfd : FiniteDimensional (IntermediateField.adjoin M.F {ψ}) M.K :=
    (w143018 M.F M.K M.function.1).1 ψ hψ
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  have : Module.Finite M.F (Quot (v911682 M.F ψ⁻¹).toSubmodule
      ((v911682 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) :=
    Module.finite_of_finrank_pos (hrank ▸ hpos)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sigma, hrank] at hcard
  simpa only [Fintype.card_fin] using hcard

end w439130.w285463
