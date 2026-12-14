module

public import P.M11438

@[expose] public section

noncomputable section
namespace w439130.V.v878938
open w313156 w351061 MvPolynomial

namespace w069332

variable {S : System} {lead : S.B → S.σ}

theorem w104209 {A B ι : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

abbrev w768528 (M : S.v827334 lead) : IntermediateField ℚ M.P.K :=
  IntermediateField.adjoin ℚ (Set.range fun s => M.X (.inl s))

theorem w181630 (M : S.v827334 lead) (D : Derivation (w768528 M) M.P.K M.P.K) : D = 0 := by
  set D' : Derivation ℚ M.P.K M.P.K := D.restrictScalars ℚ with hD'
  have hX : ∀ s, D' (M.X (.inl s)) = 0 := fun s => by
    have h : M.X (.inl s) = algebraMap (w768528 M) M.P.K
        ⟨_, IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩⟩ := rfl
    rw [hD', Derivation.restrictScalars_apply, h, Derivation.map_algebraMap]
  have hc : ∀ k, M.P.w107538.repr D' k = 0 := fun k => by
    have h := congrArg (fun E : Derivation ℚ M.P.K M.P.K => E (M.X (.inl (M.free k).1)))
      (M.P.w107538.sum_repr D')
    simp only [hX] at h
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum] at h
    simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, M.dual,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun e => hj (M.free.injective (Subtype.ext e)))
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl] at h
    exact h
  have h0 : D' = 0 := M.P.w107538.ext_elem fun k => by simp [hc k]
  ext y
  have := congrArg (fun E : Derivation ℚ M.P.K M.P.K => E y) h0
  simpa [hD'] using this

theorem w225656 (M : S.v827334 lead) : Subsingleton Ω[M.P.K⁄w768528 M] := by
  have key : ∀ ω : Ω[M.P.K⁄w768528 M], ω = 0 := fun ω => by
    refine (Module.forall_dual_apply_eq_zero_iff M.P.K ω).mp fun f => ?_
    have hf : f = 0 := (KaehlerDifferential.linearMapEquivDerivation (w768528 M) M.P.K).map_eq_zero_iff.mp
      (w181630 M _)
    simp [hf]
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem v021012 (M : S.v827334 lead) : Algebra.IsAlgebraic (w768528 M) M.P.K := by
  classical
  have : Algebra.FormallyUnramified (w768528 M) M.P.K := ⟨w225656 M⟩
  have : Algebra.EssFiniteType (w768528 M) M.P.K := by
    rw [← IntermediateField.fg_top_iff]
    refine ⟨Finset.univ.image M.P.x, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    intro y _
    have hle : IntermediateField.adjoin ℚ (Set.range M.P.x) ≤
        (IntermediateField.adjoin (w768528 M) (Set.range M.P.x)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz =>
        (IntermediateField.mem_restrictScalars _).mpr (IntermediateField.subset_adjoin _ _ hz)
    rw [M.P.w501751] at hle
    exact hle trivial
  have := Algebra.FormallyUnramified.isSeparable (w768528 M) M.P.K
  exact Algebra.IsSeparable.isAlgebraic _ _

theorem w713358 (M : S.v827334 lead) (p : MvPolynomial S.σ ℤ) :
    aeval (fun s => M.X (.inl s)) p ∈ Algebra.adjoin ℚ (Set.range M.X) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem (Algebra.adjoin ℚ (Set.range M.X)) a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p s hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (Sum.inl s)))

def w243988 (M : S.v827334 lead) : IntermediateField ℚ M.P.K :=
  Subalgebra.toIntermediateField
    { carrier := {y | ∃ p q : MvPolynomial S.σ ℤ, aeval (fun s => M.X (.inl s)) p ≠ 0 ∧
        aeval (fun s => M.X (.inl s)) p * y = aeval (fun s => M.X (.inl s)) q}
      mul_mem' := by
        rintro a b ⟨p, q, hp, h⟩ ⟨p', q', hp', h'⟩
        refine ⟨p * p', q * q', by simpa using mul_ne_zero hp hp', ?_⟩
        simp only [map_mul, ← h, ← h']
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨p, q, hp, h⟩ ⟨p', q', hp', h'⟩
        refine ⟨p * p', q * p' + p * q', by simpa using mul_ne_zero hp hp', ?_⟩
        simp only [map_mul, map_add, ← h, ← h']
        ring
      zero_mem' := ⟨1, 0, by simp, by simp⟩
      algebraMap_mem' := fun r => by
        have hd : (r.den : M.P.K) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        have hr : algebraMap ℚ M.P.K r = (r.num : M.P.K) / (r.den : M.P.K) := by
          rw [eq_ratCast, Rat.cast_def]
        refine ⟨(r.den : MvPolynomial S.σ ℤ), (r.num : MvPolynomial S.σ ℤ), by rw [map_natCast]; exact hd, ?_⟩
        rw [map_natCast, map_intCast, hr]
        field_simp }
    (by
      rintro y ⟨p, q, hp, h⟩
      by_cases hy : y = 0
      · exact ⟨1, 0, by simp, by simp [hy]⟩
      · refine ⟨q, p, ?_, ?_⟩
        · rw [← h]
          exact mul_ne_zero hp hy
        · rw [← h]
          field_simp)

theorem w172863 (M : S.v827334 lead) : w768528 M ≤ w243988 M :=
  IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨s, rfl⟩
    exact ⟨1, X s, by simp, by simp⟩)

def v392561 (M : S.v827334 lead) : Subalgebra (w768528 M) M.P.K where
  carrier := {y | ∃ p : MvPolynomial S.σ ℤ, aeval (fun s => M.X (.inl s)) p ≠ 0 ∧
    aeval (fun s => M.X (.inl s)) p * y ∈ Algebra.adjoin ℚ (Set.range M.X)}
  mul_mem' := by
    rintro a b ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p * p', by simpa using mul_ne_zero hp hp', ?_⟩
    rw [map_mul, show aeval (fun s => M.X (.inl s)) p * aeval (fun s => M.X (.inl s)) p' * (a * b) =
      (aeval (fun s => M.X (.inl s)) p * a) * (aeval (fun s => M.X (.inl s)) p' * b) by ring]
    exact mul_mem h h'
  one_mem' := ⟨1, by simp, by simpa using one_mem _⟩
  add_mem' := by
    rintro a b ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p * p', by simpa using mul_ne_zero hp hp', ?_⟩
    rw [map_mul, show aeval (fun s => M.X (.inl s)) p * aeval (fun s => M.X (.inl s)) p' * (a + b) =
      aeval (fun s => M.X (.inl s)) p' * (aeval (fun s => M.X (.inl s)) p * a) +
        aeval (fun s => M.X (.inl s)) p * (aeval (fun s => M.X (.inl s)) p' * b) by ring]
    exact add_mem (mul_mem (w713358 M p') h) (mul_mem (w713358 M p) h')
  zero_mem' := ⟨1, by simp, by simpa using zero_mem _⟩
  algebraMap_mem' := fun l => by
    obtain ⟨p, q, hp, h⟩ := w172863 M l.2
    exact ⟨p, hp, by rw [IntermediateField.algebraMap_apply, h]; exact w713358 M q⟩

theorem w184438 (M : S.v827334 lead) (y : M.P.K) : ∃ p : MvPolynomial S.σ ℤ,
    aeval (fun s => M.X (.inl s)) p ≠ 0 ∧
      aeval (fun s => M.X (.inl s)) p * y ∈ Algebra.adjoin ℚ (Set.range M.X) := by
  have := v021012 M
  let F' : IntermediateField (w768528 M) M.P.K := (v392561 M).toIntermediateField fun z hz =>
    Subalgebra.inv_mem_of_algebraic (v392561 M) (x := ⟨z, hz⟩) (Algebra.IsAlgebraic.isAlgebraic z)
  have hle : IntermediateField.adjoin ℚ (Set.range M.P.x) ≤ F'.restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨b, rfl⟩
    rcases M.w734224 b with h | ⟨l, h⟩
    · rw [h]
      exact one_mem _
    · rw [h]
      refine (IntermediateField.mem_restrictScalars _).mpr ?_
      change M.X l ∈ v392561 M
      exact ⟨1, by simp, by simpa using Algebra.subset_adjoin (Set.mem_range_self l)⟩
  rw [M.P.w501751] at hle
  exact hle (IntermediateField.mem_top (x := y))

theorem w625975 (M : S.v827334 lead) (G : Finset M.P.K) : ∃ P : MvPolynomial S.σ ℤ,
    aeval (fun s => M.X (.inl s)) P ≠ 0 ∧
      ∀ g ∈ G, aeval (fun s => M.X (.inl s)) P * g ∈ Algebra.adjoin ℚ (Set.range M.X) := by
  classical
  choose q hq w377427 using w184438 M
  refine ⟨∏ g ∈ G, q g, ?_, fun g hg => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => hq g
  · rw [map_prod, ← Finset.mul_prod_erase G _ hg,
      show aeval (fun s => M.X (.inl s)) (q g) *
          (∏ g' ∈ G.erase g, aeval (fun s => M.X (.inl s)) (q g')) * g =
        (∏ g' ∈ G.erase g, aeval (fun s => M.X (.inl s)) (q g')) *
          (aeval (fun s => M.X (.inl s)) (q g) * g) by ring]
    exact mul_mem (prod_mem fun g' _ => w713358 M (q g')) (w377427 g)

abbrev w008706 (S : System) (s : S.σ) : S.B → ℕ := Pi.single (S.β (.inl s)) 1

def w040571 (S : System) : Finset S.B := Finset.univ.image fun s => S.β (.inl s)

def w800140 (S : System) (lead : S.B → S.σ) (D : ℕ) (α : S.σ →₀ ℕ) : S.σ →₀ ℕ :=
  ∑ b ∈ w040571 S, Finsupp.single (lead b) (D - Finsupp.weight (w008706 S) α b)

def v089293 (S : System) (lead : S.B → S.σ) (p : MvPolynomial S.σ ℤ) : MvPolynomial S.σ ℤ :=
  ∑ α ∈ p.support, monomial (α + w800140 S lead p.totalDegree α) (p.coeff α)

theorem w505942 (α : S.σ →₀ ℕ) (b : S.B) :
    Finsupp.weight (w008706 S) α b ≤ α.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w008706, Pi.single_apply]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs <;> simp

theorem w839898 (α : S.σ →₀ ℕ) {b : S.B} (hb : b ∉ w040571 S) :
    Finsupp.weight (w008706 S) α b = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w008706, Pi.single_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [if_neg, mul_zero]
  rintro rfl
  exact hb (Finset.mem_image_of_mem _ (Finset.mem_univ s))

theorem w402209 (hl : S.w892719 lead) (D : ℕ) (α : S.σ →₀ ℕ) (b : S.B) :
    Finsupp.weight (w008706 S) (w800140 S lead D α) b =
      if b ∈ w040571 S then D - Finsupp.weight (w008706 S) α b else 0 := by
  rw [w800140, map_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl (g := fun b' => if b = b' then D - Finsupp.weight (w008706 S) α b' else 0)]
  · exact Finset.sum_ite_eq _ _ _
  intro b' hb'
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb'
  rw [Finsupp.weight_single, Pi.smul_apply, w008706, hl s, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w022206 (hl : S.w892719 lead) (p : MvPolynomial S.σ ℤ) :
    (v089293 S lead p).IsWeightedHomogeneous (w008706 S)
      (fun b => if b ∈ w040571 S then p.totalDegree else 0) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun α hα => isWeightedHomogeneous_monomial _ _ _ ?_
  funext b
  rw [map_add, Pi.add_apply, w402209 hl]
  split_ifs with hb
  · exact Nat.add_sub_cancel' ((w505942 α b).trans (le_totalDegree hα))
  · rw [w839898 α hb]

theorem w631035 {A : Type*} [CommRing A] (y : S.σ → A) (hy : ∀ s, y (lead (S.β (.inl s))) = 1)
    (p : MvPolynomial S.σ ℤ) : aeval y (v089293 S lead p) = aeval y p := by
  conv_rhs => rw [p.as_sum]
  rw [v089293, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  suffices h : (w800140 S lead p.totalDegree α).prod (fun i k => y i ^ k) = 1 by rw [h, mul_one]
  refine Finset.prod_eq_one fun i hi => ?_
  dsimp only
  obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hi)
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hib), hy s, one_pow]

theorem v950857 (M : S.v827334 lead) {G : Finset M.P.K} (P : MvPolynomial S.σ ℤ)
    (hP : aeval (fun s => M.X (.inl s)) P ≠ 0)
    (hG : ∀ g ∈ G, aeval (fun s => M.X (.inl s)) P * g ∈ Algebra.adjoin ℚ (Set.range M.X))
    {F : Type} [Field F] [CharZero F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F)
    (hφ : aeval (fun s => φ (M.gen (.inl s))) P ≠ 0) :
    ∃ z : v294081 M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧ (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧
      ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l) := by
  set h : (Algebra.adjoin ℚ (Set.range M.X)) := aeval (fun s => M.gen (.inl s)) P with hh
  have hcoe : (h : M.P.K) = aeval (fun s => M.X (.inl s)) P := by
    rw [hh]
    exact w104209 (Algebra.adjoin ℚ (Set.range M.X)).val.toRingHom _ P
  have w362033 : φ h = aeval (fun s => φ (M.gen (.inl s))) P := w104209 φ.toRingHom _ P
  have h0 : h ≠ 0 := fun e => hP (by rw [← hcoe, e]; rfl)
  have hK : ∀ y : Submonoid.powers h, IsUnit ((Algebra.adjoin ℚ (Set.range M.X)).val.toRingHom y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine (IsUnit.mk0 _ ?_).pow n
    change (h : M.P.K) ≠ 0
    rw [hcoe]
    exact hP
  have hF : ∀ y : Submonoid.powers h, IsUnit (φ.toRingHom y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine (IsUnit.mk0 _ ?_).pow n
    change φ h ≠ 0
    rw [w362033]
    exact hφ
  set ι : Localization.Away h →+* M.P.K := IsLocalization.lift hK
  set ψ : Localization.Away h →+* F := IsLocalization.lift hF
  have hι : ∀ r : (Algebra.adjoin ℚ (Set.range M.X)), ι (algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ r) = (r : M.P.K) :=
    fun r => IsLocalization.lift_eq hK r
  have hψ : ∀ r : (Algebra.adjoin ℚ (Set.range M.X)), ψ (algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ r) = φ r :=
    fun r => IsLocalization.lift_eq hF r
  have hM : Submonoid.powers h ≤ nonZeroDivisors (Algebra.adjoin ℚ (Set.range M.X)) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have hinj : Function.Injective ι := by
    rw [IsLocalization.lift_injective_iff]
    intro a b
    rw [(IsLocalization.injective (Localization.Away h) hM).eq_iff]
    exact ⟨fun e => by rw [e], fun e => Subtype.ext e⟩
  let e : Localization.Away h ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b hab => hinj (by simpa using congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  refine ⟨⟨ι.range, ψ.comp e.symm.toRingHom⟩, fun g hg => ?_, fun q => ?_, fun l => ?_⟩
  · refine RingHom.mem_range.mpr ⟨IsLocalization.mk' (Localization.Away h)
      (⟨_, hG g hg⟩ : (Algebra.adjoin ℚ (Set.range M.X)))
      (⟨h, Submonoid.mem_powers h⟩ : Submonoid.powers h), ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    change aeval (fun s => M.X (.inl s)) P * g = (h : M.P.K) * g
    rw [hcoe]
  · refine RingHom.mem_range.mpr
      ⟨algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (algebraMap ℚ (Algebra.adjoin ℚ (Set.range M.X)) q), ?_⟩
    rw [hι, Subalgebra.coe_algebraMap, eq_ratCast]
  · have hmem : M.X l ∈ ι.range :=
      RingHom.mem_range.mpr ⟨algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (M.gen l), hι _⟩
    refine ⟨hmem, ?_⟩
    have hs : e.symm ⟨M.X l, hmem⟩ = algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (M.gen l) := by
      rw [RingEquiv.symm_apply_eq]
      apply Subtype.ext
      change M.X l = ι (algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (M.gen l))
      rw [hι]
      rfl
    change ψ (e.symm ⟨M.X l, hmem⟩) = φ (M.gen l)
    rw [hs, hψ]

end w069332

open w069332 in
theorem exit : w069332 := by
  intro S lead hl M G
  obtain ⟨P, hP, hG⟩ := w625975 M G
  have hX : aeval (fun s => M.X (.inl s)) (v089293 S lead P) = aeval (fun s => M.X (.inl s)) P :=
    w631035 _ (fun s => M.w867146 s) P
  refine ⟨(v089293 S lead P).totalDegree +
      ∑ α ∈ (v089293 S lead P).support, ((v089293 S lead P).coeff α).natAbs,
    v089293 S lead P, fun h0 => hP ?_,
    ⟨⟨_, w022206 hl P⟩, Nat.le_add_right _ _, fun α => ?_⟩, ?_⟩
  · rw [← hX, h0, map_zero]
  · by_cases hα : α ∈ (v089293 S lead P).support
    · exact (Finset.single_le_sum (f := fun α => ((v089293 S lead P).coeff α).natAbs)
        (fun _ _ => Nat.zero_le _) hα).trans (Nat.le_add_left _ _)
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp
  · intro F _ _ φ hφ
    have hy : ∀ s, φ (M.gen (.inl (lead (S.β (.inl s))))) = 1 := fun s => by
      rw [show M.gen (.inl (lead (S.β (.inl s)))) = 1 from Subtype.ext (M.w867146 s), map_one]
    rw [w631035 _ hy] at hφ
    exact v950857 M P hP hG φ hφ

end w439130.V.v878938
