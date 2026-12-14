import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w578068

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w611444 {N M P : Submodule k K} (hNM : N ≤ M) (w432594 : M ≤ P) :
    Module.rank k (Quot P N) = Module.rank k (Quot P M) + Module.rank k (Quot M N) := by
  have hS : N.submoduleOf P ≤ M.submoduleOf P := fun x hx => hNM hx
  let g : Quot P N →ₗ[k] Quot P M := Submodule.factor hS
  let f : M →ₗ[k] Quot P N := (N.submoduleOf P).mkQ ∘ₗ Submodule.inclusion w432594
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  have w441061 : LinearMap.ker f = N.submoduleOf M := by
    ext x
    show (N.submoduleOf P).mkQ (Submodule.inclusion w432594 x) = 0 ↔ x ∈ N.submoduleOf M
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have hrange : LinearMap.range f = LinearMap.ker g := by
    ext q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨x, hx⟩
      have h1 := (Submodule.Quotient.eq _).mp hx
      simp only [LinearMap.mem_ker, g]
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have h2 : ((p : K)) = (x : K) - ((Submodule.inclusion w432594 x - p : P) : K) := by
        simp
      show (p : K) ∈ M
      rw [h2]
      exact M.sub_mem x.2 (hNM h1)
    · intro hp
      simp only [LinearMap.mem_ker, g] at hp
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hp
      exact ⟨⟨p, hp⟩, rfl⟩
  have e1 : Quot M N ≃ₗ[k] LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ w441061.symm).trans f.quotKerEquivRange
  have h3 := LinearMap.rank_range_add_rank_ker g
  rw [LinearMap.range_eq_top.mpr hg, rank_top, ← hrange, ← e1.rank_eq] at h3
  exact h3.symm

theorem v894845 {M N : Submodule k K} (h : M ≤ N) : Module.rank k (Quot M N) = 0 := by
  have : Subsingleton (Quot M N) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact h (M.sub_mem a.2 b.2)
  exact rank_subsingleton' k _

theorem w112382 (f : K →ₗ[k] K) (hf : Function.Injective f) {M N M' N' : Submodule k K}
    (hM : M.map f = M') (hN : N.map f = N') :
    Module.rank k (Quot M N) = Module.rank k (Quot M' N') := by
  subst hM hN
  let e := M.equivMapOfInjective f hf
  refine (Submodule.Quotient.equiv (N.submoduleOf M) ((N.map f).submoduleOf (M.map f)) e ?_).rank_eq
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨w, hw, hwy⟩ := y.2
    have hzw : z = w := hf (hzy.trans hwy.symm)
    subst hzw
    refine ⟨⟨z, hw⟩, hz, ?_⟩
    ext
    simp [e, hwy]

theorem w649255 (p p' : Submodule k K) :
    Module.rank k (Quot p (p ⊓ p')) = Module.rank k (Quot (p ⊔ p') p') := by
  refine ((Submodule.quotEquivOfEq _ _ ?_).trans
    (LinearMap.quotientInfEquivSupQuotient p p')).rank_eq
  ext x
  simp [Submodule.submoduleOf]

theorem w171159 {w763331 L : Submodule k K} (h : w763331 ≤ L) :
    Module.rank k L = Module.rank k (Quot L w763331) + Module.rank k w763331 := by
  rw [← (Submodule.submoduleOfEquivOfLe h).rank_eq]
  exact (Submodule.rank_quotient_add_rank _).symm

end w578068

namespace w578068

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w411862 {B : Submodule k K} {u x : K} (hu : u ≠ 0) :
    x ∈ B.map (LinearMap.mulLeft k u) ↔ u⁻¹ * x ∈ B := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [← mul_assoc, inv_mul_cancel₀ hu] using hb
  · intro h
    exact ⟨u⁻¹ * x, h, by simp [← mul_assoc, mul_inv_cancel₀ hu]⟩

theorem v144617 {t x : K} : x ∈ v911682 k t ↔ IsIntegral (Algebra.adjoin k {t}) x := by
  unfold v911682
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem w772659 (t : K) : t ∈ v911682 k t :=
  v144617.mpr (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
    (x := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩))

theorem w524586 {t : K} (w846707 : t ≠ 0) (m : ℕ) : w146028 k t m =
    (v911682 k t).toSubmodule ⊓ (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  apply le_antisymm
  · rw [w146028, Submodule.span_le]
    rintro f ⟨h1, h2⟩
    refine ⟨v144617.mpr h1, (w411862 (pow_ne_zero _ w846707)).mpr ?_⟩
    rw [← div_eq_inv_mul]
    exact v144617.mpr h2
  · rintro f ⟨h1, h2⟩
    apply Submodule.subset_span
    refine ⟨v144617.mp h1, ?_⟩
    rw [div_eq_inv_mul]
    exact v144617.mp ((w411862 (pow_ne_zero _ w846707)).mp h2)

section
variable {t : K} (w846707 : t ≠ 0)
include w846707

theorem w149296 {m : ℕ} {b x : K} (hb : b ∈ v911682 k t⁻¹)
    (hx : x ∈ (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    b * x ∈ (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  rw [w411862 (pow_ne_zero _ w846707)] at hx ⊢
  rw [mul_left_comm]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem hb hx)

theorem w287314 {m m' : ℕ} (h : m ≤ m') :
    (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
      (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m')) := by
  have hs : ∀ j : ℕ, (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ j)) ≤
      (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ (j + 1))) := by
    intro j x hx
    rw [w411862 (pow_ne_zero _ w846707)] at hx ⊢
    have : (t ^ (j + 1))⁻¹ * x = t⁻¹ * ((t ^ j)⁻¹ * x) := by
      rw [pow_succ, mul_inv, mul_comm (t ^ j)⁻¹, mul_assoc]
    rw [this]
    exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (w772659 _) hx)
  exact monotone_nat_of_le_succ hs h

theorem w236160 (m : ℕ) : (v911682 k t⁻¹).toSubmodule ≤
    (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  intro x hx
  rw [w411862 (pow_ne_zero _ w846707), ← inv_pow]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (pow_mem (w772659 _) _) hx)

omit w846707 in
theorem w299219 (m : ℕ) : (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
    (v911682 k t ⊔ v911682 k t⁻¹).toSubmodule := by
  rintro x ⟨b, hb, rfl⟩
  exact (Subalgebra.mem_toSubmodule _).mpr
    (mul_mem (pow_mem (Algebra.mem_sup_left (w772659 t)) _) (Algebra.mem_sup_right hb))

theorem w530832 (n : ℕ) (hn : Module.rank k (Quot (v911682 k t⁻¹).toSubmodule
      ((v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n) (m : ℕ) :
    Module.rank k (Quot ((v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)))
      (v911682 k t⁻¹).toSubmodule) = ((m * n : ℕ) : Cardinal) := by
  induction m with
  | zero =>
    rw [v894845]
    · simp
    · intro x hx
      rw [w411862 (pow_ne_zero _ w846707)] at hx
      simpa using hx
  | succ m ih =>
    rw [w611444 (w236160 w846707 m) (w287314 w846707 (Nat.le_succ m)), ih]
    have w428092 : Module.rank k (Quot ((v911682 k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ (m + 1)))) ((v911682 k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ m)))) = n := by
      rw [← hn]
      symm
      refine w112382 (LinearMap.mulLeft k (t ^ (m + 1))) ?_ rfl ?_
      · intro a b hab
        exact mul_left_cancel₀ (pow_ne_zero _ w846707) hab
      · ext x
        rw [w411862 (pow_ne_zero _ w846707), w411862 (inv_ne_zero w846707),
          w411862 (pow_ne_zero _ w846707)]
        have : t⁻¹⁻¹ * ((t ^ (m + 1))⁻¹ * x) = (t ^ m)⁻¹ * x := by
          rw [inv_inv, ← mul_assoc, pow_succ, mul_inv, mul_comm (t ^ m)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ w846707, one_mul]
        rw [this]
    rw [w428092]
    push_cast
    ring

end

end w578068

namespace w578068

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w703344 {t : K}
    (h2 : ∀ W : ValuationSubring K, Over k W → ((v911682 k t : Set K) ⊆ W ↔ t ∈ W))
    (h2' : ∀ W : ValuationSubring K, Over k W → ((v911682 k t⁻¹ : Set K) ⊆ W ↔ t⁻¹ ∈ W))
    (hPl : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f)
    (hc : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    (v911682 k t).toSubmodule ⊓ (v911682 k t⁻¹).toSubmodule = k ∙ (1 : K) := by
  apply le_antisymm
  · rintro f ⟨h0, h1⟩
    have w264725 : ∀ W : ValuationSubring K, Over k W → f ∈ W := by
      intro W hW
      rcases W.mem_or_inv_mem t with h | h
      · exact (h2 W hW).mpr h h0
      · exact (h2' W hW).mpr h h1
    obtain ⟨c, hc'⟩ := hc f ((hPl f).mp w264725)
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, mul_one, hc']⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨one_mem (v911682 k t), one_mem (v911682 k t⁻¹)⟩

theorem w390638 {t : K} (w846707 : t ≠ 0)
    [Module.Finite k (Quot (v911682 k t).toSubmodule
      ((v911682 k t).toSubmodule.map (LinearMap.mulLeft k t)))]
    (h3 : ∀ f, f ∈ v911682 k t ⊔ v911682 k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ v911682 k t)
    (w977972 : ∀ f, f ∈ v911682 k t⁻¹ ⊔ v911682 k t⁻¹⁻¹ ↔ ∃ n : ℕ, t⁻¹ ^ n * f ∈ v911682 k t⁻¹) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → (v911682 k t ⊔ v911682 k t⁻¹).toSubmodule ≤
      (v911682 k t).toSubmodule ⊔
        (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := k) (M := Quot (v911682 k t).toSubmodule
      ((v911682 k t).toSubmodule.map (LinearMap.mulLeft k t)))
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (s i)
  have hM : ∀ i, ∃ n : ℕ,
      (y i : K) ∈ (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ n)) := by
    intro i
    obtain ⟨n, hn⟩ := (w977972 (y i)).mp (by rw [inv_inv]; exact Algebra.mem_sup_right (y i).2)
    refine ⟨n, (w411862 (pow_ne_zero _ w846707)).mpr ?_⟩
    rw [← inv_pow]
    exact hn
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm => ?_⟩
  have hy' : ∀ i, (y i : K) ∈ (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) :=
    fun i => w287314 w846707 ((Finset.le_sup (Finset.mem_univ i)).trans hm) (hM i)
  have key : ∀ j : ℕ, ∀ x ∈ v911682 k t, t⁻¹ ^ j * x ∈ (v911682 k t).toSubmodule ⊔
      (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      rw [pow_zero, one_mul]
      exact Submodule.mem_sup_left hx
    | succ j ih =>
      intro x hx
      have hx' : Submodule.Quotient.mk (p := ((v911682 k t).toSubmodule.map
          (LinearMap.mulLeft k t)).submoduleOf (v911682 k t).toSubmodule)
          (⟨x, hx⟩ : (v911682 k t).toSubmodule) ∈ span k (Set.range s) := by
        rw [hs]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx'
      have hdiff : (⟨x, hx⟩ : (v911682 k t).toSubmodule) - ∑ i, c i • y i ∈
          ((v911682 k t).toSubmodule.map (LinearMap.mulLeft k t)).submoduleOf
            (v911682 k t).toSubmodule := by
        rw [← Submodule.Quotient.eq, ← hc, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hy]
      obtain ⟨x1, hx1, w539525⟩ := hdiff
      have hxe : x = ∑ i, c i • (y i : K) + t * x1 := by
        have h := w539525
        simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
          Submodule.coe_sum, Submodule.coe_smul] at h
        linear_combination -h
      rw [hxe, mul_add, Finset.mul_sum]
      refine add_mem (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_)) ?_
      · rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ (w149296 w846707 (pow_mem (w772659 _) _) (hy' i))
      · have : t⁻¹ ^ (j + 1) * (t * x1) = t⁻¹ ^ j * x1 := by
          rw [pow_succ, mul_assoc, ← mul_assoc t⁻¹ t x1, inv_mul_cancel₀ w846707, one_mul]
        rw [this]
        exact ih x1 hx1
  intro f hf
  obtain ⟨n, hn⟩ := (h3 f).mp hf
  have : f = t⁻¹ ^ n * (t ^ n * f) := by
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ w846707), one_mul]
  rw [this]
  exact key n _ hn

end w578068

namespace w578068

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem v655071 {t : K} (w846707 : t ≠ 0) (n : ℕ)
    (hn : Module.rank k (Quot (v911682 k t⁻¹).toSubmodule
      ((v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n)
    (w262360 : Module.rank k ↥((v911682 k t).toSubmodule ⊓ (v911682 k t⁻¹).toSubmodule) = 1)
    (m : ℕ) (hm : (v911682 k t ⊔ v911682 k t⁻¹).toSubmodule ≤
      (v911682 k t).toSubmodule ⊔ (v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    FiniteDimensional k (H (v911682 k t) (v911682 k t⁻¹)) ∧
      finrank k (w146028 k t m) + finrank k (H (v911682 k t) (v911682 k t⁻¹)) = m * n + 1 := by
  have h5 := w530832 w846707 n hn m
  have w988709 := w236160 w846707 (k := k) m
  have w704251 := w299219 (k := k) (t := t) m
  rw [w524586 w846707 m]
  unfold H
  set w858269 := (v911682 k t).toSubmodule with hB0
  set w971503 := (v911682 k t⁻¹).toSubmodule with hB1
  set P := w971503.map (LinearMap.mulLeft k (t ^ m)) with hP
  have w632791 : w858269 ≤ (v911682 k t ⊔ v911682 k t⁻¹).toSubmodule := fun x hx => Algebra.mem_sup_left hx
  have w820070 : w971503 ≤ (v911682 k t ⊔ v911682 k t⁻¹).toSubmodule :=
    fun x hx => Algebra.mem_sup_right hx
  have hsup : P ⊔ (w858269 ⊔ w971503) = (v911682 k t ⊔ v911682 k t⁻¹).toSubmodule :=
    le_antisymm (sup_le w704251 (sup_le w632791 w820070))
      (hm.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))
  have w245098 : P ⊓ w858269 ⊔ w971503 = P ⊓ (w858269 ⊔ w971503) := inf_sup_assoc_of_le w858269 w988709
  have h1 := w611444 (le_sup_right : w971503 ≤ P ⊓ w858269 ⊔ w971503) (sup_le inf_le_left w988709)
  have h2 := w649255 P (w858269 ⊔ w971503)
  rw [hsup] at h2
  have h3 := (w649255 (P ⊓ w858269) w971503).symm
  have hinf : P ⊓ w858269 ⊓ w971503 = w858269 ⊓ w971503 := by
    rw [inf_assoc]
    exact inf_eq_right.mpr (inf_le_right.trans w988709)
  rw [hinf] at h3
  have h4 := w171159 (le_inf (inf_le_right.trans w988709) inf_le_left : w858269 ⊓ w971503 ≤ P ⊓ w858269)
  rw [w245098] at h1
  rw [w245098] at h3
  rw [h5, h2, h3] at h1
  rw [w262360] at h4
  have hlt := Cardinal.add_lt_aleph0_iff.mp (by rw [← h1]; exact Cardinal.natCast_lt_aleph0)
  have w244673 := Module.rank_lt_aleph0_iff.mp hlt.1
  have hQf := Module.rank_lt_aleph0_iff.mp hlt.2
  have w620509 : FiniteDimensional k ↥(P ⊓ w858269) := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [h4]
    exact Cardinal.add_lt_aleph0 hlt.2 Cardinal.one_lt_aleph0
  refine ⟨w244673, ?_⟩
  rw [inf_comm]
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h1
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h4
  norm_cast at h1 h4
  omega

end w578068

theorem w578068 : w302292 := by
  intro _ w143018 w047115 hPl k K _ _ _ _ w498694 w653367 t ht
  have w846707 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hti : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨hfd, -, -⟩ := w143018 k K w498694
  have := hfd t ht
  obtain ⟨-, h2, h3, -, h5⟩ := w047115 k K w498694 t ht
  obtain ⟨-, h2', w977972, -, w095809⟩ := w047115 k K w498694 t⁻¹ hti
  obtain ⟨-, hP2, -, -⟩ := hPl k K w498694
  have hadj : IntermediateField.adjoin k {t⁻¹} = IntermediateField.adjoin k {t} := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
  rw [hadj] at w095809
  have hnpos : 0 < Module.finrank (IntermediateField.adjoin k {t}) K := Module.finrank_pos
  have := Module.finite_of_finrank_pos (h5 ▸ hnpos)
  have := Module.finite_of_finrank_pos (w095809 ▸ hnpos)
  have hn : Module.rank k (Quot (v911682 k t⁻¹).toSubmodule
      ((v911682 k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) =
      Module.finrank (IntermediateField.adjoin k {t}) K := by
    rw [← Module.finrank_eq_rank, w095809]
  have w262360 : Module.rank k ↥((v911682 k t).toSubmodule ⊓ (v911682 k t⁻¹).toSubmodule) = 1 := by
    rw [w578068.w703344 h2 h2' hP2 w653367.2, ← Module.finrank_eq_rank,
      finrank_span_singleton one_ne_zero, Nat.cast_one]
  obtain ⟨m0, hm0⟩ := w578068.w390638 w846707 h3 w977972
  refine ⟨(w578068.v655071 w846707 _ hn w262360 m0 (hm0 m0 le_rfl)).1, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨m0, fun m hm => (w578068.v655071 w846707 _ hn w262360 m (hm0 m hm)).2⟩

end w439130.w285463
