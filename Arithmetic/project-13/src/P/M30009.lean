module
public import P.M19582

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w062986
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def v325187 (I : v174850 dep) : w461399 p dep K N := (lcoeff K I).comp (w722469 p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w431219 (I : v174850 dep) (Q : w722469 p dep K N) : v325187 p K N I Q = (Q : v129527 K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w961224 {M : Submodule K (v129527 K dep)} {φ : w461399 p dep K N} :
    φ ∈ w181772 p dep K N M ↔ ∀ Q : w722469 p dep K N, (Q : v129527 K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w003933 {I : v174850 dep} (hI : v957260 p 1 I < N) : (monomial I 1 : v129527 K dep) ∈ w722469 p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem w669417 (N : ℝ) : {I : v174850 dep | v957260 p 1 I < N}.Finite :=
  (w563870 (p := p) N).subset fun a (h : v957260 p 1 a < N) => (h.le : v957260 p 1 a ≤ N)

omit [DecidableEq ι] in
theorem w157630 (φ : w461399 p dep K N) :
    φ = ∑ I ∈ (w669417 (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, w003933 ((w669417 N).mem_toFinset.1 I.2)⟩ • v325187 p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (w669417 (p := p) (dep := dep) N).toFinset.attach,
      (Q : v129527 K dep).coeff I.1 • (⟨monomial I.1 1, w003933 ((w669417 N).mem_toFinset.1 I.2)⟩ :
        w722469 p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : v129527 K dep).coeff I) : v129527 K dep)]
    conv_lhs => rw [(Q : v129527 K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (w516864.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, w431219, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem w863590 (U : Set (v174850 dep)) :
    w181772 p dep K N (restrictSupport K U) = Submodule.span K (v325187 p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [w157630 φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [w961224.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine w961224.2 fun Q hQ => ?_
    rw [w431219]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w406246 : w181772 p dep K N (w240864 p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => w961224.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem w792715 : w181772 p dep K N (w360719 p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine w961224.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (w516864.1 Q.2 a ha) (not_lt.2 (w910113.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w475245 {u u' : Module.End K (w722469 p dep K N)} {g : v129527 K dep →ₗ[K] v129527 K dep}
    (hu : ∀ Q, (u Q : v129527 K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M : Submodule K (v129527 K dep)) :
    (w181772 p dep K N M).map u.dualMap = w181772 p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine w961224.2 fun Q hQ => w961224.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, w961224.2 fun Q hQ => w961224.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def w775321 (p : ℕ) (a : v174850 dep) : ι → ℕ := w731930 p (a.mapDomain v952861)

variable (p dep) in
def w765952 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem w275957 (ω : ι → ℝ) (a : v174850 dep) : v957260 p ω a = w765952 p dep ω (w731930 p a) := w723958 ω a

omit [Fintype ι] [DecidableEq ι] in
theorem w861401 (a : v174850 dep) : (a.mapDomain (v952861 (dep := dep))).mapDomain v952861 = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (v952861 ∘ v952861 : v973332 dep → v973332 dep) = id := funext v129398
  rw [this, Finsupp.mapDomain_id]

theorem w823769 (ω : ι → ℝ) (a : v174850 dep) : w935783 p ω a = w765952 p dep ω (w775321 p a) := by
  rw [w775321, ← w275957, ← w291352, w861401]

omit [Fact p.Prime] [Fintype ι] in
theorem w466836 (a b : v174850 dep) : w731930 p (a + b) = w731930 p a + w731930 p b := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem w279171 : w731930 p (0 : v174850 dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem w122871 (v : v973332 dep) (s : ℕ) : w731930 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [w731930, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem w873029 (a b : v174850 dep) : w775321 p (a + b) = w775321 p a + w775321 p b := by
  rw [w775321, Finsupp.mapDomain_add, w466836, w775321, w775321]

omit [Fact p.Prime] [Fintype ι] in
theorem w560631 : w775321 p (0 : v174850 dep) = 0 := by
  rw [w775321, Finsupp.mapDomain_zero, w279171]

omit [Fact p.Prime] [Fintype ι] in
theorem w578263 (v : v973332 dep) (s : ℕ) :
    w775321 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (v952861 v).1.2 * s) := by
  rw [w775321, Finsupp.mapDomain_single, w122871]
  rfl

omit [DecidableEq ι] in
theorem w963595 (N : ℝ) : {a : v174850 dep | w935783 p 1 a < N}.Finite := by
  refine ((w669417 (p := p) (dep := dep) N).image (Finsupp.mapDomain v952861)).subset fun a ha => ?_
  refine ⟨a.mapDomain v952861, ?_, w861401 a⟩
  rwa [Set.mem_ofPred_eq, ← w291352, w861401]

omit [DecidableEq ι] in
theorem w633240 (N : ℝ) : Module.Finite K (w679824 p dep K 1 N) :=
  have := (w963595 (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem w146108 (N : ℝ) : Module.finrank K (w679824 p dep K 1 N) = Module.finrank K (w461399 p dep K N) := by
  rw [w155689]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem w025986 (π : v129527 K dep →ₗ[K] w461399 p dep K N) (hlt : (w679824 p dep K 1 N).map π = ⊤)
    (w112245 : (w807993 p dep K 1 N).map π = ⊥) : LinearMap.ker π = w807993 p dep K 1 N := by
  classical
  have hle : w807993 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 w112245
  refine le_antisymm (fun φ hφ => ?_) hle
  have := w633240 (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (w679824 p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (w146108 N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : w679824 p dep K 1 N ⊔ w807993 p dep K 1 N = ⊤ := by
    rw [w679824, w807993, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : w679824 p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end w357961.w560388.w846893.w062986
