module
public import P.M19582

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w062986
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def v325187 (I : v174850 dep) : w461399 p dep K N := (lcoeff K I).comp (w722469 p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w431219 (I : v174850 dep) (Q : w722469 p dep K N) : v325187 p K N I Q = (Q : v129527 K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w961224 {M : Submodule K (v129527 K dep)} {φ : w461399 p dep K N} :
    φ ∈ w181772 p dep K N M ↔ ∀ Q : w722469 p dep K N, (Q : v129527 K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w003933 {I : v174850 dep} (hI : v957260 p 1 I < N) :
    (monomial I 1 : v129527 K dep) ∈ w722469 p dep K N := by
  simp [w240864, hI]

omit [DecidableEq ι] in
theorem w669417 (N : ℝ) : {I : v174850 dep | v957260 p 1 I < N}.Finite :=
  (w563870 (p := p) N).subset (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem w752052 (s : Set (v174850 dep)) (J : s) :
    ((basisRestrictSupport K s J : restrictSupport K s) : v129527 K dep) = monomial J.1 1 := by
  classical
  rw [← Module.Basis.repr_symm_single_one, basisRestrictSupport]
  ext m
  change (AddMonoidAlgebra.ofCoeff ((Finsupp.supportedEquivFinsupp (M := K) (R := K) s).symm
    (Finsupp.single J 1) : v174850 dep →₀ K)).coeff m = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rw [coeff_monomial, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem w157630 (φ : w461399 p dep K N) :
    φ = ∑ I ∈ (w669417 (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, w003933 ((w669417 N).mem_toFinset.1 I.2)⟩ •
        v325187 p K N I.1 := by
  classical
  let b : Module.Basis {a : v174850 dep | v957260 p 1 a < N} K (w722469 p dep K N) :=
    basisRestrictSupport K _
  refine b.ext fun J => ?_
  have w513829 : b J = ⟨monomial J.1 1, w003933 J.2⟩ :=
    Subtype.ext (w752052 _ J)
  rw [w513829]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⟨J.1, (w669417 N).mem_toFinset.2 J.2⟩
    (Finset.mem_attach _ _)]
  · simp [w431219]
  · intro I _ hI
    simp [w431219, coeff_monomial, show ¬(J : v174850 dep) = I.1 from fun h => hI (Subtype.ext h.symm)]

omit [DecidableEq ι] in
theorem w863590 (U : Set (v174850 dep)) :
    w181772 p dep K N (restrictSupport K U) = Submodule.span K (v325187 p K N '' Uᶜ) := by
  refine le_antisymm (fun φ hφ => ?_) (Submodule.span_le.2 ?_)
  · rw [w157630 φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · simp [w961224.1 hφ ⟨monomial I.1 1, w003933 ((w669417 N).mem_toFinset.1 I.2)⟩
        ((monomial_mem_restrictSupport K).2 (Or.inl hI))]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rintro _ ⟨I, hI, rfl⟩
    exact w961224.2 fun Q hQ => not_not.1 fun h => hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w406246 : w181772 p dep K N (w240864 p dep K 1 N) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hφ => LinearMap.ext fun Q => w961224.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem w792715 : w181772 p dep K N (w360719 p dep K 1 N) = ⊤ := by
  refine eq_top_iff.2 fun _ _ => w961224.2 fun Q hQ => ?_
  have h0 : (Q : v129527 K dep) = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
    fun a ha => not_le.2 (w516864.1 Q.2 a ha) (w910113.1 hQ a ha)
  rw [show Q = 0 from Submodule.coe_eq_zero.1 h0, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w475245 {u u' : Module.End K (w722469 p dep K N)} {g : v129527 K dep →ₗ[K] v129527 K dep}
    (hu : ∀ Q, (u Q : v129527 K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q)
    (M : Submodule K (v129527 K dep)) :
    (w181772 p dep K N M).map u.dualMap = w181772 p dep K N (M.comap g) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ hφ => Submodule.mem_comap.2 <|
    w961224.2 fun Q hQ => w961224.1 hφ (u Q) (by rwa [hu])) fun ψ hψ => ?_
  refine ⟨ψ.comp u', w961224.2 fun Q hQ => w961224.1 hψ _ ?_,
    LinearMap.ext fun Q => congrArg ψ (h' Q)⟩
  rwa [Submodule.mem_comap, ← hu, h]

def w775321 (p : ℕ) (a : v174850 dep) : ι → ℕ := w731930 p (a.mapDomain v952861)

variable (p dep) in
def w765952 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem w275957 (ω : ι → ℝ) (a : v174850 dep) : v957260 p ω a = w765952 p dep ω (w731930 p a) := w723958 ω a

omit [Fintype ι] [DecidableEq ι] in
theorem w861401 (a : v174850 dep) : (a.mapDomain (v952861 (dep := dep))).mapDomain v952861 = a := by
  rw [← Finsupp.mapDomain_comp, show (v952861 ∘ v952861 : v973332 dep → v973332 dep) = id from funext v129398,
    Finsupp.mapDomain_id]

theorem w823769 (ω : ι → ℝ) (a : v174850 dep) : w935783 p ω a = w765952 p dep ω (w775321 p a) :=
  (congrArg (w935783 p ω) (w861401 a)).symm.trans
    ((w291352 ω _).trans (w275957 ω _))

omit [Fact p.Prime] [Fintype ι] in
theorem w466836 (a b : v174850 dep) : w731930 p (a + b) = w731930 p a + w731930 p b :=
  funext fun _ => map_add (Finsupp.weight _) a b

omit [Fact p.Prime] [Fintype ι] in
theorem w279171 : w731930 p (0 : v174850 dep) = 0 := funext fun _ => map_zero (Finsupp.weight _)

omit [Fact p.Prime] [Fintype ι] in
theorem w122871 (v : v973332 dep) (s : ℕ) :
    w731930 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  simp only [w731930, Finsupp.weight_single, Pi.single_apply, eq_comm (a := l), smul_eq_mul]
  split_ifs <;> ring

omit [Fact p.Prime] [Fintype ι] in
theorem w873029 (a b : v174850 dep) : w775321 p (a + b) = w775321 p a + w775321 p b := by
  simp only [w775321, Finsupp.mapDomain_add, w466836]

omit [Fact p.Prime] [Fintype ι] in
theorem w560631 : w775321 p (0 : v174850 dep) = 0 := by
  simp only [w775321, Finsupp.mapDomain_zero, w279171]

omit [Fact p.Prime] [Fintype ι] in
theorem w578263 (v : v973332 dep) (s : ℕ) :
    w775321 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (v952861 v).1.2 * s) :=
  (congrArg (w731930 p) (Finsupp.mapDomain_single (f := v952861))).trans (w122871 _ _)

omit [DecidableEq ι] in
theorem w963595 (N : ℝ) : {a : v174850 dep | w935783 p 1 a < N}.Finite := by
  have hinj : Function.Injective (Finsupp.mapDomain (v952861 (dep := dep)) : v174850 dep → v174850 dep) :=
    Function.LeftInverse.injective (g := Finsupp.mapDomain v952861) w861401
  refine ((w669417 (p := p) (dep := dep) N).preimage hinj.injOn).subset fun a ha => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ← w291352, w861401]
  exact ha

omit [DecidableEq ι] in
theorem w633240 (N : ℝ) : Module.Finite K (w679824 p dep K 1 N) := by
  rw [w679824, restrictSupport_eq_span]
  exact Module.Finite.span_of_finite K ((w963595 N).image _)

theorem w146108 (N : ℝ) :
    Module.finrank K (w679824 p dep K 1 N) = Module.finrank K (w461399 p dep K N) := by
  rw [w155689]
  exact (Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)).trans (Nat.card_coe_set_eq _)

theorem w025986 (π : v129527 K dep →ₗ[K] w461399 p dep K N) (hlt : (w679824 p dep K 1 N).map π = ⊤)
    (w112245 : (w807993 p dep K 1 N).map π = ⊥) : LinearMap.ker π = w807993 p dep K 1 N := by
  classical
  have := w633240 (p := p) (dep := dep) (K := K) N
  have hle : w807993 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 w112245
  have hinj : Function.Injective (π.domRestrict (w679824 p dep K 1 N)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (w146108 N)).2 <|
      LinearMap.range_eq_top.1 (by rw [LinearMap.range_domRestrict, hlt])
  have hdis : w679824 p dep K 1 N ⊓ LinearMap.ker π = ⊥ := (Submodule.eq_bot_iff _).2 fun φ hφ =>
    congrArg Subtype.val (hinj (a₁ := ⟨φ, (Submodule.mem_inf.1 hφ).1⟩) (a₂ := 0)
      (by simpa using (Submodule.mem_inf.1 hφ).2))
  have htop : w807993 p dep K 1 N ⊔ w679824 p dep K 1 N = ⊤ := eq_top_iff.2 fun Q _ => by
    rw [Q.as_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases lt_or_ge (w935783 p 1 a) N with ha | ha
    · exact Submodule.mem_sup_right (by simp [w679824, ha])
    · exact Submodule.mem_sup_left (by simp [w807993, ha])
  rw [← top_inf_eq (LinearMap.ker π), ← htop, sup_inf_assoc_of_le _ hle, hdis, sup_bot_eq]

end w357961.w560388.w846893.w062986
