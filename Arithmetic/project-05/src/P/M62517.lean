module
public import P.M48503
public import P.M60378
public import P.M19236
public import P.M24059

@[expose] public section

noncomputable section
namespace w387988.w430892.w192698
open MvPolynomial w439130.V.w618655

variable (S : w192698)

private theorem w429656 {Ω C ι : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (w : ι → Ω) (h : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen w) x) : IsAlgClosed C := by
  let A := algebraicClosure (gen w) Ω
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed (gen w)
  have hmem : ∀ c : C, algebraMap C Ω c ∈ A := fun c => mem_algebraicClosure_iff.2 ((h _).1 ⟨c, rfl⟩)
  let e : C →+* A := (algebraMap C Ω).codRestrict A hmem
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab => (algebraMap C Ω).injective (congrArg Subtype.val hab), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (h z).2 (mem_algebraicClosure_iff.1 z.2)
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv A C (RingEquiv.ofBijective e hbij).symm

private theorem w458146 {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (w952561 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, w952561 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, w952561 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, w952561 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, w952561 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v w573381 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at w573381
    rw [LinearMap.mem_ker, hK]
    exact h v w573381
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem w153573 (D : Derivation S.E K K) (A B : S.G.v294081 K) :
    S.w911943 D (A - B) = S.w911943 D A - S.w911943 D B := by
  funext a
  simp [w192698.w911943, map_sub]

private theorem w090326 {p : ℕ} {P : S.G.v294081 K} {δ : S.G.v294081 L} (lam : Fin p → Fin S.ω.g → S.E)
    (hc : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.w911943 D P = fun b => algebraMap S.E K (v b))
    (h : ∀ (D : Derivation S.E L L) i, ∑ b, lam i b • S.w911943 D δ b = 0) : S.w788159 P δ := by
  intro w952561 w078144 D
  obtain ⟨c, hcb⟩ := w458146 lam w952561 fun v w573381 => w078144 v ((hc v).1 w573381)
  calc ∑ b, w952561 b • S.w911943 D δ b = ∑ b, ∑ i, c i • (lam i b • S.w911943 D δ b) := by
        simp [hcb, Finset.sum_smul, mul_smul]
    _ = ∑ i, c i • ∑ b, lam i b • S.w911943 D δ b := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum]
    _ = 0 := by simp [h D]

private theorem w293098 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.v294081 K₀) (δ : S.G.v294081 L) :
    S.w788159 (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) δ ↔ S.w788159 P₀ δ := by
  simp only [w192698.w788159, S.w791428]

private theorem w664698 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.v294081 K₀) :
    S.w885065 (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) = S.w885065 P₀ := by
  rw [w192698.w885065, w192698.w885065, S.w052213]

private theorem w167733 {C : Type} [Field C] [Algebra S.E C] [Algebra C K] [Algebra C L]
    [IsScalarTower S.E C K] [IsScalarTower S.E C L] {P : S.G.v294081 K} {p : S.G.v294081 L} (h : P.w440010 C p) :
    P.w440010 S.E p := by
  intro q e hq h0
  have := h (map (algebraMap S.E C) q) e (hq.map _) (by rw [aeval_map_algebraMap]; exact h0)
  rwa [aeval_map_algebraMap] at this

private theorem w143479 {P : S.G.v294081 K} (h : P.w440010 S.E (0 : S.G.v294081 L)) :
    (0 : S.G.v294081 S.E) ∈ S.w213036 P := by
  have h0 : (0 : S.G.v294081 S.E) ∈ S.w213036 (0 : S.G.v294081 L) := by
    have := S.w052213 (Algebra.ofId S.E L) (0 : S.G.v294081 S.E)
    rw [map_zero] at this
    rw [this]
    exact fun _ _ _ h => h
  exact w473788.v294081.w440010.trans h h0

private theorem w273731 {K₂ : Type} [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]
    (f : K →ₐ[S.E] K₂) (P : S.G.v294081 K) (c : Fin S.ω.g → S.E) {n : ℕ} (a y : Fin n → K)
    (h : ∀ D : Derivation S.E K K, ∑ b, c b • S.w911943 D P b = ∑ j, a j * D (y j)) (D' : Derivation S.E K₂ K₂) :
    ∑ b, c b • S.w911943 D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b = ∑ j, f (a j) * D' (f (y j)) := by
  obtain ⟨o, x, ho, hx⟩ := w473788.v294081.w940428 S.homogeneous P
  have hfo : S.ω.w402805 o fun l => (f.restrictScalars S.k) (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [w883088.w075495, ho.2.2 j, map_zero]⟩
  have w573381 : ∀ (D : Derivation S.E K K) b, S.w911943 D P b = ∑ l, aeval x (S.ω.c b o l) * D (x l) := by
    intro D b
    rw [w192698.w911943, S.G.w326862 S.homogeneous b _ hx ho]
    simp [w473788.v080867]
  have hv' : ∀ b, S.w911943 D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b =
      ∑ l, f (aeval x (S.ω.c b o l)) * D' (f (x l)) := by
    intro b
    rw [w192698.w911943, S.G.w326862 S.homogeneous b _ (S.G.w508735 S.homogeneous _ hx) hfo]
    simp only [w473788.v080867, Derivation.restrictScalars_apply, AlgHom.restrictScalars_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (aeval fun l => f (x l)) (S.ω.c b o l) = f (aeval x (S.ω.c b o l)) from
      w883088.w075495 (f.restrictScalars S.k) x _]
  let d := KaehlerDifferential.D S.E K
  let w : KaehlerDifferential S.E K :=
    ∑ b, algebraMap S.E K (c b) • ∑ l, aeval x (S.ω.c b o l) • d (x l) - ∑ j, a j • d (y j)
  have hw : w = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K w).1 fun φ => ?_
    have hφ : ∀ z, (φ.compDer d) z = φ (d z) := fun z => rfl
    have := h (φ.compDer d)
    simp only [w573381, hφ, Algebra.smul_def] at this
    simp only [w, map_sub, map_sum, map_smul, smul_eq_mul]
    linear_combination this
  letI : Algebra K K₂ := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K K₂ := .of_algebraMap_eq fun z => (f.commutes z).symm
  let D'' : Derivation S.E K K₂ := D'.compAlgebraMap K
  have w431364 : ∀ z, D'' z = D' (f z) := fun z => rfl
  have h0 := congrArg D''.liftKaehlerDifferential hw
  simp only [w, d, map_sub, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero,
    Algebra.smul_def, w431364, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes] at h0
  simp only [hv', Algebra.smul_def]
  linear_combination h0

theorem w778601.w624126 (hsub : w670128) (w789970 : w578328) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.w778601 g θ P o ξ C) (t : Fin Γ.p → Fin Γ.a → C)
    (ht : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.w911943 D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)))
    {Q : S.G.v294081 C} {η : Fin (S.r + 1) → C} (hη : S.ω.w402805 o η) (hQ : Q.v753664 η)
    (hspec : w309589 C ξ η) :
    ∃ H : AddSubgroup (S.G.v294081 S.E),
      S.w213036 (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) = H ∧ H ≤ S.w885065 P := by
  classical
  set w437522 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q
  set δ := P - w437522 with hδ
  haveI : IsAlgClosed C := w429656 _ Γ.closure
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.w057218 P
  have hstab : S.w885065 P = S.w885065 P₀ := by rw [← hP₀]; exact S.w664698 _ _
  have w250770 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (δ' : S.G.v294081 L), S.w788159 P δ' ↔ S.w788159 P₀ δ' := fun δ' => by
    rw [← hP₀]; exact S.w293098 _ _ _
  have hPQ : P.w440010 C w437522 := by
    refine (w473788.v294081.w486827 Γ.w994966 (S.G.w508735 S.homogeneous _ hQ) Γ.w821796.2.1
      (show algebraMap C Ω (η o) = 1 by rw [hη.2.1, map_one])).2 fun q hq => ?_
    change aeval (algebraMap C Ω ∘ η) q = 0
    rw [MvPolynomial.aeval_algebraMap_apply, hspec q hq, map_zero]
  have w717890 : P.w440010 C P := fun _ _ _ h => h
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := w883088.w384627 S.E C Ω Ω
  letI : Algebra S.k K₂ := ((algebraMap S.E K₂).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₂ := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k C K₂ := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E C x, ← IsScalarTower.algebraMap_apply S.E C K₂]
    rfl
  set δ' := S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P
    with w472162
  have w140081 : S.w788159 P δ' := by
    refine S.w090326 Γ.lam (fun v => Γ.constant v) fun D j => ?_
    have e1 := S.w273731 (i.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    have e2 := S.w273731 (i'.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    simp only [AlgHom.restrictScalars_apply, AlgHom.commutes] at e1 e2
    rw [w472162, w153573]
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    erw [e1, e2]
    exact sub_self _
  have w604623 : (0 : S.G.v294081 S.E) ∈ S.w213036 δ' := by
    have := S.G.w897823 S.homogeneous i i' hi w717890 w717890
    rw [sub_self] at this
    exact S.w143479 (S.w167733 this)
  have w884580 : δ'.w440010 S.E δ := S.w167733 (S.G.w897823 S.homogeneous i i' hi w717890 hPQ)
  have w503237 : S.w213036 δ' ⊆ S.w885065 P := fun c hc => by
    have := hsub S K₀ K₂ P₀ δ' hgen ((w250770 δ').1 w140081) c hc 0 w604623
    rwa [sub_zero, ← hstab] at this
  have w005232 : S.w785189 (S.w885065 P) δ := by
    have := (S.w223748 δ' δ).2 w884580
    exact fun q e hq h0 => this q e hq fun p hp => h0 p (w503237 hp)
  have w539423 : S.w788159 P δ := (w250770 δ).2 (w789970 S K₀ Ω P₀ δ hgen (hstab ▸ w005232))
  have w463541 : (0 : S.G.v294081 S.E) ∈ S.w213036 δ := by
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω)) := by
      have : Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω) =
          (Algebra.TensorProduct.rid C C Ω).toAlgHom :=
        Algebra.TensorProduct.ext' fun a b => by simp [Algebra.smul_def, mul_comm]
      rw [this]
      exact (Algebra.TensorProduct.rid C C Ω).injective
    have w038899 : Q.w440010 C w437522 := w670128.w574982 S.G S.homogeneous (fun _ _ _ h => h)
    have := S.G.w897823 S.homogeneous (AlgHom.id C Ω) (Algebra.ofId C Ω) hinj hPQ w038899
    have e1 : S.G.map S.homogeneous ((AlgHom.id C Ω).restrictScalars S.k) P = P :=
      w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous _ (w473788.v294081.w627354 P)) (w473788.v294081.w627354 P)
    have e2 : S.G.map S.homogeneous ((Algebra.ofId C Ω).restrictScalars S.k) Q = w437522 := rfl
    rw [e1, e2, sub_self] at this
    exact S.w143479 (S.w167733 this)
  have w504296 : S.w213036 δ ⊆ S.w885065 P := fun c hc => by
    have := hsub S K₀ Ω P₀ δ hgen ((w250770 δ).1 w539423) c hc 0 w463541
    rwa [sub_zero, ← hstab] at this
  have w326060 : S.w788159 δ δ := by
    intro w952561 w078144 D
    refine w539423 w952561 (fun v w573381 => w078144 v ?_) D
    obtain ⟨D₀, w341762⟩ := w573381
    have hu : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := (Γ.kernel D₀).2 fun i => by
      rw [w341762]
      have := ((Γ.constant v).2 ⟨D₀, w341762⟩) i
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, this, map_zero]
    have hC : ∀ x : C, D₀ (algebraMap C Ω x) = 0 := fun x =>
      w671996.w715105 (D₀.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure _).1 ⟨x, rfl⟩)
    have w307765 : S.w911943 D₀ w437522 = 0 := by
      funext a
      have := S.G.w096168 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a
        (((0 : Derivation S.E C C)).restrictScalars S.k) (D₀.restrictScalars S.k) (fun x => by simpa using hC x) Q
      simp only [w192698.w911943, Pi.zero_apply]
      rw [this]
      have w783849 := congrFun (w578328.w782212 S Q) a
      simp only [w192698.w911943, Pi.zero_apply] at w783849
      rw [w783849, map_zero]
    refine ⟨D₀, ?_⟩
    rw [hδ, w153573, w341762, w307765, sub_zero]
  obtain ⟨K₁, δ₀, w111328, hδ₀⟩ := S.w057218 δ
  have w513947 : ∀ c ∈ S.w213036 δ, c ∈ S.w885065 δ := fun c hc => by
    have hA : S.w788159 δ₀ δ := (S.w293098 K₁.val δ₀ δ).1 (by rw [hδ₀]; exact w326060)
    have := hsub S K₁ Ω δ₀ δ w111328 hA c hc 0 w463541
    rwa [sub_zero, ← S.w664698 K₁.val δ₀, hδ₀] at this
  have hmem : ∀ c, c ∈ S.w885065 δ → c ∈ S.w213036 δ := fun c hc => by
    have := (S.w594019 δ c).1 hc 0 w463541
    rwa [zero_add] at this
  exact ⟨S.w885065 δ, Set.ext fun c => ⟨w513947 c, hmem c⟩, fun c hc => w504296 (hmem c hc)⟩

end w387988.w430892.w192698
