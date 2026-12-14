import P.M66202

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix Complex w581521.L w581521.w209888 w581521.E.w344946 w581521.Top.U Module Filter Topology w581521.w234091 MvPolynomial
open w581521.E.w590302 hiding w600122 w101144
open scoped w581521.E.w590302
open E (w870640 v419327 w625294 v734540 w265173)
variable {n : ℕ} {L : w148367 n}
section
variable {K : Type} [Field K] {𝒮 : Set (w427199 n K)} {g g' ε H : w427199 n K} {z : K} {b : w295602 n K}
def w065886 (𝒮 : Set (w427199 n K)) (g : w427199 n K) : Prop := ∀ Q : MvPolynomial (Fin n × Fin n) K,
  (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) → eval (fun i => g i.1 i.2) Q = 0
theorem w751627 (φ : w427199 n K →ₗ[K] K) : ∃ Q : MvPolynomial (Fin n × Fin n) K, ∀ a : w427199 n K, eval (fun i => a i.1 i.2) Q = φ a :=
  ⟨∑ i, ∑ j, X (i, j) * C (φ (single i j 1)), fun a => by
    conv_rhs => rw [matrix_eq_sum_single a]
    simp only [map_sum, map_mul, eval_X, eval_C]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]⟩
theorem w065886.v957874 (h : w065886 𝒮 g) {W : Submodule K (w427199 n K)} (e : ∀ a ∈ 𝒮, a ∈ W) : g ∈ W :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W g).1 fun φ u => by
    obtain ⟨Q, q⟩ := w751627 φ
    exact (q g).symm.trans (h Q fun a m => (q a).trans ((Submodule.mem_dualAnnihilator φ).1 u a (e a m)))
theorem w065886.map (h : w065886 𝒮 g) (f : w427199 n K →ₗ[K] w427199 n K) (c : w427199 n K) {𝒯 : Set (w427199 n K)} (e : ∀ a ∈ 𝒮, f a + c ∈ 𝒯) :
    w065886 𝒯 (f g + c) := fun Q u => by
  obtain ⟨Q', q⟩ : ∃ Q' : MvPolynomial (Fin n × Fin n) K, ∀ a : w427199 n K,
      eval (fun i => a i.1 i.2) Q' = eval (fun i => (f a + c) i.1 i.2) Q := by
    clear u
    induction Q using MvPolynomial.induction_on with
    | C t => exact ⟨C t, fun _ => by simp only [eval_C]⟩
    | add p q a b => exact a.elim fun p' a => b.elim fun q' b => ⟨p' + q', fun x => by rw [map_add, map_add, a, b]⟩
    | mul_X p i a =>
      obtain ⟨p', a⟩ := a
      obtain ⟨r, b⟩ := w751627 (entryLinearMap K K i.1 i.2 ∘ₗ f)
      exact ⟨p' * (r + C (c i.1 i.2)), fun x => by rw [map_mul, map_mul, map_add, a, b, eval_C, eval_X]; rfl⟩
  exact (q g).symm.trans (h Q' fun a m => (q a).trans (u _ (e a m)))
def f670928 (ε g : w427199 n K) : w427199 n K := ε * g + (1 - ε)
theorem w581372 : f670928 ε 1 = 1 := by rw [f670928, mul_one, add_sub_cancel]
theorem w060225 (i : ε * ε = ε) (c : g * ε = ε * g) : f670928 ε (g * g') = f670928 ε g * f670928 ε g' := by
  have h : ε * g * ε = ε * g := by rw [mul_assoc, c, ← mul_assoc, i]
  simp only [f670928, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul]
  abel
theorem w841256 (i : ε * ε = ε) : ε * f670928 ε g = ε * g := by rw [f670928, mul_add, mul_sub, ← mul_assoc, i, mul_one, sub_self, add_zero]
theorem w685192 (i : ε * ε = ε) (c : g * ε = ε * g) : f670928 ε g * ε = ε * g := by
  rw [f670928, add_mul, sub_mul, mul_assoc, c, ← mul_assoc, i, one_mul, sub_self, add_zero]
theorem w133990 (e : ε ∈ v325187 L K) (i : ε * ε = ε) (h : w954675 L g) : w954675 L (f670928 ε g) := fun x => by
  have a : ∀ y, ε * ad L K y * ε = ε * ad L K y := fun y => by rw [mul_assoc, ← w327887.1 e, ← mul_assoc, i]
  rw [f670928, add_mulVec, ← mulVec_mulVec, w512220, w112261 e, w112261 (sub_mem (one_mem _) e), add_mul, mul_assoc, h]
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, a, mul_one, one_mul, ← w327887.1 e]
  abel
theorem w277590 (g : w427199 n K) : (spectrum K g).ncard ≤ n := by
  classical
  refine (Set.ncard_le_ncard (t := g.charpoly.roots.toFinset) (fun a u => ?_) (Finset.finite_toSet _)).trans ?_
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots g.charpoly_monic.ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 u))
  · rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (by simp))
variable [CharZero K]
def v665522 (H : w427199 n K) (z : K) : w427199 n K := 1 + (z - 1) • (2 : K)⁻¹ • (H ^ 2 + H) + (z⁻¹ - 1) • (2 : K)⁻¹ • (H ^ 2 - H)
theorem w612333 (h : H ^ 3 = H) : ⨆ k, w654877 H k = ⊤ := Submodule.eq_top_iff'.2 fun v => by
  have e : ∀ (k : ℤ) (M : w427199 n K), H * M = (k : K) • M → M *ᵥ v ∈ ⨆ k, w654877 H k := fun k M e =>
    Submodule.mem_iSup_of_mem k (w719129.2 (by rw [mulVec_mulVec, e, smul_mulVec]))
  have := add_mem (e 0 (1 - H ^ 2) (by rw [mul_sub, ← pow_succ', h]; simp)) (Submodule.smul_mem _ (2 : K)⁻¹ (add_mem
    (e 1 (H ^ 2 + H) (by rw [mul_add, ← pow_succ', h, ← sq, add_comm]; simp))
    (e (-1) (H ^ 2 - H) (by rw [mul_sub, ← pow_succ', h, ← sq]; simp))))
  rwa [← add_mulVec, ← smul_mulVec, ← add_mulVec, add_add_sub_cancel, ← two_smul K, inv_smul_smul₀ two_ne_zero, sub_add_cancel,
    one_mulVec] at this
theorem w046917 (h : H ^ 3 = H) (z : K) (k : ℤ) : ∀ w ∈ w654877 H k, v665522 H z *ᵥ w = z ^ k • w := fun w u => by
  have e := w719129.1 u
  have e2 : H ^ 2 *ᵥ w = ((k : K) * k) • w := by rw [sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul]
  have w694113 : ((k * (k - 1) * (k + 1) : ℤ) : K) • w = 0 := by
    have := congrArg (· *ᵥ w) h
    simp only [pow_succ' H 2, ← mulVec_mulVec, e2, mulVec_smul, e, smul_smul] at this
    rw [← sub_eq_zero.2 this, ← sub_smul]
    congr 1
    push_cast
    ring
  rcases smul_eq_zero.1 w694113 with w694113 | rfl
  · simp only [v665522, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, e, e2]
    rcases mul_eq_zero.1 (Int.cast_eq_zero.1 w694113) with w694113 | w694113
    · rcases mul_eq_zero.1 w694113 with rfl | w694113
      · simp
      · rw [sub_eq_zero.1 w694113, zpow_one, Int.cast_one]; module
    · rw [eq_neg_of_add_eq_zero_left w694113, _root_.zpow_neg_one, Int.cast_neg, Int.cast_one]; module
  · rw [mulVec_zero, smul_zero]
theorem w454906 (h : H ^ 3 = H) (z0 : z ≠ 0) : v665522 H z * v665522 H z⁻¹ = 1 := w582071 (w612333 h) fun k w u => by
  rw [← mulVec_mulVec, w046917 h _ k w u, mulVec_smul, w046917 h _ k w u, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ z0,
    _root_.one_zpow, one_smul, one_mulVec]
theorem w205603 (h : ad L K b ^ 3 = ad L K b) (z0 : z ≠ 0) : w954675 L (v665522 (ad L K b) z) := by
  obtain ⟨s, a, e⟩ := w026410 (w612333 h) z0
  rwa [w582071 (w612333 h) fun k w u => (w046917 h z k w u).trans (e k w u).symm]
omit [CharZero K] in
theorem w681030 (c : Commute H g) : v665522 H z * g = g * v665522 H z :=
  ((Commute.one_left g).add_left ((((c.pow_left 2).add_left c).smul_left _).smul_left _)).add_left
    ((((c.pow_left 2).sub_left c).smul_left _).smul_left _)
omit [CharZero K] in
theorem w483173 (i : ε * ε = ε) (c : ε * H = H * ε) : f670928 ε (v665522 H z) = v665522 (ε * H) z := by
  rw [v665522, v665522, f670928, Commute.mul_pow c, sq ε, i]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  abel
omit [CharZero K] in
theorem w527825 (i : g * g' = 1) : g * v665522 H z * g' = v665522 (g * H * g') z := by
  rw [v665522, v665522, w833109 i (mul_eq_one_comm.1 i)]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, i]
omit [CharZero K] in
theorem w217892 {K' : Type} [Field K'] (f : K →+* K') : (v665522 H z).map f = v665522 (H.map f) (f z) := Matrix.ext fun i j => by
  simp [v665522, one_apply, sq, mul_apply, apply_ite f, map_ofNat]
theorem w621389 {s : Set (w295602 n ℚ)} {V : w579530 n K} (e : ∀ v ∈ s, w972854 K v ∈ V) : ∀ v ∈ Submodule.span ℚ s, w972854 K v ∈ V :=
  (Submodule.span_le (p := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 e
theorem w887737 {V : w579530 n K} (e : ∀ v, w972854 K v ∈ V) (y : w295602 n K) : y ∈ V := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => V.smul_mem _ (w480835 (R := K) i ▸ e _)
omit [CharZero K] in
theorem w370625 (U : w579530 n K) : ∃ A : w427199 n K, (∀ a, A *ᵥ a ∈ U) ∧ ∀ a ∈ U, A *ᵥ a = a := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have q := LinearMap.toMatrix'_mulVec (U.subtype ∘ₗ f)
  exact ⟨_, fun a => q a ▸ (f a).2, fun a u => (q a).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))⟩
variable (L) in
def w293067 (A : w427199 n K) : w579530 n K where
  carrier := {v | ∃ f : w427199 n K →ₗ[K] w295602 n K, ∀ g, (∀ X ∈ v325187 L K, g * X = X * g) → f (g * A) = g *ᵥ v}
  add_mem' := fun ⟨f, a⟩ ⟨f', b⟩ => ⟨f + f', fun g c => by rw [LinearMap.add_apply, a g c, b g c, mulVec_add]⟩
  zero_mem' := ⟨0, fun g _ => (mulVec_zero g).symm⟩
  smul_mem' := fun t _ ⟨f, a⟩ => ⟨t • f, fun g c => by rw [LinearMap.smul_apply, a g c, mulVec_smul]⟩
omit [CharZero K] in
theorem w240190 {A X : w427199 n K} (c : X ∈ v325187 L K) (v : w295602 n K) : X *ᵥ A *ᵥ v ∈ w293067 L A :=
  ⟨X.mulVecLin ∘ₗ (mulVecBilin K K).flip v, fun g e => show X *ᵥ (g * A) *ᵥ v = _ by
    rw [← mulVec_mulVec, mulVec_mulVec, ← e X c, ← mulVec_mulVec]⟩
end
theorem w034855 {K : Type} [NormedField K] [CharZero K] (H : w427199 n K) {t : ℕ → K} (z : ∀ j, t j ≠ 0 ∧ 1 + t j ≠ 0)
    (h : Tendsto t atTop (𝓝 0)) : Tendsto (fun j => (t j)⁻¹ • (v665522 H (1 + t j) - 1)) atTop (𝓝 H) := by
  have := ((((h.const_add 1).inv₀ (by simp)).neg.smul_const ((2 : K)⁻¹ • (H ^ 2 - H))).const_add ((2 : K)⁻¹ • (H ^ 2 + H))).congr
    (f₂ := fun j => (t j)⁻¹ • (v665522 H (1 + t j) - 1)) fun j => by
      have := (z j).1
      have := (z j).2
      rw [v665522]
      match_scalars <;> field_simp <;> ring
  rwa [show (2 : K)⁻¹ • (H ^ 2 + H) + -(1 + 0 : K)⁻¹ • (2 : K)⁻¹ • (H ^ 2 - H) = H by rw [add_zero, inv_one]; module] at this

variable {l : ℕ} [Fact l.Prime] {D : w063846} {y : w295602 D.n ℝ} {k : w870640} {S : w911996}
theorem w031806 : Continuous (w075445 l) := continuous_algebraMap _ _
theorem w344057 (j : ℕ) : w075445 l (l ^ (j + 1)) ≠ 0 ∧ 1 + w075445 l (l ^ (j + 1)) ≠ 0 :=
  ⟨(map_ne_zero _).2 (pow_ne_zero _ w702372), by
    have : ((1 + l ^ (j + 1) : ℕ) : w564480 l) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this⟩
theorem w052599 : Tendsto (fun j : ℕ => w075445 l (l ^ (j + 1))) atTop (𝓝 0) :=
  map_zero (w075445 l) ▸ (w031806.tendsto 0).comp (w978236.comp (tendsto_add_atTop_nat 1))
omit [Fact l.Prime] in
theorem w497045 {s : ℕ} {Z : Fin s → w295602 D.n ℂ} (h : ∀ i, ad D.L ℂ (Z i) ^ 3 = 0) {P : Submonoid (w427199 D.n ℂ)}
    (e : ∀ i, Lie.v298013 D.L (D.e2 (Z i)) → D.e2 (Z i) ∈ P) : (List.ofFn fun i => D.e2 (Z i)).prod ∈ P :=
  P.list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => e i ⟨.of_mul_eq_one _ (w083234 (h i)), w226215 (h i)⟩)
def w265755 {K : Type} [Field K] (L : w148367 n) : Submonoid (w427199 n K) :=
  ⟨⟨{g | Lie.v298013 L g}, fun a b => ⟨a.1.mul b.1, w954675.mul a.2 b.2⟩⟩, isUnit_one, fun x => by rw [one_mul, mul_one, one_mulVec]⟩
theorem w256465 (ht : w306800.w917669 S) (h : (S.C D).w231743 k y) (σ : ℂ ≃+* w564480 l) : ∃ (s : ℕ) (Z : Fin s → w295602 D.n ℂ) (b : w295602 D.n (w564480 l)),
    (∀ i, Z i ∈ Submodule.span ℂ (v337716 '' (w398963 (D.v804134 y) : Set (w295602 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
    b = σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • v337716 y)) ∧ ad D.L _ b ^ 3 = ad D.L _ b ∧
    ∀ A : w427199 D.n ℚ, (∀ a, A *ᵥ a ∈ D.w107538 (D.v804134 y)) → ∀ z ≠ 0,
      w065886 {X | ∃ g ∈ w611110 l (S.C D) k y, X = g.map (w075445 l) * w246276 _ A} (v665522 (ad D.L _ b) z * w246276 _ A) := by
  obtain ⟨φ, f⟩ := E.w628956.w738226 l
  obtain ⟨s, Z, g, w512847, e, H⟩ := ht D y k h l ⟨(NormedField.toAbsoluteValue _).comp (f := σ.toRingHom) σ.injective,
    σ.trans (φ.toRingEquiv.trans σ.symm), fun a b => (congrArg norm (map_add σ a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ⟨Fact.out, (congrArg norm ((map_natCast σ l).trans (map_natCast (w075445 l) l).symm)).trans ((norm_algebraMap' _ _).trans Padic.norm_p)⟩,
    fun a => ⟨(congrArg norm (σ.apply_symm_apply _)).trans (E.w628956.w440391 l φ _), fun u => show ‖σ (σ.symm (φ (σ a)) - a ^ l)‖ < 1 by
      rw [map_sub, map_pow, σ.apply_symm_apply]; exact f _ u⟩⟩
  have w412269 : Lie.v298013 D.L g := e ▸ w497045 (P := w265755 D.L) (fun i => (w512847 i).2) fun _ a => a
  obtain ⟨i, i', -⟩ := v449048 w412269
  have e1 : ad D.L _ (σ ∘ (g *ᵥ (-I • v337716 y))) = (g * (-I • D.w046811 y) * g⁻¹).map σ := by
    rw [w063846.w046811, ← w758509, ← w954675.w819044 w412269.2 i]
    exact (w600122 σ.toRingHom _).symm
  have q : ∀ (x : Fin D.n × Fin D.n → ℂ) (Q : MvPolynomial _ (w564480 l)), σ (eval x (map σ.symm.toRingHom Q)) = eval (σ ∘ x) Q :=
    fun x Q => by induction Q using MvPolynomial.induction_on <;> simp_all
  refine ⟨s, Z, _, w512847, rfl, ?_, fun A hA z z0 Q hQ => ?_⟩
  · rw [← e, e1]
    refine (map_pow σ.toRingHom.mapMatrix _ 3).symm.trans (congrArg σ.toRingHom.mapMatrix ?_)
    rw [w833109 i i', smul_pow, w063846.w046811, w178239 (connectedComponentIn_subset _ _ h.1), neg_pow, I_pow_three]
    simp [show (-1 : ℂ) ^ 3 = -1 by norm_num]
  · have := congrArg σ (H A (map σ.symm.toRingHom Q) hA (fun τ u a m => by
      obtain ⟨g, t⟩ := w412079 (l := l) m
      have := (((continuous_eval Q).comp (continuous_pi fun i : Fin D.n × Fin D.n => ((continuous_id.matrix_map w031806).matrix_mul
        (continuous_const (y := w246276 (w564480 l) A))).matrix_elem i.1 i.2)).norm.tendsto g).comp t
      simp only [Function.comp_apply, id, hQ _ ⟨g, ⟨u, ⟨τ, a, m⟩, t⟩, rfl⟩, norm_zero] at this
      refine this.congr fun j => congrArg norm (Eq.trans ?_ (q _ Q).symm)
      exact congrArg (eval · Q) (funext fun i => by simp [mul_apply, w246276, w692049.w277309])) (σ.symm z) ((map_ne_zero _).2 z0))
    rw [q, map_zero, show 1 + (σ.symm z - 1) • D.v132842 y + ((σ.symm z)⁻¹ - 1) • D.pm y = v665522 (-I • D.w046811 y) (σ.symm z) by
      rw [v665522, w063846.v132842, w063846.pm, smul_pow, neg_sq, I_sq]; module, w527825 i] at this
    rw [← e, e1, ← σ.apply_symm_apply z, ← w263182 σ.toRingHom, ← show _ = v665522 (Matrix.map _ σ) (σ _) from w217892 σ.toRingHom,
      ← Matrix.map_mul]
    exact this
end w581521.E7
