import P.M32854
import P.M34072
import P.M50717

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix Complex w581521.L w581521.w209888 w581521.E.w344946 w581521.Top.U Module Filter Topology w581521.w234091 MvPolynomial
open w581521.E.w590302 hiding w600122 w101144
open scoped w581521.E.w590302
open E (w870640 v419327 w625294 v734540 w265173)
open scoped IntermediateField
variable {l : ℕ} [Fact l.Prime] {D : w063846} {x y : w295602 D.n ℝ} {k : w870640} {S : w911996} {C : D.v410370} {U 𝔱 : w508236 D.n} {ε : w427199 D.n (w564480 l)}
  {g : w427199 D.n ℚ_[l]}
omit [Fact l.Prime] in
theorem w158629 (c : D.w481399 𝔱 = 𝔱) {z} (u : z ∈ w398963 𝔱) : ∀ a ∈ 𝔱, w776185 D z a := fun a v =>
  w796401.1 (c.symm ▸ w663332 v : w729349 a ∈ w398963 (D.w481399 𝔱)) z u
omit [Fact l.Prime] in
theorem w939706 (w497427 : F.w973823) {δ : w427199 D.n ℚ} (h : D.w668408 𝔱 x) (c : D.w481399 𝔱 = 𝔱) (f : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∀ z ∈ D.X, W.w039537 δ z = z ↔ z = x := by
  have a : ∀ z, W.w039537 δ z = z ↔ z ∈ w398963 𝔱 := fun z => ⟨fun e => w990276.2 fun φ => (f _).2 ((w717446 φ δ z).symm.trans
    (congrArg _ e)), fun u => (w934931 (W := LinearMap.eqLocus (w343542 δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (w506176 δ b).trans (congrArg w729349 ((f b).1 v))) u⟩
  have b : ∀ z ∈ w398963 𝔱, w234091.w290982 D 𝔱 0 z := fun z u => ⟨w342578 ▸ zero_mem _, fun c' v _ => w158629 c u c' v⟩
  exact fun z u => (a z).trans ⟨fun v => w006108.w224287 w497427 (w115923 h) ⟨u, sub_mem v h.2.2⟩ (b z v) (b x h.2.2), fun e => e ▸ h.2.2⟩
theorem w106835 (h : w900565 D g) {X} (c : X ∈ v325187 D.L (w564480 l)) : g.map (w075445 l) * X = X * g.map (w075445 l) := w949285 (fun ω w => by
  rw [← w263182 (w075445 l), ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (·.map (w075445 l)) (h ω (w327887.1 w))) c
theorem w867381 {V : Set (w295602 D.n ℚ_[l])} {a} (h : a ∈ Submodule.span ℚ_[l] V) : ε *ᵥ (w075445 l ∘ a) ∈ v324100 ε V :=
  (Submodule.span_le (p := ((v324100 ε V).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (w564480 l)).compLeft _))).2 (fun _ => w776610) h
omit [Fact l.Prime] in
theorem w949594 (a2 : w810138.F.w410957) (s : W.v699051 D) {K : Type} [Field K] [CharZero K] {ε : w427199 D.n K} (c : ε ∈ v325187 D.L K) (z : ε ≠ 0)
    (σ₀ : ℂ ≃+* K) {v : w295602 D.n ℂ} (h : ∀ σ : ℂ ≃+* K, ε *ᵥ (σ ∘ v) = 0) : v = 0 := by
  have c' := w931455 σ₀.symm.toRingHom c
  let f := (ε.map σ₀.symm).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft (Fin D.n)
  have q : ∀ x, f (w684624 x) = ε.map σ₀.symm *ᵥ LT.A.v930430 x := fun x => congrArg _ (funext fun _ => Rat.cast_intCast _)
  refine LT.A.v467982 a2 (Θ := ε.map σ₀.symm) (fun a b e => w143237 (LinearMap.ker_eq_bot (f := f).1 ((s.2 _ fun a b (u : _ *ᵥ w972854 ℂ b = 0) =>
    show _ *ᵥ w972854 ℂ _ = 0 from ?_).resolve_right fun t => z (Matrix.map_injective σ₀.symm.injective ?_))
      ((q a).trans (e.trans (q b).symm)))) v fun σ => ?_
  · rw [← w172034, ← w824640]
    exact (w845727 c' _ _).trans ((congrArg _ u).trans (mulVec_zero _))
  · refine (ext_iff_mulVec.2 fun w => ?_).trans (Matrix.map_zero _ (map_zero _)).symm
    exact (w887737 (V := LinearMap.ker (ε.map σ₀.symm).mulVecLin) (fun v => t.ge (Submodule.mem_top (x := v))) w).trans (zero_mulVec w).symm
  · have := (w101144 σ₀.symm.toRingHom _ _).symm.trans (congrArg _ (h (σ.trans σ₀)))
    exact (congrArg _ (funext fun i => (σ₀.symm_apply_apply _).symm)).trans (this.trans (funext fun _ => map_zero _))
variable (ε C k y) in
def w421579 : Set (w427199 D.n (w564480 l)) := {s | ∃ g ∈ w611110 l C k y, s = f670928 ε (g.map (w075445 l))}
theorem v954721 (w131620 : w659764) (w399620 : w447129) (w733006 : w289900) (w317680 : w001289) (ht : w306800.w917669 S) (h : (S.C D).w231743 k y) (pr : v785893 D ε)
    (w357546 : Top.w042895 D (D.w107538 (D.v804134 y))) {m : ℕ} (hm : ∀ s ∈ w421579 y k (S.C D) ε, (spectrum (w564480 l) s).ncard ≤ m) :
    ∃ w206272, v324100 ε (v056009 l (S.C D) k y) ≤ w206272 ∧ w206272 ≤ LinearMap.range ε.mulVecLin ⊓ w831843 D.L (v324100 ε (v056009 l (S.C D) k y)) ∧ Lie.Sub D.L w206272 ∧
      (∀ σ : ℂ ≃+* w564480 l, ∃ (s : ℕ) (Z : Fin s → w295602 D.n ℂ) (b : _), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
        b = ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • v337716 y))) ∧ b ∈ w206272 ∧ ad D.L _ b ^ 3 = ad D.L _ b) ∧
      ∀ b ∈ w206272, (spectrum (w564480 l) (ad D.L _ b)).ncard ≤ m := by
  have c := w327887.2 pr.2.1
  have i := pr.1
  have cm := fun g (u : g ∈ w611110 l (S.C D) k y) => w106835 (w329786 w317680 u) c
  obtain ⟨𝒮, w042600⟩ := w131620 (w564480 l) D.n ⟨⟨w421579 y k (S.C D) ε, by
    rintro _ _ ⟨g, u, rfl⟩ ⟨g', u', rfl⟩
    exact ⟨_, w726993 u u', by rw [Matrix.map_mul, w060225 i (cm g u)]⟩⟩, 1, w849469 h.1, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), w581372]⟩
  replace w042600 : ∀ g, g ∈ 𝒮 ↔ w065886 (w421579 y k (S.C D) ε) g := w042600
  let 𝒢 : Submonoid (w427199 D.n (w564480 l)) := ⟨⟨{s | w954675 D.L s ∧ s * ε = ε * s ∧ s ∈ 𝒮 ∧ ∃ s' ∈ 𝒮, s * s' = 1},
    fun {a b} ⟨a1, a2, a3, a', w560602, w531508⟩ ⟨w747348, w583709, w462446, b', w810668, w623347⟩ => ⟨a1.mul w747348, Commute.mul_left a2 w583709, mul_mem a3 w462446, _, mul_mem w810668 w560602,
      by rw [mul_assoc, ← mul_assoc b, w623347, one_mul, w531508]⟩⟩, (w265755 D.L).one_mem.2, Commute.one_left ε, one_mem _, 1, one_mem _, mul_one 1⟩
  let T : Set (w295602 D.n (w564480 l)) := {b | ε *ᵥ b = b ∧ ∃ g : ℕ → _, (∀ j, g j ∈ 𝒢) ∧
    Tendsto (fun j => (w075445 l (l ^ (j + 1)))⁻¹ • (g j - 1)) atTop (𝓝 (ad D.L _ b))}
  have w374330 : ∀ V : w579530 D.n (w564480 l), (∀ s ∈ 𝒢, ∀ v ∈ V, s *ᵥ v ∈ V) → Submodule.span _ T ≤ w831843 D.L V := fun V e =>
    Submodule.span_le.2 fun b ⟨_, g, u, t⟩ => w842896.2 fun v w => w628583 t fun j => sub_mem (e _ (u j) v w) w
  have g1 : ∀ g ∈ w611110 l (S.C D) k y, f670928 ε (g.map (w075445 l)) ∈ 𝒢 := fun g u => by
    obtain ⟨g', u', e⟩ := w881235 u
    exact ⟨w133990 c i (w473014 (w075445 l) (w628522 u)), (w685192 i (cm g u)).trans (w841256 i).symm, (w042600 _).2 fun Q q => q _ ⟨g, u, rfl⟩, _,
      (w042600 _).2 fun Q q => q _ ⟨g', u', rfl⟩, by
        rw [← w060225 i (cm g u), ← Matrix.map_mul, mul_eq_one_comm.1 e, Matrix.map_one _ (map_zero _) (map_one _), w581372]⟩
  refine ⟨Submodule.span _ T, w585913 (w951448 (V := ((Submodule.span _ T).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (w564480 l)).compLeft _)) fun ω w g u a ⟨e, e0, t⟩ => show ε *ᵥ (w075445 l ∘ _) ∈ Submodule.span _ T from ?_),
    le_inf (Submodule.span_le.2 fun b u => ⟨b, u.1⟩) (w374330 _ fun s u => ?_), fun a u => w842896.1 (w374330 _ (fun s u => ?_) u),
    fun σ => ?_, fun b u => ?_⟩
  · obtain ⟨z, q⟩ := w828330 D.mem c i pr.2.2 (w413334 (w327887.2 w))
    rw [w101144, mulVec_mulVec, show (v734540 ω).map _ = _ from w263182 _ ω, q, smul_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨by rw [mulVec_mulVec, i], fun j => f670928 ε ((g ^ (e * l ^ (j + 1))).map (w075445 l)),
      fun j => g1 _ (pow_mem (S := (⟨⟨w611110 l (S.C D) k y, w726993⟩, w849469 h.1⟩ : Submonoid _)) u _), ?_⟩)
    rw [w112261 c, ← w600122]
    refine (v274435 tendsto_const_nhds ((((continuous_id.matrix_map w031806).tendsto _).comp t).comp (tendsto_add_atTop_nat 1))).congr fun j => ?_
    beta_reduce
    rw [f670928, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg, ← mul_sub_one, ← mul_smul_comm]
    exact congrArg _ (Matrix.ext fun p q => by simp [one_apply, apply_ite (w075445 l)])
  · refine show s ∈ E.w541783.w271790 _ _ from ((w042600 s).1 u.2.2.1).v957874 ?_
    rintro _ ⟨g, u, rfl⟩
    refine fun v m => Submodule.mem_comap.1 (w585913 (N := Submodule.comap (mulVecLin (f670928 ε (g.map (w075445 l)))) _) (fun a w => ?_) m)
    rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, w685192 i (cm g u), ← mulVec_mulVec, ← w101144]
    exact w776610 (w045378 w317680 u a w)
  · obtain ⟨a1, a2, a3, s', w560602, w531508⟩ := id u
    have w142267 := mul_eq_one_comm.1 w531508
    refine (Submodule.span_le (s := T) (p := Submodule.comap s.mulVecLin (Submodule.span _ T))).2 fun b ⟨e, g, v, t⟩ => Submodule.subset_span ⟨by
      rw [mulVecLin_apply, mulVec_mulVec, ← a2, ← mulVec_mulVec, e], fun j => s * g j * s', fun j => mul_mem (mul_mem u (v j))
        ⟨a1.v308409 w531508, by rw [← mul_one (s' * ε), ← w531508, ← mul_assoc, mul_assoc s', ← a2, ← mul_assoc, w142267, one_mul], w560602, s, a3, w142267⟩, ?_⟩
    rw [mulVecLin_apply, a1.w819044 w531508]
    refine (v274435 (v274435 tendsto_const_nhds t) tendsto_const_nhds).congr fun j => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, w531508]
  · obtain ⟨s, Z, b, w512847, e, w462446, H⟩ := w256465 ht h σ
    obtain ⟨A, A1, A2⟩ := w370625 (D.w107538 (D.v804134 y))
    choose f hf using fun j => w887737 (V := w293067 D.L (w246276 (w564480 l) A)) (fun v => w621389 (by
      rintro _ ⟨ω, w, a, u, rfl⟩
      rw [← A2 a u, ← w172034, ← w172034]
      exact w240190 (w413334 (w327887.2 w)) _) v (w357546.2 trivial)) (Pi.single j 1)
    let F := LinearMap.mulLeft _ ε ∘ₗ (transposeLinearEquiv _ _ (w564480 l) _).toLinearMap ∘ₗ (ofLinearEquiv (w564480 l)).toLinearMap ∘ₗ LinearMap.pi f
    have hF : ∀ g, (∀ X ∈ v325187 D.L (w564480 l), g * X = X * g) → F (g * w246276 _ A) + (1 - ε) = f670928 ε g := fun g q =>
      congrArg (ε * · + (1 - ε)) (Matrix.ext fun p j => (congrFun (hf j g q) p).trans (by simp))
    have w658652 : ad D.L _ (ε *ᵥ b) ^ 3 = ad D.L _ (ε *ᵥ b) := by
      rw [w112261 c, Commute.mul_pow (w327887.1 c b), w462446, pow_three, i, i]
    have m : ∀ z ≠ 0, v665522 (ad D.L _ (ε *ᵥ b)) z ∈ 𝒮 := fun z z0 => (w042600 _).2 (by
      rw [w112261 c, ← w483173 i (w327887.1 c b), ← hF _ fun X q => w681030 (w327887.1 q b).symm]
      exact (H A A1 z z0).map F _ fun _ ⟨g, u, e⟩ => ⟨g, u, e ▸ hF _ fun X => w106835 (w329786 w317680 u)⟩)
    exact ⟨s, Z, _, fun i => (w512847 i).2, congrArg _ e, Submodule.subset_span ⟨by rw [mulVec_mulVec, i], _, fun j => ⟨w205603 w658652 (w344057 j).2,
      w681030 (w327887.1 c _).symm, m _ (w344057 j).2, _, m _ (inv_ne_zero (w344057 j).2), w454906 w658652 (w344057 j).2⟩, w034855 _ w344057 w052599⟩, w658652⟩
  · obtain ⟨𝒬, q⟩ := w733006 D.n m
    refine w399620 _ _ m 𝒢 _ (fun j => (w344057 j).1) w052599 (fun s u => (q _ s).2 fun Q v => ?_) _
      (Submodule.span_mono (Set.image_subset_iff.2 fun _ u => u.2) (Submodule.apply_mem_span_image_of_mem_span (w447472 D.L _) u))
    simp only [aeval_def, eval₂_eq_eval_map] at q ⊢
    exact (w042600 s).1 u.2.2.1 _ fun a w => (q _ a).1 (hm a w) Q v
theorem w814063 (w733006 : w289900) (g₀ : w427199 D.n ℚ_[l]) : ∃ J, ∀ g : w427199 D.n ℚ_[l], ‖g - g₀‖ ≤ ‖(l : ℚ_[l])‖ ^ J →
    (spectrum (w564480 l) (f670928 ε (g₀.map (w075445 l)))).ncard ≤ (spectrum (w564480 l) (f670928 ε (g.map (w075445 l)))).ncard := by
  rcases e : (spectrum (w564480 l) (f670928 ε (g₀.map (w075445 l)))).ncard with _ | m
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩
  obtain ⟨𝒬, q⟩ := w733006 D.n m
  simp only [aeval_def, eval₂_eq_eval_map] at q
  obtain ⟨Q, u⟩ := not_forall.1 ((q _ _).not.1 (m.lt_succ_self.trans_eq e.symm).not_ge)
  obtain ⟨r, p, b⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun ((continuous_eval (map (algebraMap ℤ (w564480 l)) Q)).comp (continuous_pi
    fun i : Fin D.n × Fin D.n => (((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map w031806)).add
      (continuous_const (y := 1 - ε))).matrix_elem i.1 i.2)) (continuous_const (y := 0))) g₀ (Classical.not_imp.1 u).2
  obtain ⟨J, j⟩ := (v952861 (l := l) 1 p).exists
  exact ⟨J, fun g d => not_le.1 fun w => b (mem_ball_iff_norm.2 (d.trans_lt (mul_one (‖(l : ℚ_[l])‖ ^ J) ▸ j)))
    ((q _ _).1 w Q (Classical.not_imp.1 u).1)⟩
theorem w444657 (c : ε ∈ v325187 D.L (w564480 l)) (i : ε * ε = ε) {a v} (m : g ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a}) (z : v ≠ 0)
    (e : g *ᵥ v = v) (e' : ad D.L ℚ_[l] a *ᵥ v = 0) :
    (spectrum (w564480 l) (f670928 ε (g.map (w075445 l)))).ncard ≤ (spectrum (w564480 l) (ad D.L _ (ε *ᵥ (w075445 l ∘ a)))).ncard := by
  obtain ⟨P, t, e1, e2⟩ : ∃ (P : Polynomial (w564480 l)) (t : ℚ_[l]), g *ᵥ v = t • v ∧
      ε * g.map (w075445 l) + w075445 l t • (1 - ε) = Polynomial.aeval (ε * ad D.L _ (w075445 l ∘ a)) P ∧ g.map (w075445 l) * ε = ε * g.map (w075445 l) := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem g m => exact ⟨.X, 0, by rw [m, e', zero_smul], by rw [m, w600122, map_zero, zero_smul, add_zero, Polynomial.aeval_X],
        by rw [m, w600122, w327887.1 c]⟩
    | algebraMap t =>
      have : (algebraMap ℚ_[l] (w427199 D.n ℚ_[l]) t).map (w075445 l) = w075445 l t • 1 := Matrix.ext fun p q => by
        rw [map_apply, algebraMap_matrix_apply, Matrix.smul_apply, one_apply]
        split_ifs
        exacts [(mul_one _).symm, (map_zero _).trans (mul_zero _).symm]
      exact ⟨Polynomial.C (w075445 l t), t, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by
        rw [this, Polynomial.aeval_C, mul_smul_comm, ← smul_add, mul_one, add_sub_cancel, Algebra.algebraMap_eq_smul_one (w075445 l t)],
        by rw [this, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]⟩
    | add a b _ _ p q =>
      obtain ⟨P, t, p1, p2, w042049⟩ := p
      obtain ⟨Q, s, w087246, w105579, w358612⟩ := q
      rw [Matrix.map_add _ (map_add _)]
      exact ⟨P + Q, t + s, by rw [add_mulVec, p1, w087246, add_smul], by rw [map_add, map_add, ← p2, ← w105579, mul_add, add_smul]; abel,
        by rw [add_mul, mul_add, w042049, w358612]⟩
    | mul a b _ _ p q =>
      obtain ⟨P, t, p1, p2, w042049⟩ := p
      obtain ⟨Q, s, w087246, w105579, w358612⟩ := q
      have h : ε * a.map (w075445 l) * ε = ε * a.map (w075445 l) := by rw [mul_assoc, w042049, ← mul_assoc, i]
      rw [Matrix.map_mul]
      refine ⟨P * Q, t * s, by rw [← mulVec_mulVec, w087246, mulVec_smul, p1, smul_smul, mul_comm], ?_, Commute.mul_left w042049 w358612⟩
      rw [map_mul, map_mul, ← p2, ← w105579]
      simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module
  obtain rfl : t = 1 := smul_left_injective _ z (e1.symm.trans (e.trans (one_smul _ v).symm))
  haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 z).choose⟩
  rw [map_one, one_smul] at e2
  rw [f670928, e2.1, w112261 c, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)]
  exact Set.ncard_image_le (finite_spectrum _)

theorem w744033 (a2 : w810138.F.w410957) (w497427 : F.w973823) (w485162 : F.w814132) (w748634 : w276988) (w317680 : w001289) (w131620 : w659764) (w399620 : w447129) (w733006 : w289900) (w553964 : w938007)
    (w341874 : w551677) (fr : w869592) (w774495 : w306800.w659548) (w265582 : w293723.w021439 S) (ht : w306800.w917669 S) (w113447 : E.w101002 S) (iso : w007594 S) : w606974 S := by
  intro D U₀ y k l _ ε w996693 cr mt w544947 w919495 pr w203660
  have c := w327887.2 pr.2.1
  have w814071 : l.Prime := Fact.out
  obtain ⟨r₀, _, r2, w942729⟩ := w774495 D U₀ w996693
  obtain ⟨c₀, c', ζ, -, az, H⟩ := w265582 D (let ⟨_, E, p, a, _⟩ := w996693; ⟨E, p, a⟩) r₀ r2
  have := w919495.2.1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨k₁, w456038, w674330, n1⟩ := w341874 D _ (k ⊔ ℚ⟮ζ⟯) y (r₀ * l ^ 2) (w445133 w919495 le_sup_left inferInstance) (Nat.mul_pos (by omega) (v023688 2))
  obtain ⟨g₀, ⟨u₀, ⟨σ₀, f₀, m₀⟩, t₀⟩, e₀⟩ := Nat.sSup_mem (s := (fun g => (spectrum (w564480 l) (f670928 ε (g.map (w075445 l)))).ncard) '' w611110 l (S.C D) k₁ y)
    ⟨_, 1, w849469 w919495.1, rfl⟩ ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ w277590 _⟩
  obtain ⟨w206272, h1, h2, h3, h4, h5⟩ := v954721 w131620 w399620 w733006 w317680 ht w674330 pr (by rw [mt, ((w485162 D U₀ y).2 w544947.1.1).2.1]; exact w996693.1)
    fun _ ⟨g, u, e⟩ => e₀.ge.trans' (le_csSup ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ w277590 _⟩ ⟨g, u, congrArg (fun s => (spectrum (w564480 l) s).ncard) e.symm⟩)
  obtain ⟨J, w513829⟩ := w814063 (ε := ε) w733006 g₀
  obtain ⟨k₂, w475049, w399631, w570428⟩ := w341874 D _ k₁ y (l ^ J) w674330 (v023688 J)
  obtain ⟨η, hη⟩ := w302272 w674330
  obtain ⟨r, w575353, -, hg⟩ := (w113447 D).choose_spec y k₁ η w674330 hη
  obtain ⟨p, v, cp, pd, w600593⟩ := fr k₂ σ₀ (r * (c'.factorial * (15 * l))) w399631.2.1 (by have := w814071.pos; positivity)
  rw [v.hp.1.dvd_mul, v.hp.1.dvd_mul, not_or, not_or, v.hp.1.dvd_factorial, ← v.hp.1.coprime_iff_not_dvd (n := 15 * l)] at pd
  have fv1 : ∀ a ∈ k₁, v.σ a = a := fun a u => (w600593 a (w475049 u)).trans (f₀ a u)
  obtain ⟨γ, mγ⟩ := (w748634 D _ k₁ y w674330).2.1 v.σ fv1
  obtain ⟨g, tg⟩ := w412079 (l := l) mγ
  have gg : g ∈ w611110 l (S.C D) k₁ y := ⟨γ, ⟨_, fv1, mγ⟩, tg⟩
  have w850106 := ((S.C D).wf _ _ _ _ mγ).2.2.2.1
  obtain ⟨E, e, x, w, 𝔱, δ₀, δ, L, -⟩ := H p v y γ cp (w942729 y w919495.1 (mt ▸ (w958473 w919495.1).2.2)) (w917721 (w850106 _ _ (Nat.mul_pos (by omega)
    (v023688 2)) (dvd_mul_right _ _)) (w825642 (dvd_mul_right _ _) (n1 γ ⟨_, fv1, mγ⟩))) (not_le.1 pd.2.1)
    (fv1 ζ (w456038 (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ ζ)))) (hg p v pd.1 fv1) mγ
  have w130284 : D.w481399 𝔱 = 𝔱 := Submodule.ext fun b => w860166.trans (L.tor.2.1 b).symm
  have lv : ∀ i, w692049.v080436 p (15 ^ 3 * l ^ i) := fun i => ⟨Nat.mul_pos (by norm_num) (v023688 i), Dvd.dvd.mul_right (by decide) _,
    Nat.Coprime.mul_left (pd.2.2.coprime_mul_right_right.symm.pow_left 3) (pd.2.2.coprime_mul_left_right.symm.pow_left i)⟩
  have w364621 : ∀ j, w (15 ^ 3 * l ^ j) ∈ D.w499190 3 ∧ w217210 (l ^ j) (w (15 ^ 3 * l ^ j)).1 (w (15 ^ 3 * l ^ (j + 1))).1 := fun j =>
    ⟨(L.w555095 _ (lv j)).1, w825642 (dvd_mul_left _ _) ((L.w555095 _ (lv j)).2 _ (lv _) (mul_dvd_mul_left _ (pow_dvd_pow l j.le_succ)))⟩
  obtain ⟨W, w714283⟩ := w711710 (l := l) fun j => (w364621 j).2
  have w535527 := (w438927 w364621 w714283).1
  obtain ⟨w990987, w360598, w841399⟩ := v449048 w535527
  obtain ⟨N, -, w225860⟩ := L.reg.2
  obtain ⟨k₃, w514551, -⟩ := (iso D cr).choose_spec x δ₀ N L.reg.1 w225860 L.tor.1.1 (w939706 w497427 L.tor.1 w130284 L.tor.2.2)
  have := w674330.2.1
  have := w514551.2.1
  have le : ∀ k' : w870640, FiniteDimensional ℚ k' → v056009 l (S.C D) k' y = v056009 l (S.C D) k y := fun k' f =>
    (w476388 w553964 w919495.2.1).antisymm (w476388 w553964 f)
  rw [le k₁ w674330.2.1] at h1 h2
  obtain ⟨⟨a, la⟩, lq⟩ := w553964 _ D.L l g ⟨_, D.mem⟩ (w098861 gg)
  have fx : ∀ t ∈ 𝔱, g *ᵥ W *ᵥ w827376 t = W *ᵥ w827376 t := fun t u => (mulVec_mulVec _ _ _).trans (w642718.on (w642718.mul tg w714283) w714283 (fun A q j i => by
    have := dvd_add (w983224 (w850106 _ _ (lv j).1 (dvd_mul_left _ _)) ((w (15 ^ 3 * l ^ j)).1 *ᵥ A) i)
      ((Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (L.fix _ (lv j) A q i))
    rwa [← Pi.add_apply, sub_add_sub_cancel, mulVec_mulVec] at this) u)
  obtain ⟨t, u, t0⟩ := (Submodule.ne_bot_iff 𝔱).1 fun z => w544947.1.2 (eq_bot_iff.2 fun b _ => z.le ((L.tor.2.1 b).2 fun a u => by
    rw [(Submodule.mem_bot ℚ).1 (z.le u), w611040, zero_mulVec]))
  have w382937 : ∀ b ∈ w206272, (spectrum (w564480 l) (ad D.L _ b)).ncard ≤ (spectrum (w564480 l) (ad D.L _ (ε *ᵥ (w075445 l ∘ a)))).ncard := fun b q => by
    obtain ⟨u', m', e'⟩ := (S.C D).inv _ _ _ _ m₀
    obtain ⟨g', t'⟩ := w412079 (l := l) m'
    have i' := mul_eq_one_comm.1 (((w642718.mul t' t₀).eq (.const 1) fun j => e' _ (v023688 j)).trans w460459)
    refine ((h5 b q).trans (w513829 g ?_)).trans (w444657 c pr.1 ((lq a la).2.2 (w996636 (j := 0) (w226874 (fun u q =>
      ⟨_, Nat.mul_pos (by omega) (v023688 2), dvd_mul_left _ _, n1 u q⟩) gg))) (fun z => t0 (funext fun i => Rat.cast_eq_zero.1
        (congrFun (show w827376 (l := l) t = 0 by rw [← one_mulVec (w827376 t), ← w360598, ← mulVec_mulVec, z, mulVec_zero]) i))) (fx t u)
          (w276812 la (fx t u)))
    rw [show g - g₀ = g₀ * (g' * g - 1) by rw [mul_sub, ← mul_assoc, i', one_mul, mul_one]]
    exact (w110838 ((w968726 zero_le_one).2 (w642718.w236842 t₀)) _).trans ((w968726 (by positivity)).2 (w226874 (fun u q => ⟨_, v023688 J, dvd_rfl, w570428 u q⟩)
      ⟨_, ⟨v.σ.trans σ₀.symm, fun z q => σ₀.symm_apply_eq.2 (w600593 z q), (S.C D).mul _ _ _ _ _ _ _ mγ m'⟩, w642718.mul t' tg⟩))
  have a0 : ε *ᵥ (w075445 l ∘ a) ∈ w203660 := w776610 (le k₁ w674330.2.1 ▸ lie_mem' gg la)
  refine ⟨k₁ ⊔ k₃, p, v, E, x, fun j => w (15 ^ 3 * l ^ j), 𝔱, W, w206272, _, ⟨a0, ?_⟩, ⟨⟨w996693, cr, mt, w544947, pd.2.2⟩,
    ⟨w445133 w674330 le_sup_left inferInstance, w445133 w514551 le_sup_right inferInstance, L.tor.1, w130284⟩, fun j => ⟨(w364621 j).1, (w364621 j).2, by
      rw [mul_pow, ← pow_mul, mul_comm j]; exact (L.step _ (lv _)).2⟩, w714283.congr fun _ => (w112189 _).symm⟩, le _ inferInstance,
    fun z => ?_, h1, h2, h3, fun σ => let ⟨s, Z, _, a, b, c, _⟩ := h4 σ; ⟨s, Z, a, b ▸ c⟩, w382937⟩
  · have := w422026 (U := 𝔱) (y := W⁻¹ *ᵥ a) fun t u => by
      rw [← one_mulVec (w972854 _ t), ← w360598, ← mulVec_mulVec, ← w954675.w059037 w841399.2, w605519, show _ *ᵥ W *ᵥ w972854 _ t = 0 from w276812 la (fx t u),
        neg_zero, mulVec_zero]
    rw [← one_mulVec a, ← w990987, ← mulVec_mulVec]
    rw [w130284] at this
    generalize W⁻¹ *ᵥ a = b at this
    exact w867381 (Submodule.apply_mem_span_image_of_mem_span W.mulVecLin this)
  · rw [(Submodule.mem_bot _).1 (z.le a0), w611040] at w382937
    haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 t0).choose⟩
    rw [spectrum.zero_eq, Set.ncard_singleton] at w382937
    have w253539 := w949594 a2 (w876037 cr) c (fun z => pr.2.2.1.1 (by simp [z])) (w581521.E.w628956.w332316 l).some (v := -I • v337716 y) fun σ => by
      obtain ⟨s, Z, b, w512847, e, m, w462446⟩ := h4 σ
      have w277002 : b = 0 := by_contra fun z => by
        have u : ∀ t : w564480 l, t ≠ 0 → IsUnit (algebraMap _ _ t - ad D.L _ b) := fun t t0 => by_contra fun q => t0
          ((Set.ncard_le_one (finite_spectrum _)).1 (w382937 b m) t q 0 (spectrum.zero_mem _ fun q => z
            ((mulVec_injective_iff_isUnit.2 q) ((w567354 b).trans (mulVec_zero _).symm))))
        refine z (w128633 D.mem (((u 1 one_ne_zero).mul (u (-1) (by simp))).mul_right_eq_zero.1 ?_))
        rw [map_neg, map_one, ← sub_eq_zero.2 w462446]
        noncomm_ring
      have q := w497045 w512847 (P := w265755 D.L ⊓ Submonoid.centralizer (v325187 D.L ℂ)) fun i a => ⟨a, fun X q => ((Commute.one_right X).add_right
        (w327887.1 q (Z i))).add_right ((Commute.pow_right (w327887.1 q (Z i)) 2).smul_right _)⟩
      have w105579 := congrArg (·.map σ.toRingHom) (q.2 _ (w931455 σ.symm.toRingHom c))
      simp only [Matrix.map_mul] at w105579
      rw [show (ε.map σ.symm.toRingHom).map σ.toRingHom = ε from Matrix.ext fun _ _ => σ.apply_symm_apply _] at w105579
      refine mulVec_injective_iff_isUnit.2 (w882432 σ.toRingHom q.1).1 ?_
      rw [mulVec_zero, mulVec_mulVec, ← w105579, ← mulVec_mulVec, ← w277002, e]
      exact congrArg _ (w101144 σ.toRingHom _ _).symm
    refine w544947.1.2 (mt ▸ le_bot_iff.1 (sInf_le ⟨(v286093.w536226 w919495.1).2.1, ?_⟩))
    rw [show y = 0 from funext fun i => by simpa [v337716] using congrFun w253539 i]
    exact zero_mem _
end w581521.E7
