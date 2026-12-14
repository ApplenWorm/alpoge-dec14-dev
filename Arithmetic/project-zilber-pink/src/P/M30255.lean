import P.M85863
import P.M23541
import P.M41786

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix Complex w581521.w380013 w581521.L Filter Topology
open NormedSpace (exp)
variable {D : w063846} {x y : w295602 D.n ℝ} {U : w508236 D.n} {t : w295602 D.n ℤ} {a b : w295602 D.n ℂ}

def w259781 (U : w508236 D.n) (t : w295602 D.n ℤ) (y : w295602 D.n ℝ) : Submodule ℂ (w295602 D.n ℂ) :=
  LinearMap.ker (ad D.L ℂ (v337716 (w729349 (w684624 t)))).mulVecLin ⊓
  ⨅ x ∈ D.v460018 U y, (v015092 U).comap (D.pm x).mulVecLin
theorem w270711 : a ∈ w259781 U t y ↔ ad D.L ℂ (v337716 (w729349 (w684624 t))) *ᵥ a = 0 ∧ ∀ x ∈ D.v460018 U y, D.pm x *ᵥ a ∈ v015092 U := by simp [w259781]
theorem w472515 : a ∈ w259781 U t y ↔ a ∈ w341874 D U t y := by
  rw [w270711, show v337716 (w729349 (w684624 t)) = fun i => (t i : ℂ) from funext fun i => by simp [v337716, w729349, w684624], w341874, w156161, Set.mem_setOf]
theorem w021289 (h : x ∈ w398963 U) : v337716 x ∈ v015092 U := w156161.le (Submodule.subset_span ⟨x, h, rfl⟩)
theorem w121806 {M : Type} [AddCommGroup M] [Module ℂ M] (f : w295602 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M} (h : ∀ u ∈ w398963 U, f (v337716 u) ∈ W)
    (m : a ∈ v015092 U) : f a ∈ W := (w156161.ge.trans (Submodule.span_le.2 (Set.image_subset_iff.2 h) : _ ≤ W.comap f)) m
theorem w683568 (o : D.w496948 U y) : ∃ π : w427199 D.n ℝ, π * π = π ∧ (∀ v, π.map ofReal *ᵥ v = 0 ↔ v ∈ v015092 U) ∧ (∀ w, π *ᵥ w = 0 ↔ w ∈ w398963 U) ∧
    ∀ u ∈ w398963 U, Commute π (ad D.L ℝ u) := by
  obtain ⟨N, v, p⟩ := w689488 o
  have P : H.w243065.w071842 D (w398963 U) N _ := ⟨w234091.w006108.v527400 p, fun a _ m => w234091.w006108.v638756 p a m, w585499 o⟩
  have w314287 := (w234091.w006108.v918797 p).ne'
  generalize w810138.w163463 v = e at P
  have k : ∀ w, (1 - (N : ℝ)⁻¹ • e) *ᵥ w = 0 ↔ w ∈ w398963 U := fun w => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun q => q ▸ Submodule.smul_mem _ _ (P.mem w), fun m => by rw [P.v062926 m, inv_smul_smul₀ w314287]⟩
  refine ⟨_, by rw [mul_sub, mul_one, mul_smul_comm, (ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, (k _).2 (P.mem w), zero_mulVec] : _ * e = 0), smul_zero, sub_zero], fun v => ⟨fun q => ?_,
      w121806 (mulVecLin _) (W := ⊥) fun u m => (w801708 _ u).symm.trans (by rw [(k u).2 m]; rfl)⟩, k, fun u m =>
    (Commute.one_left _).sub_left ((P.v888293 (w383338 o.2.1 u m)).smul_left _)⟩
  rw [v783488.w851393.w995578 v, mulVec_add, mulVec_smul, ← w801708, ← w801708] at q
  rw [v783488.w851393.w995578 v]
  exact add_mem (w021289 ((k _).1 ((v783488.w851393.w419120 _ _).symm.trans (by rw [q, map_zero])))) (Submodule.smul_mem _ _
    (w021289 ((k _).1 ((v783488.w851393.w168872 _ _).symm.trans (by rw [q, map_zero])))))
open scoped Matrix.Norms.Operator in
theorem w233879 (G : v893965 D U t y) (h : a ∈ v015092 U) (k : b ∈ w259781 U t y) : ad D.L ℂ a *ᵥ b ∈ w259781 U t y := by
  refine w121806 ((mulVecBilin ℂ ℂ).flip b ∘ₗ w447472 D.L ℂ) (fun u m => ?_) h
  obtain ⟨l, hl⟩ := (w447472 D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun z e => w015397 fun w => by
    rw [w891079, show ad D.L ℂ z = 0 from e, mul_zero, trace_zero])
  replace hl : ∀ z, l (ad D.L ℂ z) = z := LinearMap.congr_fun hl
  obtain ⟨π, -, p, -⟩ := w683568 (w115923 G.1)
  refine w270711.2 ⟨(v511422 _ _ b).trans (by
    rw [(w270711.1 (w472515.2 (w688303 G (w021289 m)))).1, (w270711.1 k).1, w611040]; simp), fun x n => ?_⟩
  have := H.w314652.w833574 (((π.map ofReal * D.pm x).mulVecLin ∘ₗ l).restrictScalars ℝ) (ad D.L ℂ (v337716 u)) (ad D.L ℂ b) fun s => by
    have e : s • ad D.L ℂ (v337716 u) = (ad D.L ℝ (s • u)).map ofReal := by
      rw [← w108612, show v337716 (s • u) = (s : ℂ) • v337716 u from funext fun _ => ofReal_mul _ _, w758509, coe_smul]
    have c : ∀ A : w427199 D.n ℝ, exp (A.map ofReal) = (exp A).map ofReal := fun A => (NormedSpace.map_exp (ofRealHom.mapMatrix : w427199 D.n ℝ →+* w427199 D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) A).symm
    have i := w755093 (ad D.L ℂ (v337716 (s • u)))
    have i' := mul_eq_one_comm.1 i
    have g := w206903 (L := D.L) (v337716 (s • u))
    have st := w383338 G.1.2.1 _ ((w398963 U).smul_mem s m)
    have q := (w270711.1 k).2 _ ⟨w421469 (s • u) n.1, sub_mem (w039010 st x (sub_add_cancel x y ▸ add_mem n.2 G.1.2.2)) G.1.2.2⟩
    rw [w992889, w801708, ← c, ← w108612, g.v926915 i, w593613 i',
      ← w992889] at q
    replace q := w121806 (exp (-ad D.L ℂ (v337716 (s • u)))).mulVecLin (fun w r => by
      rw [mulVecLin_apply, ← w846479, show -v337716 (s • u) = v337716 (-(s • u)) from funext fun _ => (ofReal_neg _).symm, w108612, c,
        ← w801708]
      exact w021289 (w039010 (w383338 G.1.2.1 _ (neg_mem ((w398963 U).smul_mem s m))) w r)) q
    rw [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, ← mul_assoc, i', one_mul, ← p, mulVec_mulVec, ← mul_assoc,
      ← mulVec_mulVec] at q
    rw [smul_neg, e, ← w108612]
    exact (congrArg (fun M => _ *ᵥ l M) ((g.v308409 i).w819044 i' b).symm).trans ((congrArg _ (hl _)).trans q)
  rw [← w343292] at this
  replace this := (congrArg ((π.map ofReal * D.pm x) *ᵥ ·) (hl _)).symm.trans this
  rwa [← mulVec_mulVec, p, w605519, mulVec_neg, neg_mem_iff] at this
theorem w228163 (G : v893965 D U t y) (h : a ∈ w259781 U t y) (k : b ∈ w259781 U t y) : ad D.L ℂ a *ᵥ b ∈ w259781 U t y := by
  refine w270711.2 ⟨(v511422 _ _ b).trans (by rw [(w270711.1 h).1, (w270711.1 k).1, w611040]; simp), fun x n => ?_⟩
  have h1 := (w270711.1 h).2 x n
  have w456038 := (w270711.1 k).2 x n
  have z : ∀ a, v926915 D.L (v337716 x) *ᵥ v926915 D.L (v337716 x) *ᵥ (a - D.pm x *ᵥ a) = -(v926915 D.L (v337716 x) *ᵥ (a - D.pm x *ᵥ a)) := fun a => by
    have c : ∀ v, v926915 D.L (v337716 x) *ᵥ v926915 D.L (v337716 x) *ᵥ v926915 D.L (v337716 x) *ᵥ v = v926915 D.L (v337716 x) *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, (w906345 (connectedComponentIn_subset _ _ n.1) : v692636 D.L (v337716 x))]
    simp only [w992889, w415392, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_add, c, smul_mulVec, add_mulVec]
    module
  have d : ∀ a b, v926915 D.L (v337716 x) *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (v926915 D.L (v337716 x) *ᵥ a) *ᵥ b + ad D.L ℂ a *ᵥ v926915 D.L (v337716 x) *ᵥ b :=
    fun a b => by rw [w661537, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
  have w := add_mem ((w270711.1 (w233879 G h1 k)).2 x n) (neg_mem ((w270711.1 (w233879 G w456038 (sub_mem h (w472515.2 (w688303 G h1))))).2 x n))
  have w276667 := z a
  have w965372 := z b
  rw [← mulVec_neg, ← w605519] at w
  rw [← add_sub_cancel (D.pm x *ᵥ a) a, w512220, add_mulVec, mulVec_add, ← congrArg (ad D.L ℂ (a - _) *ᵥ ·)
    (add_sub_cancel (D.pm x *ᵥ b) b), mulVec_add, mulVec_add, ← add_assoc]
  generalize a - D.pm x *ᵥ a = f, b - D.pm x *ᵥ b = f' at w276667 w965372 w ⊢
  have c := congrArg (· *ᵥ ad D.L ℂ f *ᵥ f') (w906345 (connectedComponentIn_subset _ _ n.1) : v692636 D.L (v337716 x))
  simp only [← mulVec_mulVec, d, mulVec_add, w276667, w965372, w846479, neg_mulVec, mulVec_neg] at c
  rwa [show D.pm x *ᵥ ad D.L ℂ f *ᵥ f' = 0 by
    simp only [w992889, w415392, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_add, w276667, w965372, w846479, neg_mulVec, mulVec_neg]
    linear_combination (norm := module) (-6⁻¹ : ℂ) • c, add_zero]
theorem w980181 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (f : V →ₗ[ℝ] w427199 n ℝ)
    (A : w427199 n ℝ) : AnalyticOnNhd ℝ (fun v => (f v + A).det) Set.univ := fun v _ => v783488.w690583.w841018.det fun i j =>
  (v783488.w690583.v957874 (entryLinearMap ℝ ℝ i j ∘ₗ f) v).add analyticAt_const
theorem w228754 {n : ℕ} {R : Type} [Field R] {π A : w427199 n R} (i : π * π = π) (c : Commute π A) :
    (A * π + (1 - π)).det ≠ 0 ↔ ∀ z, A *ᵥ z = 0 → π *ᵥ z = 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h z e => by_contra fun n => h ⟨_, n, by
    rw [mulVec_mulVec, add_mul, mul_assoc, sub_mul, i, one_mul, sub_self, add_zero, ← c.eq, ← mulVec_mulVec, e, mulVec_zero]⟩,
    fun h ⟨z, n, e⟩ => n ?_⟩
  have k := congrArg (π *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, mul_one, i, sub_self, add_zero, ← mul_assoc, c.eq, mulVec_zero] at k
  rw [mul_assoc, i] at k
  rwa [add_mulVec, k, zero_add, sub_mulVec, one_mulVec, ← i, ← mulVec_mulVec, h _ ((mulVec_mulVec _ _ _).trans k),
    sub_zero] at e
open scoped Matrix.Norms.Operator in
theorem w777069 {V : Submodule ℝ (w295602 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ v ∈ V, ∃ k ∈ V, ad D.L ℝ y *ᵥ k = 0 ∧ t.1 = exp (ad D.L ℝ v) *ᵥ k := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := w775315 (w447472 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← w945512, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, w605519 (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  simp only [map_zero, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, w611040,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine .of_forall fun v => ?_
  have k := add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))
  exact ⟨_, s y m v v.2, _, k, by
    rw [mulVec_add, mulVec_add, w567354, zero_add]
    exact (congrArg _ (w769347 (x := ad D.L ℝ y *ᵥ v) h ⟨_, rfl⟩)).trans (add_neg_cancel _),
    congrArg Subtype.val (hπ _ (w039010 (s _ (s y m v v.2)) _ k))⟩
theorem w565990 (V : Submodule ℝ (w295602 D.n ℝ)) {π : w427199 D.n ℝ} (i : π * π = π) (c : ∀ u ∈ V, Commute π (ad D.L ℝ u)) {a : V}
    (h : ∀ z, ad D.L ℝ a *ᵥ z = 0 → π *ᵥ z = 0) : (∀ᶠ v : V in 𝓝 a, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0) ∧
      ∀ b, ∃ᶠ v : V in 𝓝 b, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0 := by
  have w464246 : AnalyticOnNhd ℝ (fun v : V => (ad D.L ℝ v * π + (1 - π)).det) Set.univ :=
    w980181 (LinearMap.mulRight ℝ π ∘ₗ w447472 D.L ℝ ∘ₗ V.subtype) (1 - π)
  simp only [← fun v : V => w228754 i (c v v.2)] at h ⊢
  exact ⟨w464246.continuous.continuousAt.eventually_ne h, fun b => not_eventually.1 fun e =>
    h (congrFun (w464246.eq_of_eventuallyEq analyticOnNhd_const e) a)⟩
theorem v392561 (G : v893965 D U t y) : ∃ b ∈ w398963 U, ad D.L ℝ y *ᵥ b = 0 ∧
    ∀ v, ad D.L ℂ (v337716 b) *ᵥ v = 0 → v ∈ v015092 U ∧ D.w046811 y *ᵥ v = 0 := by
  obtain ⟨π, i, -, p, c⟩ := w683568 (w115923 G.1)
  obtain ⟨⟨m, w592866, my⟩, -, -, -, a, a1, a2⟩ := G
  have s := w383338 w592866
  have w144888 : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ m).1
  obtain ⟨u, n, v, v1, k, w456038, w475049, e⟩ := (((w565990 _ i c (a := ⟨_, w663332 a1⟩) fun z e => (p z).2 (w156905.2
    (show (⊥ : w508236 D.n).comap (ad D.L ℚ a).mulVecLin ≤ U from a2) (w034229.2 (by
      rw [← w691207, e]; exact zero_mem _)))).2 _).and_eventually (w777069 m s my)).exists
  obtain ⟨⟨b, w747348, w583709⟩, n1, w570428⟩ := (((w565990 (w398963 U ⊓ LinearMap.ker (ad D.L ℝ y).mulVecLin) (π := -ad D.L ℝ y ^ 2) (by
    linear_combination (norm := noncomm_ring) w144888 * ad D.L ℝ y) (fun k e => (Commute.pow_left (sub_eq_zero.1
      ((w343292 y k).symm.trans ((congrArg _ e.2).trans w611040))) 2).neg_left) (a := ⟨y, my, w567354 y⟩) fun z q => by
        rw [neg_mulVec, pow_two, ← mulVec_mulVec, q, mulVec_zero, neg_zero]).2 _).and_eventually (w565990 (w398963 U ⊓ LinearMap.ker
          (ad D.L ℝ y).mulVecLin) i (fun k e => c k e.1) (a := ⟨k, w456038, w475049⟩) fun w q => by
    have := w039010 (s _ (neg_mem v1)) _ ((p _).1 (n (exp (ad D.L ℝ v) *ᵥ w) (by rw [e, ← (w206903 v).w059037, q, mulVec_zero])))
    rwa [mulVec_mulVec, w846479, mul_eq_one_comm.1 (w755093 _), one_mulVec, ← p] at this).1).exists
  have r : ∀ z, ad D.L ℝ b *ᵥ z = 0 → v337716 z ∈ v015092 U ⊓ LinearMap.ker (D.w046811 y).mulVecLin := fun z e =>
    ⟨w021289 ((p z).1 (w570428 z e)), (v783488.w851393.w362187 y z).trans (by
      rw [← neg_neg (ad D.L ℝ y), ← w144888, pow_succ', ← mul_neg, ← mulVec_mulVec, n1 z e, mulVec_zero]; rfl)⟩
  refine ⟨b, w747348, w583709, fun v q => ?_⟩
  rw [v783488.w851393.w995578 v, mulVec_add, mulVec_smul, v783488.w851393.w362187, v783488.w851393.w362187] at q
  have := add_mem (r _ ((v783488.w851393.w419120 _ _).symm.trans (by rw [q, map_zero]))) (Submodule.smul_mem _ I
    (r _ ((v783488.w851393.w168872 _ _).symm.trans (by rw [q, map_zero]))))
  rwa [← v783488.w851393.w995578 v] at this
theorem w378927 (G : v893965 D U t y) (h : a ∈ v015092 U) (k : ∀ u ∈ U, ad D.L ℂ (v337716 (w729349 u)) *ᵥ a = 0)
    (e : ad D.L ℂ (v337716 (w729349 (w684624 t))) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  have w353116 : ∀ (φ : ℂ →ₗ[ℚ] ℚ) u v, ad D.L ℂ (v337716 (w729349 u)) *ᵥ v = 0 → ad D.L ℚ u *ᵥ (φ ∘ v) = 0 := fun φ u v e => funext fun i => by
    have := congrArg φ (congrFun e i)
    rw [w108612, w691207] at this
    simpa [mulVec, dotProduct, w343542, ← Rat.smul_def] using this
  exact w121806 ((mulVecBilin ℂ ℂ).flip b ∘ₗ w447472 D.L ℂ) (U := U ⊓ D.w481399 U) (W := ⊥) (fun u m => w121806 (mulVecLin _)
    (U := LinearMap.ker (ad D.L ℚ (w684624 t)).mulVecLin) (W := ⊥) (fun w r => (v783488.w851393.w362187 u w).trans (by
      rw [show ad D.L ℝ u *ᵥ w = 0 from w359305 (W := ⊥) (fun x a z c => by
        rw [G.2.2.2.1 x a.1 (fun a' q => by rw [w605519, w860166.1 a.2 a' q, neg_zero]) z c]
        exact funext fun _ => Rat.cast_zero) u m w r]
      rfl)) (w101330.2 fun φ => w353116 φ _ b e)) (w101330.2 fun φ => ⟨w101330.1 h φ, w860166.2 fun u m => w353116 φ u a (k u m)⟩)
theorem w608328 (o : D.w496948 U y) (h : a ∈ v015092 U) (k : ∀ u ∈ U, v337716 (w729349 u) ⬝ᵥ w825663 D.L ℂ *ᵥ a = 0) : a = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => Rat.cast_eq_zero.1 (congrFun (w585499 o _
    (w663332 (w101330.1 h φ)) (w630102 fun u m => by
      have := congrArg φ (k u m)
      rw [dotProduct_mulVec, show v337716 (w729349 u) ᵥ* w825663 D.L ℂ = fun i => ((u ᵥ* w825663 D.L ℚ) i : ℂ) from funext fun i => by
        simp [v337716, w729349, w825663, vecMul, dotProduct]] at this
      rw [w198395, dotProduct_mulVec]
      simpa [dotProduct, ← Rat.smul_def] using this)) i)

end w581521.w438664.Q
