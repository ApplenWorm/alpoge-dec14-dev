import P.M58596
import P.M26085
import P.M45529

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.Ab
open Matrix Complex Filter Topology w581521.w964983 w581521.w964983.P
open w581521.v783488 (w122178)
open w810138 (w478944)
variable {D : w063846} {κ : Type}

theorem w064901 {n : Type} [Fintype n] [DecidableEq n] (A Z : Matrix n n ℂ) :
    ∑ i, (A.updateRow i ((A * Z) i)).det = A.det * Z.trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
  refine Eq.trans (b := (A * Z * adjugate A).trace) rfl ?_
  rw [trace_mul_comm, ← mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul]
theorem w995273 (lv : F.w249175) {M M' k : ℕ} (d : M ∣ M') {f : w295602 D.n ℝ → ℂ} (h : D.w387038 M k f) : D.w387038 M' k f :=
  ⟨h.1, fun γ i => h.2 γ (((lv D M).1 γ).2 ((((lv D M').1 γ).1 i).imp_right fun a p q =>
    (Int.natCast_dvd_natCast.2 d).trans (a p q)))⟩
theorem w186267 {M k k' : ℕ} {f f' : w295602 D.n ℝ → ℂ} (h : D.w387038 M k f) (h' : D.w387038 M k' f') : D.w387038 M (k + k') fun x => f x * f' x :=
  ⟨(w902096 D).mul_mem h.1 h'.1, fun γ i y hy => by simp only [h.2 γ i y hy, h'.2 γ i y hy]; ring⟩
theorem w400880 [Fintype κ] {M k : ℕ} {θ : w295602 D.n ℝ → κ → ℂ} (h : ∀ i, D.w387038 M k fun x => θ x i) (A : Matrix κ κ ℂ) (i : κ) :
    D.w387038 M k fun x => (A *ᵥ θ x) i :=
  ⟨w473002 Finset.univ fun j => (w902096 D).smul_mem (h j).1 (A i j), fun γ a y hy => by
    beta_reduce
    rw [show θ (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k • θ y from funext fun j => (h j).2 γ a y hy, mulVec_smul]; rfl⟩

def w731930 (α : w427199 D.n ℚ) (k : ℕ) (ϑ : κ → w295602 D.n ℝ → ℂ) (p : κ × κ) (x : w295602 D.n ℝ) : ℂ :=
  ϑ p.1 x * (ϑ p.2 (w343542 α *ᵥ x) / D.w825404 (α.map (Rat.cast : ℚ → ℂ)) x ^ k)

theorem v992182 (cn : w731612) (sl : SL) (c : w122178 D) {α : w427199 D.n ℚ} (h : D.v463352 D α) {y : w295602 D.n ℝ} (hy : y ∈ D.X)
    (e : w343542 α *ᵥ y = y) (k : ℕ) {ϑ : κ → w295602 D.n ℝ → ℂ} (o : ∀ i, D.w750543 (ϑ i)) {j : κ} (z : ϑ j y ≠ 0) (I : Fin (c.N + 1) → κ) :
    (v778588 c (ϑ ∘ I) y ≠ 0 → v778588 c (w731930 α k ϑ ∘ fun i => (I i, j)) y ≠ 0) ∧
      ∑ i, v778588 c (w731930 α k ϑ ∘ Function.update (fun i => (I i, j)) i (j, I i)) y =
        v778588 c (w731930 α k ϑ ∘ fun i => (I i, j)) y * (1 + (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace) := by
  obtain ⟨m1, w066881, -⟩ := c.bij.2 y hy
  obtain ⟨w271445, w464246, tr⟩ := (sl D α h).2 c y hy
  have d := fun f (a : D.w750543 f) => (((w733708 c).1 a).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt
  obtain ⟨μ, w293545⟩ : ∃ μ : (Fin c.N → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun v => 1 / D.w825404 (α.map (Rat.cast : ℚ → ℂ)) (c.pt v) ^ k) μ (c.cd y) :=
    ⟨_, d _ (w065635 (f := fun _ => 1) ((w902096 D).one_mem).1 (w006277 cn _).1 (fun x hx => ((sl D α h).2 c x hx).1) k)⟩
  have w277076 := w464246.differentiableAt.hasFDerivAt
  rw [← tr e]
  generalize fderiv ℂ (fun v => c.cd (w343542 α *ᵥ c.pt v)) (c.cd y) = T at w277076 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / D.w825404 (α.map (Rat.cast : ℚ → ℂ)) y ^ k := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ one_div_ne_zero (pow_ne_zero k w271445)
  obtain ⟨l, hl⟩ : ∃ l : κ → _, l = fun i => fderiv ℂ (fun v => ϑ i (c.pt v)) (c.cd y) := ⟨_, rfl⟩
  have v0 : ∀ p, w731930 α k ϑ p y = ϑ p.2 y * s * ϑ p.1 y := fun p => by rw [w731930, e, hs]; ring
  have v1 : ∀ p w, fderiv ℂ (fun v => w731930 α k ϑ p (c.pt v)) (c.cd y) w =
      ϑ p.2 y * s * l p.1 w + ϑ p.1 y * (ϑ p.2 y * μ w + s * l p.2 (T w)) := fun p w => by
    have a := (d _ (o p.1)).mul ((HasFDerivAt.comp (g := fun v => ϑ p.2 (c.pt v)) (g' := l p.2) (c.cd y)
      (by simp only [w066881, e, hl]; exact d _ (o p.2)) w277076).mul w293545)
    rw [(a.congr_of_eventuallyEq (f₁ := fun v => w731930 α k ϑ p (c.pt v)) ((c.op.1.eventually_mem m1).mono fun v w573381 => by
      simp only [w731930, Pi.mul_apply, Function.comp, (c.bij.2 (w343542 α *ᵥ c.pt v) (h.2.2.2 _ (c.bij.1 v w573381).1)).2.1,
        mul_one_div])).fderiv, hl, hs]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      Pi.mul_apply, Function.comp, w066881, e]
    ring
  constructor
  · have := v783488.w505966.w276288 (x := fun i => ϑ (I i) y) (x' := fun i => w731930 α k ϑ (I i, j) y) (l := fun i => l (I i))
      (l' := fun i => fderiv ℂ (fun v => w731930 α k ϑ (I i, j) (c.pt v)) (c.cd y)) (M := 1) (s := ϑ j y * s)
      (μ := fun w => ϑ j y * μ w + s * l j (T w)) (fun i => v0 _) fun i w => by rw [one_mulVec]; exact v1 _ w
    rw [det_one, mul_one, hl] at this
    exact fun a => this.trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero z s0)) a)
  · have := w064901 (v783488.w505966.v778588 (fun i => w731930 α k ϑ (I i, j) y)
      fun i => fderiv ℂ (fun v => w731930 α k ϑ (I i, j) (c.pt v)) (c.cd y)) (v783488.w505966.w683382 1 (fun q => (s * l j (Pi.single q 1) +
        ϑ j y * μ (Pi.single q 1) - (ϑ j y * μ (T (Pi.single q 1)) + s * l j (T (T (Pi.single q 1))))) / (ϑ j y * s))
          (LinearMap.toMatrix' T.toLinearMap))
    rw [v783488.w505966.w869811] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg det (Matrix.ext fun p q => ?_)) (this.trans ?_)
    · rcases eq_or_ne p i with rfl | a
      · rw [updateRow_self, of_apply, of_apply, Function.comp_apply, Function.update_self]
        refine Fin.cases ?_ (fun q => ?_) q
        · simp only [Fin.cons_zero, v0]; ring
        · simp only [Fin.cons_succ, v0, v1, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
          field_simp
          ring
      · rw [updateRow_ne a, of_apply, Function.comp_apply, Function.update_of_ne a]; rfl
    · exact congrArg₂ (· * ·) rfl ((Fin.sum_univ_succ _).trans (congrArg (1 + ·) (Finset.sum_congr rfl fun p _ =>
        (congrFun (mulVec_single_one (LinearMap.toMatrix' T.toLinearMap) p) p).symm.trans
          (congrFun (LinearMap.toMatrix'_mulVec _ _) p))))

theorem v833398 (cn : w731612) (w130284 : v783488.w832119) (lv : F.w249175) (m0 : v132643) (wz : w023450) (w732350 : w563233) (sl : SL) : w856818 :=
    fun D C σ α β y y' u a b w986238 w779527 m un => by
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, -, w338389⟩ := B.full
  have f1 : ∀ i, D.w387038 3 (k * 1) fun x => C.θ 3 x i := fun i =>
    (w338389 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
  obtain ⟨A, w160042, li⟩ := C.lin 3 σ y y' u three_pos dvd_rfl m
  obtain ⟨I, hI⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c y hy).2
  obtain ⟨I', hI'⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c y' hy').2
  obtain ⟨j, z⟩ := Function.ne_iff.1 (B.model.ne y hy)
  obtain ⟨M₁, p₁, s₁⟩ := (sl D α a).1 3 three_pos
  obtain ⟨M₂, p₂, s₂⟩ := (sl D β b).1 3 three_pos
  obtain ⟨M₃, p₃, s₃⟩ := un 3 three_pos
  let ϑ : _ ⊕ _ → w295602 D.n ℝ → ℂ := Sum.elim (fun i x => C.θ 3 x i) fun i x => (A⁻¹.map σ.symm *ᵥ C.θ 3 x) i
  let w769879 : _ ⊕ _ → w295602 D.n ℝ → ℂ := Sum.elim (fun i x => (A *ᵥ C.θ 3 x) i) fun i x => C.θ 3 x i
  have f2 : ∀ i, D.w387038 3 (k * 1) (ϑ i) ∧ D.w387038 3 (k * 1) (w769879 i) := Sum.rec (fun i => ⟨f1 i, w400880 f1 _ i⟩) fun i => ⟨w400880 f1 _ i, f1 i⟩
  have pa : ∀ x x', C.w202300 σ u 3 x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w769879 i x' = s * σ (ϑ i x) := fun x x' ⟨v, h1, h2⟩ => by
    obtain ⟨s, s0, e⟩ := (li x (C.wf _ _ _ _ h1).1).2 x' v h1 h2
    refine ⟨s, s0, Sum.rec (congrFun e) fun i => ?_⟩
    have := congrFun (congrArg (A⁻¹ *ᵥ ·) e) i
    simp only [mulVec_mulVec, nonsing_inv_mul A w160042.isUnit, one_mulVec, mulVec_smul] at this
    refine this.trans (congrArg (s * ·) ?_)
    simp [ϑ, mulVec, dotProduct]
  obtain ⟨s, s0, e⟩ := pa y y' ⟨u, m, fun _ _ => by simp⟩
  have z' : w769879 (.inl j) y' ≠ 0 := (e _).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 z))
  have p : 0 < 3 * M₁ * M₂ * M₃ := by positivity
  have d3 : 3 ∣ 3 * M₁ * M₂ * M₃ := ⟨M₁ * M₂ * M₃, by ring⟩
  have J := w732350 D C c σ y y' u _ _ _ (w731930 α (k * 1) ϑ) (w731930 β (k * 1) w769879) p d3 m
    (fun i => ⟨w186267 (w995273 lv d3 (f2 i.1).1) (w995273 lv ⟨3 * M₂ * M₃, by ring⟩ (s₁ _ _ (f2 i.2).1)),
      w186267 (w995273 lv d3 (f2 i.1).2) (w995273 lv ⟨3 * M₁ * M₃, by ring⟩ (s₂ _ _ (f2 i.2).2))⟩) fun x x' r => by
      have w807418 := ((m0 D (w964141 C) σ y y' u m).2.2.2 _ x x' p d3 r).1
      obtain ⟨s, s0, e⟩ := pa x x' (w807418 3 d3)
      obtain ⟨t, t0, e'⟩ := pa _ _ (s₃ x x' (w807418 _ (dvd_mul_left _ _)))
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ r.choose_spec.1
      have a1 := pow_ne_zero (k * 1) ((map_ne_zero σ).2 ((sl D α a).2 c x hx).1)
      refine ⟨s * t * (_ / _), mul_ne_zero (mul_ne_zero s0 t0) (div_ne_zero a1 (pow_ne_zero (k * 1) ((sl D β b).2 c x' hx').1)),
        funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, w731930, w731930, e, e', map_mul, map_div₀, map_pow]
      field_simp
  obtain ⟨a1, a2⟩ := v992182 cn sl c a hy w986238 (k * 1) (fun i => (f2 i).1.1.1) (j := .inl j) z fun i => .inl (I i)
  have w583709 := (v992182 cn sl c b hy' w779527 (k * 1) (fun i => (f2 i).2.1.1) z' fun i => .inl (I i)).2
  have a3 := (map_ne_zero σ).2 (a1 hI)
  have w462446 := right_ne_zero_of_mul ((J _ _).symm.trans_ne (mul_ne_zero a3
    ((v992182 cn sl c b hy' w779527 (k * 1) (fun i => (f2 i).2.1.1) z' fun i => .inr (I' i)).1 hI')))
  have := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    J (Function.update (fun i => (.inl (I i), .inl j)) i (.inl j, .inl (I i))) fun i => (.inl (I i), .inl j)
  rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, a2, w583709, map_mul, map_add, map_one, mul_assoc, mul_comm (1 + _)] at this
  exact add_left_cancel (mul_left_cancel₀ w462446 (mul_left_cancel₀ a3 this))

end w581521.w234091.Ab
