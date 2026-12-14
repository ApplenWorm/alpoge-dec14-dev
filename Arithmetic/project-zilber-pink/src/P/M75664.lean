import P.M36673
import P.M80413
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w664428
open Set w581521.v568754 MvPolynomial
open w810138 (w478944)
open w581521.w964983 (v930430 w488775 v376252)
section
variable {ι Q : Type} [Fintype ι] [Fintype Q] {w w' : Q → ι → ℂ}
def w086941 (w : Q → ι → ℂ) (a : ι → Fin (Fintype.card Q + 1)) : ℂ := ∏ q, ∑ i, ((a i : ℕ) : ℂ) * w q i
theorem v958648 {M : Type} [CommMonoid M] (x : M) : x ^ Fintype.card Q = ∏ _ : Q, x := (Finset.prod_const x).symm
theorem w623496 {s : ℂ} (h : w086941 w' = s • w086941 w) (a : ι → ℂ) : ∏ q, ∑ i, a i * w' q i = s * ∏ q, ∑ i, a i * w q i := by
  classical
  have H : ∀ w : Q → ι → ℂ, (∏ q, ∑ i, C (w q i) * X i : MvPolynomial ι ℂ).IsHomogeneous (Fintype.card Q) := fun w => by
    simpa using IsHomogeneous.prod Finset.univ (fun q => ∑ i, C (w q i) * X i) (fun _ => 1) fun q _ =>
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have := eq_zero_of_eval_zero_at_prod_finset ((∏ q, ∑ i, C (w' q i) * X i) - C s * ∏ q, ∑ i, C (w q i) * X i : MvPolynomial ι ℂ)
    (fun _ => Finset.univ.image (Nat.cast ∘ Fin.val (n := Fintype.card Q + 1))) (fun i => by
    rw [Finset.card_image_of_injective _ (Nat.cast_injective.comp Fin.val_injective), Finset.card_fin]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans ((H w').sub ((H w).C_mul s)).totalDegree_le)) fun x u => by
    choose a _ e using fun i => Finset.mem_image.1 (u i)
    simpa [w086941, ← e, mul_comm, sub_eq_zero] using congrFun h a
  simpa [mul_comm, sub_eq_zero] using congrArg (eval a) this
theorem w691979 (H : Submodule ℂ (ι → ℂ)) (h : ∀ a ∈ H, ∏ q, ∑ i, a i * w q i = 0) : ∃ q, ∀ a ∈ H, ∑ i, a i * w q i = 0 := by
  obtain ⟨q, e⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun q => (Fintype.linearCombination ℂ (w q) ∘ₗ H.subtype).ker)
    (eq_univ_of_forall fun a => mem_iUnion.2 ((Finset.prod_eq_zero_iff.1 (h a a.2)).imp fun _ u => u.2))
  exact ⟨q, fun a u => e.ge (x := ⟨a, u⟩) trivial⟩
theorem w362037 (h : ∀ q, w q ≠ 0) : w086941 w ≠ 0 := fun z => by
  classical
  obtain ⟨q, e⟩ := w691979 (w := w) ⊤ fun a _ => (w623496 (s := 0) (w := w) (by rw [z, smul_zero]) a).trans (zero_mul _)
  exact h q (funext fun i => by simpa [Pi.single_apply] using e (Pi.single i 1) trivial)
theorem w063951 (h : ∀ q, w q ≠ 0) (q₀ : Q) (h' : w' q₀ ≠ 0) (p : w478944 (w086941 w) (w086941 w')) : ∃ q, w478944 (w q) (w' q₀) := by
  classical
  obtain ⟨s, s0, e⟩ := p
  obtain ⟨q, z⟩ := w691979 (w := w) (Fintype.linearCombination ℂ (w' q₀)).ker fun a u => (mul_eq_zero.1 ((w623496 e a).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ q₀) u))).resolve_left s0
  obtain ⟨k, (w450000 : w' q₀ k ≠ 0)⟩ := Function.ne_iff.1 h'
  have r : ∀ i, w' q₀ k * w q i = w' q₀ i * w q k := fun i => by
    have : (Pi.single i (w' q₀ k) - Pi.single k (w' q₀ i)) ⬝ᵥ w q = 0 := z _ (by simp [mul_comm])
    rwa [sub_dotProduct, single_dotProduct, single_dotProduct, sub_eq_zero] at this
  have w456038 : w q k ≠ 0 := fun t => h q (funext fun i => (mul_eq_zero.1 ((r i).trans (by rw [t, mul_zero]))).resolve_left w450000)
  exact ⟨q, w' q₀ k / w q k, div_ne_zero w450000 w456038, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, r, mul_div_cancel_right₀ _ w456038]⟩
def w282952 (x : ι → ℂ) : Prop := ∃ s : ℂ, ∀ i, ∃ b ∈ algebraicClosure ℚ ℂ, x i = s * b
theorem w282952.w086941 (h : ∀ q, w282952 (w q)) : w282952 (w086941 w) := by
  choose s b m e using h
  exact ⟨∏ q, s q, fun a => ⟨w664428.w086941 b a, prod_mem fun q _ => sum_mem fun i _ => mul_mem (natCast_mem _ (a i)) (m q i), by
    simp only [w664428.w086941, e, mul_left_comm _ (s _), ← Finset.mul_sum, Finset.prod_mul_distrib]⟩⟩
omit [Fintype ι] in
theorem w282952.v964276 {x : ι → ℂ} (h : w282952 x) (i j) : IsAlgebraic ℚ (x i / x j) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨b, m, e⟩ := h i
  obtain ⟨b', m', e'⟩ := h j
  rw [e, e', mul_div_mul_comm]
  refine mem_algebraicClosure_iff.1 (mul_mem ?_ (div_mem m m'))
  by_cases z : s = 0
  · rw [z, zero_div]; exact zero_mem _
  · rw [div_self z]; exact one_mem _
end
theorem w419407 {C : ℝ} (c : 0 < C) (n : ℕ) : ∃ B : ℝ, ∀ t, 0 ≤ t → Real.exp (-(t / C)) * (1 + t) ^ n ≤ B :=
  ⟨Real.exp (1 / C) * n.factorial * C ^ n, fun t u => by
    have := Real.pow_div_factorial_le_exp ((1 + t) / C) (by positivity) n
    rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), add_div, Real.exp_add] at this
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact this.trans_eq (by ring)⟩
variable {D : w063846} {Γ Λ : Subgroup (w473129 D.n)} {k w : ℕ} {y : w295602 D.n ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
structure w767388 (D : w063846) (Λ Γ : Subgroup (w473129 D.n)) (w : ℕ) (f : w295602 D.n ℝ → ι → ℂ) : Prop where
  w357546 : ∀ i, D.w750543 (f · i) ∧ w403676 D Λ w (f · i) ∧ w488775 D w (f · i)
  ne : ∀ y ∈ D.X, f y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, w478944 (f x) (f y) → y ∈ w059429 Γ {x}
  alg : ∀ y, D.w296332 y → w282952 (f y)
theorem w767388.fin {f : w295602 D.n ℝ → ι → ℂ} (G : w767388 D Λ Γ w f) : ∃ (r : ℕ) (u : w295602 D.n ℝ → Fin r → ℂ), w767388 D Λ Γ w u :=
  have e := (Fintype.equivFin ι).symm
  ⟨_, fun y i => f y (e i), fun i => G.w357546 (e i), fun y v z => G.ne y v (funext (e.surjective.forall.2 (congrFun z))),
    fun x u y v ⟨s, s0, r⟩ => G.sep x u y v ⟨s, s0, funext (e.surjective.forall.2 (congrFun r))⟩, fun y h => (G.alg y h).imp fun _ u i => u (e i)⟩
theorem w712161 (lv : F.w249175) (w924829 : F.w311857) (w599009 : F.w997614) (w059456 : F.w406020) {γ} (g : γ ∈ D.w499190 1) (h : D.w296332 y) : D.w296332 (v089970 γ y) := by
  obtain ⟨-, -, a, b, -⟩ := w599009 D D _ _ y ((lv D 1).2 γ (v905798 lv g)) (v286093.w115923 (w924829 D ⊥ y (v286093.w536226 h.1)).2.2.2.2.1)
  rw [v286093.w555126] at a b
  rw [(w059456 D).2.1 _ (w893910 lv g h.1), w063846.sd, b, a]
  exact ((w059456 D).2.1 y h.1).1 h
theorem w633310 (a2 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) (C : D.v410370) {N : ℕ} (w314287 : 0 < N) (w447294 : 3 ∣ N) (h : D.w296332 y) : w282952 (C.θ N y) := by
  obtain ⟨j, (z : C.θ N y j ≠ 0)⟩ := Function.ne_iff.1 ((C.base N w314287 w447294).1.model.ne y h.1)
  refine ⟨C.θ N y j, fun i => ⟨C.θ N y i / C.θ N y j, mem_algebraicClosure_iff.2 (IsAlgebraic.restrictScalars (S := algebraicClosure ℚ ℂ) ℚ
    ((a2 (algebraicClosure ℚ ℂ).toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype).2.1 _
      (((w059456 D).1.image fun y => C.θ N y i / C.θ N y j).mono ?_))), (mul_div_cancel₀ _ z).symm⟩⟩
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := C.ex N σ w314287 w447294 (f _ (mem_algebraicClosure_iff.2 (C.base N w314287 w447294).2))
  obtain ⟨y', u, m, c⟩ := a y h.1
  obtain ⟨s, s0, e⟩ := (b y y' u m c).2.2
  exact ⟨y', (w858088 D C σ y y' u m h).1, by simp only [e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0, map_div₀]⟩
variable (lv : F.w249175) (ho : w444342) (nu : w181703)
include lv ho nu
theorem w767388.norm {f : w295602 D.n ℝ → ι → ℂ} (G : w767388 D Λ Γ w f) (le : Γ ≤ D.w499190 1) [(Λ.subgroupOf Γ).FiniteIndex]
    (cm : ∀ γ ∈ Γ, ∀ y, D.w296332 y → D.w296332 (v089970 γ y)) : ∃ (N : ℕ) (u : w295602 D.n ℝ → (ι → Fin (N + 1)) → ℂ), w767388 D Γ Γ (w * N) u := by
  have K := (nu D).2 Γ le
  have := Fintype.ofFinite (Γ ⧸ Λ.subgroupOf Γ)
  obtain ⟨sl, e⟩ : ∃ sl : Γ → w295602 D.n ℝ → ι → ℂ, ∀ γ y i, sl γ y i = f (v089970 γ.1 y) i / D.w825404 (v930430 D γ.1) y ^ w := ⟨_, fun _ _ _ => rfl⟩
  have w271445 := fun γ y (v : y ∈ D.X) => pow_ne_zero w (K.w833129 γ v)
  have s1 : ∀ i γ δ, ∀ y ∈ D.X, sl γ (v089970 δ.1 y) i = D.w825404 (v930430 D δ.1) y ^ w * sl (γ * δ) y i := fun i γ δ y v => by
    rw [e, e, (K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.w825404 _ y ^ _), mul_div_mul_right _ _ (w271445 δ y v)]
  have s0 : ∀ i (s : Γ), s.1 ∈ Λ → ∀ y ∈ D.X, sl s y i = f y i := fun i s t y v =>
    (e _ _ _).trans ((div_eq_iff (w271445 s y v)).2 (((G.w357546 i).2.1 s.1 t y v).trans (mul_comm _ _)))
  have s2 : ∀ i (γ : Γ), ∀ y ∈ D.X, sl (γ : _ ⧸ Λ.subgroupOf Γ).out⁻¹ y i = sl γ⁻¹ y i := fun i γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf Γ) γ
    refine mul_left_cancel₀ (w271445 γ⁻¹ y v) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ _ y v, s0 _ _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 _ 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ _ y v, one_mul]
  have w624511 : ∀ γ y, sl γ y = (D.w825404 (v930430 D γ.1) y ^ w)⁻¹ • f (v089970 γ.1 y) := fun γ y => funext fun i => (e _ _ _).trans (div_eq_inv_mul _ _)
  have w886459 : ∀ γ, ∀ y ∈ D.X, sl γ y ≠ 0 := fun γ y v => w624511 γ y ▸ smul_ne_zero (inv_ne_zero (w271445 γ y v)) (G.ne _ (K.mem γ y v))
  choose B b using fun i => w507898.1 (G.w357546 i).2.2
  refine ⟨_, fun y => w086941 fun q : Γ ⧸ Λ.subgroupOf Γ => sl q.out⁻¹ y, fun a => ⟨w755863 (R := w499379 D) fun q _ => w473002 fun i _ =>
    mul_mem (w605324 _).1 ?_, fun δ t y v => ?_, w507898.2 ⟨∏ _ : Γ ⧸ Λ.subgroupOf Γ, ∑ i, a i * B i, fun y v => ?_⟩⟩,
    fun y v => w362037 fun q => w886459 _ y v, fun x u y v p => ?_, fun y v => w282952.w086941 fun q => ?_⟩
  · simp only [e, div_eq_mul_inv]
    exact mul_mem (((ho D).2.1 _ (G.w357546 i).1).2.2 _ (v905798 lv (le q.out⁻¹.2))) (w433509 ((w499379 D).pow_mem ((ho D).1 _) w) (w271445 q.out⁻¹))
  · simp only [w086941]
    rw [pow_mul, v958648, ← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv (MulAction.toPerm (⟨δ, t⟩⁻¹ : Γ)) _ _ fun q => ?_
    rw [Finset.mul_sum, MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s2 _ _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv, s1 _ _ ⟨δ, t⟩ y v, mul_left_comm]
  · rw [w086941, norm_prod, pow_mul, v958648, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ =>
      (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_natCast, mul_assoc, e]
    exact mul_le_mul_of_nonneg_left ((K.norm (h := (f · i)) w _ v).trans_le (b i _ (K.mem _ y v))) (Nat.cast_nonneg _)
  · obtain ⟨q, s, s0, r⟩ := w063951 (fun q => w886459 _ x u) ((1 : Γ) : Γ ⧸ Λ.subgroupOf Γ) (w886459 _ y v) p
    generalize q.out⁻¹ = γ at r
    generalize (((1 : Γ) : Γ ⧸ Λ.subgroupOf Γ)).out⁻¹ = δ at r
    rw [w624511, w624511, inv_smul_eq_iff₀ (w271445 δ y v), smul_smul, smul_smul] at r
    obtain ⟨ε, c, _, rfl, d⟩ := G.sep _ (K.mem γ x u) _ (K.mem δ y v)
      ⟨_, mul_ne_zero (mul_ne_zero (w271445 δ y v) s0) (inv_ne_zero (w271445 γ x u)), r⟩
    exact ⟨_, mul_mem (inv_mem δ.2) (mul_mem c γ.2), x, rfl, by rw [w963817, w963817, ← d, w303234]⟩
  · obtain ⟨s, h⟩ := G.alg _ (cm _ q.out⁻¹.2 y v)
    exact ⟨s / _, fun i => (h i).imp fun b u => ⟨u.1, by rw [e, u.2, div_mul_eq_mul_div]⟩⟩
theorem v611518 (cone : w964983.w731612) (w976714 : H.w790329) {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : w049370 D 3 Λ) {h φ : w295602 D.n ℝ → ℂ} {a : ℕ}
    (l : w403676 D (D.w499190 3) k h) (s : ∀ y ∈ D.X, ‖h y‖ ≤ H.w987572 D θ 𝒯 y * ‖θ y‖ ^ a) (m : φ ∈ w457948 D) (l' : w403676 D Λ w φ) :
    w488775 D (k + w) (h * φ) := by
  have K := (nu D).2 (D.w499190 3) fun _ v => w648609 lv (v905798 lv v)
  have := f.2
  have := Fintype.ofFinite (D.w499190 3 ⧸ Λ.subgroupOf (D.w499190 3))
  have nm : ∀ (k : ℕ) (u u' : ℂ) (γ : D.w499190 3), ∀ y ∈ D.X, u' = D.w825404 (v930430 D γ.1) y ^ k * u →
      ‖u‖ * √(v376252 D y) ^ k = ‖u'‖ * √(v376252 D (v089970 γ.1 y)) ^ k := fun k u u' γ y v e => by
    rw [e, ← K.w317477 γ y v, norm_mul, norm_pow, mul_pow]; ring
  have g1 : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → ∀ y ∈ D.X, t * √(v376252 D y) ^ k ≤ t := fun k t u y v => by
    obtain ⟨-, -, -, -, _, _, c, -⟩ := cone D
    exact mul_le_of_le_one_right u (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (c y v).2.1))
  have w153357 : ∀ u ∈ w457948 D, (fun y => ‖u y‖) ∈ w605533 D.X ℝ := fun u v => v.2.imp fun _ v => v.imp fun _ v y t => (norm_norm _).trans_le (v y t)
  obtain ⟨Z, n, z⟩ := mul_mem (pow_mem (w473002 (s := Finset.univ) fun i _ => w153357 _ (B.w499379 i)) a) (w473002 (s := Finset.univ)
    fun (q : D.w499190 3 ⧸ Λ.subgroupOf (D.w499190 3)) _ => w153357 _ (w112835 ho (v905798 lv q.out⁻¹.2) m))
  choose C C0 c using w976714 D κ θ 𝒯 B
  choose E e using fun p => w419407 (C0 p) n
  obtain ⟨𝒞, w379032, w321856, -⟩ := B.low
  obtain ⟨R, r⟩ := (w379032.image fun p => C p * |Z| * E p).bddAbove
  refine w507898.2 ⟨R, fun y v => ?_⟩
  obtain ⟨γ, g, p, p1, p2⟩ := w321856 y v
  obtain ⟨t, o⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.w499190 3)) ⟨γ, g⟩
  have v1 := w893910 lv g v
  have a1 := (nm k _ _ ⟨γ, g⟩ y v (l γ g y v)).trans_le ((g1 _ _ (norm_nonneg _) _ v1).trans ((s _ v1).trans (mul_le_mul (c p _ p2).2
    (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum
      (f := fun i => ‖θ (v089970 γ y) i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) a) (by positivity) (mul_pos (C0 p) (Real.exp_pos _)).le)))
  have a2 := (nm w _ _ t.1⁻¹ y v (l' _ (Λ.inv_mem t.2) y v)).trans_le ((g1 _ _ (norm_nonneg _) _ (K.mem _ y v)).trans ((le_of_eq (by
    rw [o, _root_.mul_inv_rev, Subgroup.coe_mul, w963817]; exact congrArg (fun x => ‖φ (v089970 _ x)‖) (w303234 γ y).symm)).trans (Finset.single_le_sum
      (f := fun q : D.w499190 3 ⧸ Λ.subgroupOf (D.w499190 3) => ‖φ (v089970 q.out⁻¹.1 (v089970 γ y))‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ((⟨γ, g⟩ : D.w499190 3) : _ ⧸ Λ.subgroupOf (D.w499190 3))))))
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  refine (mul_le_mul a1 a2 (by positivity) (le_trans (by positivity) a1)).trans (le_trans ?_ (r ⟨p, p1, rfl⟩))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((z _ v1).trans (mul_le_mul_of_nonneg_right (le_abs_self Z) (by positivity))))
    (mul_pos (C0 p) (Real.exp_pos _)).le).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (e p _ (norm_nonneg _)) (mul_nonneg (C0 p).le (abs_nonneg Z))
theorem v392561 (cone : w964983.w731612) (w976714 : H.w790329) {θ : w295602 D.n ℝ → κ → ℂ} {θ' : w295602 D.n ℝ → ι → ℂ} {𝒯 w942810 M} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' w942810)
    (f : w049370 D 3 (D.w499190 M)) (le : D.w499190 M ≤ Γ) (al : ∀ y, D.w296332 y → w282952 (θ y) ∧ w282952 (θ' y)) :
    ∃ (w : ℕ) (u : w295602 D.n ℝ → (𝒯 × κ) × ι → ℂ), w767388 D (D.w499190 M) Γ w u := by
  obtain ⟨k, -, w338389⟩ := B.full
  obtain ⟨k', -, w202373⟩ := B'.full
  have cd : ∀ T : Finset κ, T.card + (Fintype.card κ - T.card) = Fintype.card κ := fun T => Nat.add_sub_cancel' T.card_le_univ
  obtain ⟨h, e⟩ : ∃ h : 𝒯 × κ → w295602 D.n ℝ → ℂ, ∀ t y, h t y = (∏ i ∈ t.1.1, θ y i) * θ y t.2 ^ (Fintype.card κ - t.1.1.card) := ⟨_, fun _ _ => rfl⟩
  have h0 : ∀ y ∈ D.X, ∃ t, h t y ≠ 0 := fun y v => by
    obtain ⟨T, t, p⟩ := B.model.w344779 y v
    obtain ⟨j, q⟩ := Function.ne_iff.1 (B.model.ne y v)
    exact ⟨(⟨T, t⟩, j), e _ _ ▸ mul_ne_zero p (pow_ne_zero _ q)⟩
  refine ⟨k * Fintype.card κ + k' * 1, fun y t => h t.1 y * θ' y t.2, fun ⟨t, i⟩ => ?_, fun y v => ?_, fun x u y v ⟨s, _, r⟩ => ?_, fun y v => ?_⟩
  · obtain ⟨a1, a2⟩ := (w338389 (Fintype.card κ) (h t)).2 ⟨(∏ i ∈ t.1.1, X i) * X t.2 ^ (Fintype.card κ - t.1.1.card), by
      simpa [cd] using (IsHomogeneous.prod t.1.1 X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul
        (isHomogeneous_X_pow t.2 (Fintype.card κ - t.1.1.card)), fun y _ => by simp [e]⟩
    obtain ⟨w747348, w583709⟩ := (w202373 1 (θ' · i)).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
    refine ⟨(w499379 D).mul_mem a1.1 w747348.1, fun γ g y v => ?_, v611518 lv ho nu cone w976714 B f (a := Fintype.card κ) a2 (fun y v => ?_) w747348 w583709⟩
    · exact (congrArg₂ (· * ·) (a2 γ (f.1 g) y v) (w583709 γ g y v)).trans (by rw [pow_add, mul_mul_mul_comm]; rfl)
    · have p := norm_pos_iff.2 (B.model.ne y v)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖)
        (fun _ _ => by positivity) t.1.2) (by positivity))
      rw [e, norm_mul, norm_prod, norm_pow, Finset.prod_div_distrib, Finset.prod_const, show ‖θ y‖ ^ Fintype.card κ = _ by
        rw [← cd t.1.1, pow_add], ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) _) (by positivity)
  · obtain ⟨t, p⟩ := h0 y v
    obtain ⟨i, q⟩ := Function.ne_iff.1 (B'.model.ne y v)
    exact Function.ne_iff.2 ⟨(t, i), mul_ne_zero p q⟩
  · obtain ⟨t, p⟩ := h0 y v
    have q : θ' y = (s * h t x / h t y) • θ' x := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff p, mul_comm, mul_assoc]; exact congrFun r (t, i)
    obtain ⟨γ, g, o⟩ := (B'.sep x u y v).1 ⟨_, fun z => B'.model.ne y v (by rw [q, z, zero_smul]), q⟩
    exact ⟨γ, le g, x, rfl, o⟩
  · obtain ⟨⟨s, p⟩, s', p'⟩ := al y v
    choose b m q using p
    refine ⟨s ^ Fintype.card κ * s', fun ⟨t, i⟩ => (p' i).elim fun b' u => ⟨_, mul_mem (mul_mem (prod_mem (t := t.1.1) fun i _ => m i)
      (pow_mem (m t.2) (Fintype.card κ - t.1.1.card))) u.1, ?_⟩⟩
    simp only [e, q, u.2, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
    rw [show s ^ Fintype.card κ = _ by rw [← cd t.1.1, pow_add]]
    ring
end w581521.v405338.w664428
