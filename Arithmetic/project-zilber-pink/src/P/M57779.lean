import P.M73757

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w505173 (f : w300491 (g + r) → ℂ) : Prop :=
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ w982834 g r}
def w532367 (μ : w599178 r ℚ) (S : w300491 r) : ℂ := w221971 (μ.map (Rat.cast : ℚ → ℂ) * S).trace
theorem w366231 (μ : w599178 r ℚ) (S S' : w300491 r) : w532367 μ (S + S') = w532367 μ S * w532367 μ S' := by
  rw [w532367, Matrix.mul_add, trace_add]; exact w047994.w958366 _ _
theorem w065602 (μ μ' : w599178 r ℚ) (S : w300491 r) : w532367 (μ + μ') S = w532367 μ S * w532367 μ' S := by
  rw [w532367, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact w047994.w958366 _ _
theorem w602249 (S : w300491 r) : w532367 0 S = 1 := by simp [w532367, w221971]
theorem w940852 (μ : w599178 r ℚ) : w532367 μ 0 = 1 := by simp [w532367, w221971]
theorem w040937 (μ : w599178 r ℚ) (S : w300491 r) : ‖w532367 μ S‖ = Real.exp (-(2 * Real.pi * (w343542 μ * S.map im).trace)) := by
  rw [w532367, w221971, Complex.norm_exp]; congr 1
  simp [Matrix.trace, Matrix.mul_apply, w343542, im_sum, re_sum]
theorem w929431 (μ : w599178 r ℚ) (S : w300491 r) {b : ℝ} (h : ∀ i j, |(S i j).im| ≤ b) :
    ‖w532367 μ S‖ ≤ Real.exp (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * b) := by
  rw [w040937, mul_assoc _ _ b, ← mul_neg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) (by positivity))
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j i) (abs_nonneg _)

structure w371044 (M k : ℕ) (μ : w599178 r ℚ) (f : w300491 (g + r) → ℂ) : Prop where
  w499379 : w505173 f
  idx : ∀ T ∈ w982834 g r, ∀ S : w300491 r, S.IsSymm → f (T + v394629 g S) = w532367 μ S * f T
  w236842 : ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ w982834 g r, ‖f T‖ ≤ C * ‖w814753 M (v918804 T)‖ ^ k * ‖w532367 μ (w833695 T)‖
variable {M k k' : ℕ} {μ μ' : w599178 r ℚ} {f f' : w300491 (g + r) → ℂ} {Q Q' Q'' : Set (w599178 r ℚ)}
theorem w371044.add (h : w371044 M k μ f) (h' : w371044 M k μ f') : w371044 M k μ (f + f') := by
  obtain ⟨C, p, b⟩ := h.w236842
  obtain ⟨C', p', b'⟩ := h'.w236842
  refine ⟨h.w499379.add h'.w499379, fun T a S s => by simp only [Pi.add_apply, h.idx T a S s, h'.idx T a S s, mul_add],
    C + C', add_nonneg p p', fun T a => (norm_add_le _ _).trans ?_⟩
  rw [add_mul, add_mul]; exact add_le_add (b T a) (b' T a)
theorem w371044.mul (h : w371044 M k μ f) (h' : w371044 M k' μ' f') : w371044 M (k + k') (μ + μ') (f * f') := by
  obtain ⟨C, p, b⟩ := h.w236842
  obtain ⟨C', p', b'⟩ := h'.w236842
  refine ⟨h.w499379.mul h'.w499379, fun T a S s => by simp only [Pi.mul_apply, h.idx T a S s, h'.idx T a S s, w065602]; ring,
    C * C', mul_nonneg p p', fun T a => ?_⟩
  rw [Pi.mul_apply, norm_mul, w065602, norm_mul, pow_add]
  exact (mul_le_mul (b T a) (b' T a) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem w371044.const (c : ℂ) : w371044 M 0 0 (fun _ : w300491 (g + r) => c) :=
  ⟨differentiableOn_const _, by simp [w602249], ‖c‖, norm_nonneg _, by simp [w602249]⟩
theorem w371044.v122109 : w371044 M 0 0 (1 : w300491 (g + r) → ℂ) := w371044.const 1
theorem w371044.v665726 : w371044 M k μ (0 : w300491 (g + r) → ℂ) := ⟨differentiableOn_const _, by simp, 0, le_rfl, by simp⟩
theorem w371044.smul (c : ℂ) (h : w371044 M k μ f) : w371044 M k μ (c • f) := by
  have := (w371044.const c).mul h
  rwa [zero_add, zero_add] at this
theorem w371044.pow (h : w371044 M k μ f) (n : ℕ) : w371044 M (n * k) (n • μ) (f ^ n) := by
  induction n with
  | zero => simpa using w371044.v122109
  | succ n ih => rw [pow_succ, succ_nsmul, Nat.succ_mul]; exact ih.mul h
theorem w371044.v227210 {ι : Type} (s : Finset ι) {k : ι → ℕ} {μ : ι → w599178 r ℚ} {f : ι → w300491 (g + r) → ℂ}
    (h : ∀ i, w371044 M (k i) (μ i) (f i)) : w371044 M (∑ i ∈ s, k i) (∑ i ∈ s, μ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w371044.v122109
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha]; exact (h a).mul ih

def w930344 (g M k : ℕ) (Q : Set (w599178 r ℚ)) : Submodule ℂ (w300491 (g + r) → ℂ) := Submodule.span ℂ {f | ∃ μ ∈ Q, w371044 M k μ f}
theorem w371044.v460018 (h : w371044 M k μ f) (m : μ ∈ Q) : f ∈ w930344 g M k Q := Submodule.subset_span ⟨μ, m, h⟩
theorem w220141 (φ : (w300491 (g + r) → ℂ) →ₗ[ℂ] w300491 (g + r) → ℂ) (h : ∀ μ ∈ Q, ∀ f, w371044 M k μ f → φ f ∈ w930344 g M k' Q')
    (m : f ∈ w930344 g M k Q) : φ f ∈ w930344 g M k' Q' :=
  (Submodule.span_le (p := (w930344 g M k' Q').comap φ)).2 (by rintro f ⟨μ, a, b⟩; exact h μ a f b) m
theorem w823570 (h : f ∈ w930344 g M k Q) (h' : f' ∈ w930344 g M k' Q') (q : ∀ a ∈ Q, ∀ b ∈ Q', a + b ∈ Q'') :
    f * f' ∈ w930344 g M (k + k') Q'' :=
  w220141 (LinearMap.mulRight ℂ f') (fun μ a f b => w220141 (LinearMap.mulLeft ℂ f)
    (fun μ' a' _ b' => (b.mul b').v460018 (q μ a μ' a')) h') h
def w420888 (𝒬 : ℕ → Set (w599178 r ℚ)) : Prop := 0 ∈ 𝒬 0 ∧ ∀ i j, ∀ a ∈ 𝒬 i, ∀ b ∈ 𝒬 j, a + b ∈ 𝒬 (i + j)
theorem w197193 {𝒬 : ℕ → Set (w599178 r ℚ)} (q : w420888 𝒬) {ι : Type} (s : Finset ι) {k d : ι → ℕ} {f : ι → w300491 (g + r) → ℂ}
    (h : ∀ i ∈ s, f i ∈ w930344 g M (k i) (𝒬 (d i))) : ∏ i ∈ s, f i ∈ w930344 g M (∑ i ∈ s, k i) (𝒬 (∑ i ∈ s, d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w371044.v122109.v460018 q.1
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact w823570 (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (q.2 _ _)
theorem w508862 {𝒬 : ℕ → Set (w599178 r ℚ)} (q : w420888 𝒬) {d : ℕ} (h : f ∈ w930344 g M k (𝒬 d)) (n : ℕ) :
    f ^ n ∈ w930344 g M (n * k) (𝒬 (n * d)) := by
  simpa using w197193 q (Finset.range n) (k := fun _ => k) (d := fun _ => d) (f := fun _ => f) fun _ _ => h
theorem w438585 {𝒬 : ℕ → Set (w599178 r ℚ)} (q : w420888 𝒬) {κ : Type} [Fintype κ] {d n : ℕ} {x : w300491 (g + r) → κ → ℂ}
    (h : ∀ i, (fun T => x T i) ∈ w930344 g M k (𝒬 d)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous n) :
    (fun T => eval (x T) P) ∈ w930344 g M (n * k) (𝒬 (n * d)) := by
  have : (fun T => eval (x T) P) = ∑ m ∈ P.support, P.coeff m • ∏ i, (fun T => x T i) ^ m i := by
    funext T; simp [eval_eq']
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have e : ∑ i, m i = n := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  rw [← e, Finset.sum_mul, Finset.sum_mul]
  exact w197193 q _ fun i _ => w508862 q (h i) _
theorem w070989 (h : f ∈ w930344 g M k Q) : ∃ c : w599178 r ℚ →₀ (w300491 (g + r) → ℂ), (∀ μ, w371044 M k μ (c μ)) ∧
    (∀ μ ∈ c.support, μ ∈ Q) ∧ f = ∑ μ ∈ c.support, c μ := by
  classical
  change ∃ c : w599178 r ℚ →₀ (w300491 (g + r) → ℂ), _ ∧ _ ∧ f = c.sum fun _ u => u
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, a, b⟩ := hf
    refine ⟨Finsupp.single μ f, fun ν => ?_, fun ν h => ?_, by simp⟩
    · rw [Finsupp.single_apply]; split_ifs with e
      exacts [e ▸ b, w371044.v665726]
    · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ a
  | zero => exact ⟨0, fun _ => w371044.v665726, by simp, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, x, y, rfl⟩ := a
    obtain ⟨c', x', y', rfl⟩ := b
    exact ⟨c + c', fun μ => (x μ).add (x' μ), fun μ h => (Finset.mem_union.1 (Finsupp.support_add h)).elim (y μ) (y' μ),
      (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
  | smul t _ _ a =>
    obtain ⟨c, x, y, rfl⟩ := a
    exact ⟨t • c, fun μ => (x μ).smul t, fun μ h => y μ (Finsupp.support_smul h), by
      rw [Finsupp.sum_smul_index' fun _ => rfl, Finsupp.smul_sum]⟩

def w344779 (μ : w599178 r ℚ) : Multiplicative (w300491 r) →* ℂ where
  toFun S := w532367 μ (S.toAdd + S.toAddᵀ)
  map_one' := by simp [w940852]
  map_mul' S S' := by rw [← w366231, toAdd_mul, transpose_add]; congr 1; abel
theorem w234937 (h : μ.IsSymm) (h' : μ'.IsSymm) (e : w344779 μ = w344779 μ') : μ = μ' := by
  ext i j
  have := congrArg norm (DFunLike.congr_fun e (Multiplicative.ofAdd (Matrix.single j i I)))
  have k : ∀ ν : w599178 r ℚ, ν.IsSymm → (w343542 ν * (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im).trace =
      2 * (ν i j : ℝ) := fun ν s => by
    have : (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im = Matrix.single j i 1 + Matrix.single i j 1 := by
      ext a b; simp [Matrix.single_apply, apply_ite im, and_comm]
    rw [this, Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single]
    simp [w343542, s.apply i j, two_mul]
  change ‖w532367 μ _‖ = ‖w532367 μ' _‖ at this
  rw [w040937, w040937, Real.exp_eq_exp, toAdd_ofAdd, k μ h, k μ' h'] at this
  have p := Real.pi_pos
  exact_mod_cast (by nlinarith : (μ i j : ℝ) = μ' i j)

def v601406 (Γ : Subgroup (w467740 (g + r))) (k : ℕ) (f : w300491 (g + r) → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ T ∈ w982834 g r, f (v089970 γ.1 T) = (den γ.1 T).det ^ k * f T
theorem split (H : v405338) {Γ : Subgroup (w467740 (g + r))} (hΓ : ∀ γ ∈ Γ, w419489 γ) (h : f ∈ w930344 g M k' Q) (q : ∀ μ ∈ Q, μ.IsSymm)
    (i : v601406 Γ k f) : ∃ (s : Finset (w599178 r ℚ)) (c : w599178 r ℚ → w300491 (g + r) → ℂ),
      (∀ μ ∈ s, μ ∈ Q ∧ w371044 M k' μ (c μ) ∧ v601406 Γ k (c μ)) ∧ f = ∑ μ ∈ s, c μ := by
  obtain ⟨c, w, m, rfl⟩ := w070989 h
  refine ⟨_, c, fun μ hμ => ⟨m μ hμ, w μ, fun γ hγ T hT => sub_eq_zero.1 ?_⟩, rfl⟩
  have li := (linearIndependent_monoidHom (Multiplicative (w300491 r)) ℂ).comp (fun ν : c.support => w344779 ν.1)
    fun a b e => Subtype.ext (w234937 (q _ (m _ a.2)) (q _ (m _ b.2)) e)
  refine Fintype.linearIndependent_iff.1 li (fun ν => c ν (v089970 γ.1 T) - (den γ.1 T).det ^ k * c ν T)
    (funext fun S => ?_) ⟨μ, hμ⟩
  have w419095 := isSymm_add_transpose_self S.toAdd
  obtain ⟨a, -, -, b⟩ := H.w255345 hT w419095
  have := i γ hγ _ a
  rw [(b γ (hΓ γ hγ)).1, (b γ (hΓ γ hγ)).2, ← sub_eq_zero, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [(w ν).idx _ (H.w688049 (hΓ γ hγ) hT) _ w419095, (w ν).idx _ hT _ w419095]
  change _ * w532367 _ _ = _
  ring

def v276258 (k : ℕ) (γ : w467740 (g + r)) : (w300491 (g + r) → ℂ) →ₗ[ℂ] w300491 (g + r) → ℂ where
  toFun f T := f (v089970 γ.1 T) / (den γ.1 T).det ^ k
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _
theorem w371044.v276258 (H : v405338) {𝒯} (l : w816164 g M 𝒯) {γ : w467740 (g + r)} (p : w419489 γ) (h : w371044 M (2 * k) μ f) :
    w371044 M (2 * k) μ (v276258 k γ f) := by
  obtain ⟨C, c0, b⟩ := h.w236842
  refine ⟨((h.w499379.comp (w110897 γ.1 fun T a => H.w783438 p a) fun T a => H.w688049 p a).mul
    (((w301042 (A := fun T => den γ.1 (Matrix.of T)) (w265782 _ _ _)).pow k).inv
      fun T a => pow_ne_zero _ (H.w783438 p a))).congr fun T _ => div_eq_mul_inv _ _,
    fun T a S s => ?_, C, c0, fun T a => ?_⟩
  · change f _ / _ = _ * (f _ / _)
    rw [((H.w255345 a s).2.2.2 γ p).1, ((H.w255345 a s).2.2.2 γ p).2, h.idx _ (H.w688049 p a) S s, mul_div_assoc]
  · have := b _ (H.w688049 p a)
    rw [H.w866747 l p a, w040937, H.w490438 p a, ← w040937] at this
    change ‖f _ / _‖ ≤ _
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (H.w783438 p a)) k)]
    exact this.trans_eq (by ring)

theorem w023310 (H : v405338) {𝒯} (l : w816164 g M 𝒯) {Γ Γ₁ : Subgroup (w467740 (g + r))} (hΓ : ∀ γ ∈ Γ, w419489 γ)
    (w379032 : ∃ G : Set (w467740 (g + r)), G.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁)
    {𝒬 : ℕ → Set (w599178 r ℚ)} (q : w420888 𝒬) {d : ℕ} (h : f ∈ w930344 g M (2 * k) (𝒬 d)) (i : v601406 Γ₁ k f) :
    ∃ n, ∃ F ∈ w930344 g M (2 * (n * k)) (𝒬 (n * d)), v601406 Γ (n * k) F ∧
      ∀ T ∈ w982834 g r, F T = 0 ↔ ∃ γ ∈ Γ, f (v089970 γ.1 T) = 0 := by
  obtain ⟨G, w605166, w379032⟩ := w379032
  have : Finite (Γ ⧸ Γ₁.subgroupOf Γ) := Set.finite_univ_iff.1
    (((w605166.preimage Subtype.val_injective.injOn).image QuotientGroup.mk).subset fun x _ => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨γ', a, b, c⟩ := w379032 γ γ.2
      exact ⟨⟨γ', b⟩, a, QuotientGroup.eq.2 c⟩)
  have := Fintype.ofFinite (Γ ⧸ Γ₁.subgroupOf Γ)
  have w456038 : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ T ∈ w982834 g r, v276258 k δ f (v089970 γ.1 T) = (den γ.1 T).det ^ k * v276258 k (δ * γ) f T :=
    fun γ a δ b T t => by
      change f _ / _ = _ * (f _ / _)
      have := H.w783438 (hΓ γ a) t
      rw [H.w939312 (hΓ γ a) (hΓ δ b) t, H.v202493 (hΓ γ a) (hΓ δ b) t, mul_pow]; field_simp
  have w475049 : ∀ γ : Γ, ∀ T ∈ w982834 g r,
      v276258 k ((QuotientGroup.mk γ : Γ ⧸ Γ₁.subgroupOf Γ).out : Γ).1⁻¹ f T = v276258 k γ.1⁻¹ f T := fun γ T t => by
    obtain ⟨η, e⟩ := QuotientGroup.mk_out_eq_mul (Γ₁.subgroupOf Γ) γ
    have a := hΓ _ (Γ.inv_mem γ.2)
    have b := hΓ _ (Γ.inv_mem η.1.2)
    have := H.w783438 b (H.w688049 a t)
    rw [e, Subgroup.coe_mul, _root_.mul_inv_rev]
    change f _ / _ = f _ / _
    rw [H.w939312 a b t, H.v202493 a b t, i η.1.1⁻¹ (Γ₁.inv_mem η.2) _ (H.w688049 a t), mul_pow, mul_div_mul_left _ _ (pow_ne_zero k this)]
  refine ⟨Fintype.card (Γ ⧸ Γ₁.subgroupOf Γ), ∏ x : Γ ⧸ Γ₁.subgroupOf Γ, v276258 k (x.out : Γ).1⁻¹ f, ?_, fun γ a T t => ?_,
    fun T t => ?_⟩
  · have := w197193 q Finset.univ (k := fun _ => 2 * k) (d := fun _ => d) fun (x : Γ ⧸ Γ₁.subgroupOf Γ) _ =>
      w220141 (v276258 k (x.out : Γ).1⁻¹) (fun μ a f b => (b.v276258 H l (hΓ _ (Γ.inv_mem x.out.2))).v460018 a) h
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_left_comm] using this
  · rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) fun x => v276258 k _ f T,
      mul_comm _ k, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [w456038 γ a _ (Γ.inv_mem x.out.2) T t, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, w475049 _ T t]
    simp
  · rw [Finset.prod_apply, Finset.prod_eq_zero_iff]
    have z : ∀ γ ∈ Γ, v276258 k γ f T = 0 ↔ f (v089970 γ.1 T) = 0 := fun γ a =>
      div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (H.w783438 (hΓ γ a) t)))
    exact ⟨fun ⟨x, _, e⟩ => ⟨_, Γ.inv_mem x.out.2, (z _ (Γ.inv_mem x.out.2)).1 e⟩, fun ⟨γ, a, e⟩ =>
      ⟨QuotientGroup.mk ⟨γ⁻¹, Γ.inv_mem a⟩, Finset.mem_univ _, by rw [w475049 _ T t, inv_inv]; exact (z γ a).2 e⟩⟩

end w228282.v542856
