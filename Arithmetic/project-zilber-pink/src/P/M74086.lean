import P.M88561
import P.M35156

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.S
open Matrix Complex w581521 w581521.L Set Filter Topology
open w810138 (w613553 v460876 w238469 w499241 w040329 v804937)
open w228282 (v602622 w601501 w819929 w907858 w781981 v708981 v918804 w340883 w833695 w982834)
variable {n m g r : ℕ} {D : w194980 n} {y y₀ v v₀ : w295602 n ℝ} {s s₀ μ : w295602 n ℂ}

theorem w629530 (h : v229830 D y) : w731930 D ℝ y = 0 := by_contra fun c => by
  have a : ∀ s ∈ G D ℝ 2, s = 0 := fun s q =>
    (smul_eq_zero.1 ((w454538 (w851052 h) y q).symm.trans (h.2.2.2 s q))).resolve_left (mul_ne_zero two_ne_zero c)
  have b : ∀ v ∈ G D ℝ 1, v = 0 := fun v q => by_contra fun z => by
    simpa [a _ (w361513 q (w361513 (j := 0) h.1 q)), -mulVec_mulVec] using (h.2.2.1.choose_spec v q).2 z
  have e : W D ℝ = 0 := w231635 fun u => by rw [← v989340 (D := D) u, a _ (w066881 u), b _ (v881710 u), add_zero, add_zero, w306240.1 (v674970 u)]; simp
  exact c (by rw [w284523, w891079 y, ← W, e]; simp)
theorem w991797 (h : v229830 D y) : w731930 D ℂ (v337716 y) = 0 := (w282420 ofRealHom y).symm.trans (by rw [w629530 h, map_zero])
theorem v801397 {k : ℕ} (h : v ∈ G D ℝ k) : v337716 v ∈ G D ℂ k := w498036 ofRealHom h
theorem w400953 (h : w704041 D y v) : ∀ᶠ χ in 𝓝 v, w704041 D y χ := by
  have := ((isCompact_sphere (0 : w295602 n ℝ) 1).inter_right (G D ℝ 1).closed_of_finiteDimensional).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun χ u => 0 < χ ⬝ᵥ ad D.L ℝ u *ᵥ ad D.L ℝ y *ᵥ u) fun u q => continuous_const.continuousAt.eventually_lt
      (continuous_fst.dotProduct (((w447472 D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).matrix_mulVec
        (continuous_const.matrix_mulVec continuous_snd))).continuousAt (h u q.2 (by rintro rfl; simpa using q.1))
  refine this.mono fun χ a u q z => ?_
  have p := norm_pos_iff.2 z
  have := a (‖u‖⁻¹ • u) ⟨by simp [norm_smul, p.ne'], (G D ℝ 1).smul_mem _ q⟩
  rw [w758509, smul_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
def v405171 (D : w194980 n) (χ : Fin r → w295602 n ℚ) : Prop := (r = 0 ∧ D.w = 0) ∨ (r ≠ 0 ∧ w731930 D ℚ D.w = 1 ∧
  ∃ N : ℕ, ∀ i, ∃ j j', ∀ x : w295602 n ℚ, x i = N * (2 * (2 * χ j ⬝ᵥ x) - 2 * (2 * χ j' ⬝ᵥ x)))
theorem w344779 (h : v229830 D y) : ∃ (r : ℕ) (χ : Fin r → w295602 n ℚ), (∀ j, w704041 D y (v508012 ℝ (χ j))) ∧ v405171 D χ := by
  obtain w | w := w851052 h
  · exact ⟨0, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩⟩
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (w400953 (D := D) (y := y) fun u q => (h.2.2.1.choose_spec u q).2)
  obtain ⟨N, q⟩ := (eventually_all.2 fun i : Fin n => (show Tendsto (fun N : ℕ => v508012 ℝ χ + (1 / ((N : ℝ) + 1)) • Pi.single i 4⁻¹)
    atTop (𝓝 (v508012 ℝ χ)) by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (Pi.single i 4⁻¹ : w295602 n ℝ)).const_add (v508012 ℝ χ)).eventually
      (w400953 p)).exists
  refine ⟨n + 1, Fin.cons χ fun i => χ + (1 / ((N : ℚ) + 1)) • Pi.single i 4⁻¹, Fin.cases p fun i => ?_,
    .inr ⟨n.succ_ne_zero, w, N + 1, fun i => ⟨i.succ, 0, fun x => ?_⟩⟩⟩
  · convert q i using 1
    funext j
    by_cases e : j = i <;> simp [v508012, e]
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    push_cast; field_simp; ring

def w539019 (D : w194980 n) (y v : w295602 n ℝ) (s : w295602 n ℂ) : w295602 n ℂ :=
  ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ fun i => -I * y i - D.w i / 2
theorem w175670 (h : v229830 D y) (w573381 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) :
    v132881 D ℂ *ᵥ w539019 D y v s = -I • v337716 y - (2 : ℂ)⁻¹ • v508012 ℂ D.w ∧
    w047994 D ℂ *ᵥ w539019 D y v s = I • ad D.L ℂ (v337716 y) *ᵥ v337716 v + (2 : ℂ)⁻¹ • v337716 v ∧
    w260135 D ℂ *ᵥ w539019 D y v s = (I / 2) • ad D.L ℂ (v337716 v) *ᵥ ad D.L ℂ (v337716 y) *ᵥ v337716 v + s := by
  have a := v801397 (k := 0) h.1
  have b := v801397 w573381
  have c : _ ∈ G D ℂ 1 := w361513 (j := 0) (k := 1) a b
  have d : _ ∈ G D ℂ 2 := w361513 (j := 1) (k := 1) b c
  have := v584265 (sub_mem (Submodule.smul_mem _ (-I) a) (Submodule.smul_mem _ (2 : ℂ)⁻¹ w579066)) (add_mem (Submodule.smul_mem _ I c)
    (Submodule.smul_mem _ (2 : ℂ)⁻¹ b)) (add_mem (Submodule.smul_mem _ (I / 2) d) hs)
  refine (congrArg (fun z => v132881 D ℂ *ᵥ z = _ ∧ w047994 D ℂ *ᵥ z = _ ∧ w260135 D ℂ *ᵥ z = _) ?_).mp this
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal = 1 + ad D.L ℂ (v337716 v) + (2 : ℂ)⁻¹ • ad D.L ℂ (v337716 v) ^ 2 := by
    change ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, w687205, map_pow, w108612]; rfl
  rw [w539019, e, show (fun i => -I * y i - D.w i / 2) = -I • v337716 y - (2 : ℂ)⁻¹ • v508012 ℂ D.w from
    funext fun i => by simp [v337716, v508012, div_eq_inv_mul]]
  simp only [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, w212288 b,
    w212288 hs, w605519 (v337716 v) (v337716 y), w605519 s (v337716 y), w567354, w156768 hs b, w156768 hs c, w612142 hs d,
    w454538 (w851052 h) _ hs, w991797 h, mulVec_zero]
  module
theorem w176196 (h : v229830 D y₀) (w573381 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ v202846 D (w539019 D y₀ v₀ s₀) ↔ ∃ y ∈ w686899 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = w539019 D y v s := by
  have p : ∀ {y v s}, v229830 D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → (fun i => -((v132881 D ℂ *ᵥ w539019 D y v s) i).im) = y := fun a b c => by
    rw [(w175670 a b c).1]; funext i; simp [v337716, v508012]
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    refine ⟨y, (isPreconnected_connectedComponentIn.image (fun μ i => -((v132881 D ℂ *ᵥ μ) i).im) (by fun_prop)).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (F := w715738 D) ⟨_, _, _, h, w573381, hs, rfl⟩, p h w573381 hs⟩ ?_ ⟨_, q, p a b c⟩, v, b, s, c, rfl⟩
    rintro _ ⟨_, q, rfl⟩
    obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    exact (congrArg (v229830 D) (p a b c)).mpr a
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    refine ((isPreconnected_connectedComponentIn.prod ((G D ℝ 1).convex.isPreconnected.prod
      ((G D ℂ 2).restrictScalars ℝ).convex.isPreconnected)).image (fun t => w539019 D t.1 t.2.1 t.2.2)
      (Continuous.continuousOn ?_)).subset_connectedComponentIn ⟨(y₀, v₀, s₀), ⟨mem_connectedComponentIn h, w573381, hs⟩, rfl⟩ ?_
        ⟨(y, v, s), ⟨a, b, c⟩, rfl⟩
    · unfold w539019 ad; fun_prop
    · rintro _ ⟨t, q, rfl⟩
      exact ⟨_, _, _, w686899.v451400 q.1, q.2.1, q.2.2, rfl⟩
theorem w588369 {X : v460876 g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ w499241 g, w040329 τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have w694113 : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : w810138.w300491 g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at w694113; exact congrFun (congrFun w694113 k) l
  rw [w040329, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp
theorem w318737 (l : v804937) {τ τ' : w810138.w300491 g} (h : τ ∈ w499241 g) (h' : τ' ∈ w499241 g) (c : w040329 τ * w040329 τ' = w040329 τ' * w040329 τ) : τ = τ' := by
  obtain ⟨a, -, b, -⟩ := (l g).1 τ h
  obtain ⟨a', -, b', -⟩ := (l g).1 τ' h'
  refine (l g).2.1 h h' (sub_eq_zero.1 ((b.add b').isUnit.mul_right_eq_zero.1 ?_))
  simp only [w810138.w814766]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (c - a + a')
theorem w211988 {a b : Type} : Function.Injective (v708981 : Matrix a b ℝ → _) := map_injective ofReal_injective
theorem w203413 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : v708981 (A * B) = v708981 A * v708981 B :=
  Matrix.map_mul (f := ofRealHom)
theorem w399674 (l : v804937) (M : w819929) (w654583 : w907858) (w882884 : w781981) : InjOn w228282.w779923 (w982834 g r) := fun T h T' h' e => by
  rw [(w882884 g r T h).2.2.1, (w882884 g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : v918804 T = v918804 T' := (l g).2.1 h.2 h'.2 (w211988 e.2.1)
  have b : w340883 T = w340883 T' := Matrix.ext fun i j => by simpa [v708981] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, sub_left_inj] at c
  rw [← ((w654583 g r).1 T h).1, ← ((w654583 g r).1 T' h').1, a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) c]

namespace w886607
variable (k : w886607 D g r)
theorem w684919 (h : v229830 D y) (p : ∀ j, w704041 D y (v508012 ℝ (k.χ j))) : ∃ τ ∈ w499241 g, w040329 τ = (2 : ℝ) • k.a ℝ y := by
  have e : ∀ j, ∀ u ∈ G D ℝ 1, k.a ℝ y *ᵥ w246276 ℝ (k.E j) *ᵥ u = w246276 ℝ (k.E j) *ᵥ ad D.L ℝ y *ᵥ u := fun j u q => by
    rw [k.w712124 _ q, w629530 h, (w899749 h.1).1, zero_smul, sub_zero]
  refine w588369 (k.ext1 fun j u q => ?_) (PosDef.of_dotProduct_mulVec_pos ?_ fun u z => ?_)
  · have := congrArg (w246276 ℝ (k.E j) *ᵥ ·) (h.2.2.1.choose_spec u q).1
    simp only [← mulVec_mulVec, smul_mulVec, mulVec_smul, pow_two, e j _ q, e j _ (w361513 (j := 0) h.1 q), neg_mulVec, one_mulVec,
      mulVec_neg] at this ⊢
    linear_combination (norm := module) this
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    have := k.w900765 (w851052 h) y
    simp only [w238469, two_smul, transpose_neg, transpose_mul, transpose_add, J_transpose] at this ⊢
    linear_combination (norm := noncomm_ring) this + this
  · obtain ⟨j, c⟩ : ∃ j, w246276 ℝ (k.F j) *ᵥ u ≠ 0 := by_contra fun c => z (by
      rw [← k.v814383 u]; exact Finset.sum_eq_zero fun j _ => by rw [not_not.1 fun q => c ⟨j, q⟩, mulVec_zero])
    rw [star_trivial, ← k.v814383 u, sum_dotProduct]
    simp only [neg_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, e _ _ (k.w567507 u), dotProduct_neg, dotProduct_smul,
      dotProduct_sum, k.w960014, smul_ite, smul_zero, neg_ite, neg_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_neg, neg_neg, (w452417 (k.w567507 u)).2.1,
      (w452417 (w361513 (j := 0) h.1 (k.w567507 u))).2.1]
    refine Finset.sum_pos' (fun i _ => mul_nonneg two_pos.le ?_) ⟨j, Finset.mem_univ j, mul_pos two_pos (p j _ (k.w567507 u) c)⟩
    by_cases c : w246276 ℝ (k.F i) *ᵥ u = 0
    exacts [by simp [c, -mulVec_mulVec], (p i _ (k.w567507 u) c).le]
variable {R : Type} [Field R] [CharZero R] (S : v405171 D k.χ) (M : w819929)
theorem w431059 (x : w295602 n R) : k.ρ R M x = v602622 (-w731930 D R (v132881 D R *ᵥ x)) (k.a R (v132881 D R *ᵥ x)) (k.v R (w047994 D R *ᵥ x)) (k.s R (w260135 D R *ᵥ x)) := by
  rw [w172778, v604374, v863990, v310244]; rfl
theorem w640841 {c : R} {a v S x} : v602622 c a v S = k.ρ R M x ↔ (r = 0 ∨ c = -w731930 D R x) ∧ a = k.a R x ∧ v = k.v R x ∧ S = k.s R x :=
  ((M g r).1 R _ _ 0 _ _ _ _ _ _).2.1
theorem w297549 {x y : w295602 n R} : k.ρ R M y = k.ρ R M x ↔ (r = 0 ∨ -w731930 D R y = -w731930 D R x) ∧ k.a R y = k.a R x ∧ k.v R y = k.v R x ∧
    k.s R y = k.s R x := k.w640841 M
theorem w468430 {x : w295602 n R} (h : x ∈ G D R 2) : k.ρ R M x = v602622 0 0 0 (k.s R x) := by simp [k.w431059, w730162 h, w731930]
include S
theorem w780071 : r = 0 ∨ w731930 D R (v508012 R D.w) = 1 :=
  S.imp And.left fun q => (w282420 (Rat.castHom R) _).symm.trans (by rw [q.2.1, map_one])
theorem w661122 : k.a R (v508012 R D.w) = 0 := k.ext1 fun j u q => by
  rw [k.w712124 _ q, (k.w780071 S).resolve_left j.pos.ne', (w899749 w579066).1, ← W, w306240.1 q]; simp
theorem v233583 (w654583 : w907858) (w882884 : w781981) (h : v229830 D y) (w573381 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) {τ : w810138.w300491 g} (t : τ ∈ w499241 g)
    (e : w040329 τ = (2 : ℝ) • k.a ℝ y) : ∃ T ∈ w982834 g r, v918804 T = τ ∧ w340883 T = k.v ℝ v ∧ w228282.w779923 T = (2 * I) • k.ρ ℂ M (w539019 D y v s) := by
  obtain ⟨a, b, c, d, -⟩ := (w654583 g r).2.1 τ t (k.v ℝ v) (k.s ℂ s) (isSymm_diagonal _)
  obtain ⟨w085608, f1, f2⟩ := w175670 h w573381 hs
  have w253539 := v801397 (k := 0) h.1
  have v1 := v801397 w573381
  have e1 : v708981 (w040329 τ) = (2 : ℂ) • k.a ℂ (v337716 y) := by rw [e, two_smul, two_smul, ← map_add, ← map_add]; exact (k.w599469 ofRealHom _).trans (congrArg _ (funext fun _ => ofReal_add _ _))
  have e2 : v708981 (k.v ℝ v) = k.v ℂ (v337716 v) := k.w703670 ofRealHom v
  have w694113 : k.v ℂ (ad D.L ℂ (v337716 y) *ᵥ v337716 v) = k.a ℂ (v337716 y) * k.v ℂ (v337716 v) := by
    rw [k.w275061, ← k.v863990 (v337716 y), (w899749 w253539).2.1, w991797 h]; simp
  refine ⟨_, a, b, c, ?_⟩
  rw [(w882884 g r _ a).2.2.1, b, c, d, ← map_smul (k.ρ ℂ M), k.w431059, mulVec_smul, mulVec_smul, mulVec_smul, w085608, f1, f2,
    ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1, w203413, show v708981 (w601501 _ _) = w601501 (v708981 _) (v708981 _) from w448506 ofRealHom _ _, w203413, e1, e2]
  simp only [map_smul, map_sub, map_add, k.w661122 S, w694113, k.w475068 (w851052 h) (v337716 v), w148651, w334558 v1, w601501, Matrix.smul_mul, Matrix.mul_smul,
    transpose_smul]
  refine ⟨(k.w780071 (R := ℂ) S).imp_right fun q => ?_, ?_, ?_, ?_⟩
  · rw [w731930, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← w731930, ← w731930, q, w991797 h]; simp only [smul_eq_mul]; ring
  all_goals match_scalars <;> ring_nf <;> simp
variable {L' : w148367 m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : v393366 D L' α β) (h : v229830 D y₀)
include A h
theorem inj (x : w295602 n ℚ) (e : k.ρ ℚ M x = 0) (q : α *ᵥ x = 0) : x = 0 := by
  suffices t : x ∈ G D ℚ 0 ∧ ad D.L ℚ x = 0 by
    have z : ad D.L ℝ (v508012 ℝ x) = 0 := (w600122 (Rat.castHom ℝ) x).symm.trans (by rw [t.2, Matrix.map_zero _ (map_zero _)])
    exact funext fun i => Rat.cast_eq_zero.1 (congrFun (A.w684624 (d := v508012 ℝ x) h (w498036 (Rat.castHom ℝ) t.1)
      (A.w331445.2 (by rw [z, mul_zero])) (by simp [w891079, z]) (by simp [w891079, z])) i)
  obtain ⟨-, w⟩ | ⟨w575353, -, N, p⟩ := S
  · exact ⟨v887234 w x, w231635 fun u => ((A.w708359 (v887234 w x)).1 q u (v887234 w u)).trans (zero_mulVec u).symm⟩
  obtain ⟨c, e0, e1, e2⟩ := (k.w297549 M).1 (e.trans (map_zero (k.ρ ℚ M)).symm)
  rw [map_zero] at e0 e1 e2
  have c : w731930 D ℚ x = 0 := by simpa [w731930] using c.resolve_left w575353
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero w575353)
  have u : ∀ z, w246276 ℚ (k.E j) *ᵥ z = 0 → w047994 D ℚ *ᵥ z = 0 := fun z a => by
    simpa [a, -mulVec_mulVec] using (k.w748142 (i := j) (j := j) z).symm
  have w838305 : w260135 D ℚ *ᵥ x = 0 := funext fun i => by
    obtain ⟨j, j', p⟩ := p i
    have := fun j => (diagonal_apply_eq _ j).symm.trans (congrFun (congrFun e2 j) j)
    rw [p (w260135 D ℚ *ᵥ x), ← w457702 (k.χ j), ← w457702 (k.χ j'), this, this]; simp
  have x0 : x ∈ G D ℚ 0 := by
    rw [← v989340 (D := D) x, w838305, u x (funext fun i => congrFun (congrFun e1 i) j), add_zero, add_zero]; exact v674970 x
  refine ⟨x0, w231635 fun z => ?_⟩
  have := k.w712124 (j := j) x (v881710 z)
  rw [e0, c, (w899749 x0).1, zero_smul, sub_zero, zero_mulVec] at this
  rw [← v989340 (D := D) z, mulVec_add, mulVec_add, (A.w708359 x0).1 q _ (v674970 z), w454538 (w851052 h) _ (w066881 z), c, ← (w452417 (w361513 x0 (v881710 z))).2.1,
    u _ this.symm]
  simp
theorem w131629 {x x' : w295602 n R} (e : k.ρ R M x = k.ρ R M x') (q : w246276 R α *ᵥ x = w246276 R α *ᵥ x') : x = x' :=
  sub_eq_zero.1 (w967535 fun φ => k.inj S M A h _ (by
    rw [← sub_eq_zero, ← map_sub, ← k.w638927] at e
    rw [← k.w638927, ← Matrix.map_zero φ φ.map_zero, ← e]
    exact (Finset.sum_congr rfl fun i _ => (w000817 φ _ _).symm).trans (map_sum φ.mapMatrix _ _).symm)
    (by rw [← w783970, mulVec_sub, q, sub_self]; exact funext fun _ => φ.map_zero))
theorem rel (l : v804937) (w654583 : w907858) (w882884 : w781981) (p : ∀ j, w704041 D y₀ (v508012 ℝ (k.χ j))) (w573381 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ v202846 D (w539019 D y₀ v₀ s₀) ↔ ∃ x ∈ w982834 g r ×ˢ w581521.v202846 L' (w246276 ℝ α *ᵥ y₀), v337716 x.2 = I • w246276 ℂ α *ᵥ μ ∧
      w228282.w779923 x.1 = (2 * I) • k.ρ ℂ M μ := by
  have c : ∀ y, v337716 (w246276 ℝ α *ᵥ y) = w246276 ℂ α *ᵥ v337716 y := fun y => by rw [w801708, ← w310194 ofRealHom]; rfl
  have f : ∀ {y v s}, v229830 D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → v337716 (w246276 ℝ α *ᵥ y) = I • w246276 ℂ α *ᵥ w539019 D y v s := fun a b d => by
    rw [← A.w551844 (R := ℂ), ← mulVec_mulVec, (w175670 a b d).1, mulVec_sub, mulVec_smul, mulVec_smul, A.w661122, c]; simp [smul_smul]
  rw [w176196 h w573381 hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, a, v, b, s, d, rfl⟩
    obtain ⟨τ, t, e⟩ := k.w684919 (w686899.v451400 a) fun j => (A.w265582 h a).1 _ (p j)
    obtain ⟨T, q, -, -, u⟩ := k.v233583 S M w654583 w882884 (w686899.v451400 a) b d t e
    exact ⟨(T, _), ⟨q, A.v357690 h a⟩, f (w686899.v451400 a) b d, u⟩
  rintro ⟨⟨T, z⟩, ⟨q, o⟩, e1, e2⟩
  obtain ⟨y, a, rfl, u⟩ := A.w069986 h o
  have hy := w686899.v451400 a
  have w253539 := v801397 (k := 0) hy.1
  obtain ⟨τ, t, e⟩ := k.w684919 hy fun j => u.1 _ (p j)
  obtain ⟨v, b, b'⟩ : ∃ v ∈ G D ℝ 1, k.v ℝ v = k.v ℝ fun i => (((2 * I) • μ) i).im := ⟨_, v881710 _, k.v863990 _⟩
  obtain ⟨s, d, d'⟩ : ∃ s ∈ G D ℂ 2, (I / 2) • ad D.L ℂ (v337716 v) *ᵥ ad D.L ℂ (v337716 y) *ᵥ v337716 v + s = w260135 D ℂ *ᵥ μ :=
    ⟨_, sub_mem (w066881 μ) (Submodule.smul_mem _ _ (w361513 (j := 1) (k := 1) (v801397 b) (w361513 (j := 0) (k := 1) w253539 (v801397 b)))), add_sub_cancel _ _⟩
  obtain ⟨T', q', t1, t2, w694113⟩ := k.v233583 S M w654583 w882884 hy b d t e
  refine ⟨y, a, _, b, _, d, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) 
    (k.w131629 (x := (2 * I) • μ) (x' := (2 * I) • w539019 D y v s) S M A h ?_ ?_)⟩
  swap
  · rw [mulVec_smul, mulVec_smul, mul_smul, mul_smul, ← e1, ← f hy b d]
  rw [← map_smul] at e2 w694113
  obtain ⟨a0, a1, a2, -⟩ := (k.w640841 M).1 ((w882884 g r T q).2.2.1.symm.trans e2)
  obtain ⟨w277002, w747348, w583709, -⟩ := (k.w640841 M).1 ((w882884 g r T' q').2.2.1.symm.trans w694113)
  have g1 : v918804 T = τ := w318737 l q.2 t (w211988 (by
    have := k.w223898 (v132881 D ℂ *ᵥ (2 * I) • μ - (2 : ℂ) • v337716 y) (v337716 y)
    rw [(A.w708359 (sub_mem (v674970 _) (Submodule.smul_mem _ _ w253539))).1 (by
      rw [mulVec_sub, mulVec_mulVec, A.w551844, mulVec_smul, mulVec_smul, mul_smul, ← e1, c, sub_self]) _ w253539, map_zero, map_sub, k.v604374,
      two_smul ℂ (v337716 y), map_add, ← show v708981 (k.a ℝ y) = k.a ℂ (v337716 y) from k.w599469 ofRealHom y] at this
    rw [w203413, w203413, a1, e, two_smul ℝ, show v708981 (k.a ℝ y + k.a ℝ y) = v708981 _ + v708981 _ from Matrix.map_add _ ofReal_add _ _]
    linear_combination (norm := noncomm_ring) -this - this))
  have g2 : w340883 T = w340883 T' := by
    rw [t2, b']
    ext i j
    have := congrArg im (congrFun (congrFun a2 i) j)
    generalize (2 * I) • μ = ν at this ⊢
    simpa [v708981, w886607.v, w246276, mulVec, dotProduct] using this
  refine (k.w297549 M).2 ⟨a0.elim .inl fun a0 => w277002.imp_right a0.symm.trans, by rw [← a1, ← w747348, g1, t1],
    by rw [← a2, ← w583709, g1, g2, t1], ?_⟩
  rw [map_smul, map_smul, ← k.v310244, ← k.v310244 (w539019 _ _ _ _), (w175670 hy b d).2.2, d']
end w886607

theorem w511438 (l : v804937) (M : w819929) (w654583 : w907858) (w882884 : w781981) (sp : w234091.w833556) (pd : w234091.v499387) : w420961 := by
  rintro n D _ ⟨y₀, v₀, s₀, h, w573381, hs, rfl⟩
  obtain ⟨m, L', α, β, A⟩ := v179057 D
  obtain ⟨r, _, p, S⟩ := w344779 h
  obtain ⟨g, k, rfl⟩ := w890289 h _ p
  obtain ⟨w878712, ρ, π, sg⟩ := sp g
  obtain ⟨E, e, pr⟩ := pd w878712 ⟨m, L', _, A.w715738 h⟩
  have c : ∀ x i j, k.ρ ℚ M x (w228282.w694113 g r (.inl i)) (w228282.w694113 g r (.inr (.inr j))) = (w246276 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [w886607.ρ, w886607.ρ₀, v602622, w228282.w683382, w886607.v]
  have c' : ∀ (v : Fin r → w295602 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (w228282.w694113 g r (.inl i)) (w228282.w694113 g r (.inr (.inr j)))) =
      ∑ j, w246276 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨g, r, ⟨_, w878712, E, ρ, π, e, sg, pr⟩, D.u.map (k.s ℚ), ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ w982834 g r ×ˢ w581521.v202846 L' (w246276 ℝ α *ᵥ y₀) ∧ v337716 x.2 = I • w246276 ℂ α *ᵥ μ ∧ w228282.w779923 x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.w110904 M (w851052 h) x⟩, ⟨A.v301926, k.inj S M A h, ?_, fun x q => (A.w708359 (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.w567507 u, (c' _).trans (k.v814383 u)⟩⟩, fun s q d i => ?_⟩⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.w468430 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.w468430 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.w900765 (w851052 h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (w228282.v599993 g r), ← w457702 D.w, k.w431059, w228282.v599993,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.w640841 M).2 ⟨(k.w780071 (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [w172778, q]; simp [w731930]
    · simp [w899749 w579066, k.w661122 S]
  · have := k.rel (μ := μ) S M A h l w654583 w882884 p w573381 hs
    rw [show ∑ i, μ i • w228282.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.w638927 M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (w399674 l M w654583 w882884 q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.w748142, w452417 (a j), w452417 (b j), -mulVec_mulVec] using
      congrArg (w246276 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (w730162 q).2.2, (w899749 (v887234 w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.w468430 M q, v602622, w228282.w683382, w886607.s, w730162 q, w457702] using d (w228282.w694113 g r (.inr (.inl j))) (w228282.w694113 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem w280734 (a : w481439) (y : w281848) : w420961 := w511438 a.G.f.w079153 a.l.w057649 a.l.w176739 a.l.w751528 y.w728920 y.pd
end w175273.S
