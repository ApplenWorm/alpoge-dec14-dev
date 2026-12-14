import P.M13913

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.LT.M
open Matrix Complex Polynomial NormedSpace
open scoped ComplexOrder
variable {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] {E : IntermediateField ℚ ℂ}

def w199037 (σ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := σ.trans starRingAut
open scoped Matrix.Norms.Operator in
theorem w812465 {𝕂 : Type} [RCLike 𝕂] {φ : Matrix ι μ 𝕂} {A : Matrix μ μ 𝕂} {B : Matrix ι ι 𝕂} (h : φ * A = B * φ) :
    φ * exp A = exp B * φ := by
  have p : ∀ s : ℕ, φ * A ^ s = B ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  refine ((exp_series_hasSum_exp' (𝕂 := 𝕂) A).map (Matrix.addMonoidHomMulLeft φ)
    (continuous_const.matrix_mul continuous_id)).unique (((exp_series_hasSum_exp' (𝕂 := 𝕂) B).map
      (Matrix.addMonoidHomMulRight φ) (continuous_id.matrix_mul continuous_const)).congr_fun fun s => ?_)
  simp [p]
open scoped Matrix.Norms.Operator in
theorem w681559 (A : Matrix μ μ ℝ) : (exp A).map ofReal = exp (A.map ofReal) :=
  map_exp ofRealHom.mapMatrix (continuous_id.matrix_map continuous_ofReal) A
theorem w597172 {T : Type} [Fintype T] {v w : T → ℂ} (h : ∀ t u, v t = v u → w t = w u) : ∃ p : ℂ[X], ∀ t, p.eval (v t) = w t := by
  classical
  obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff (f := v) w).1 h
  exact ⟨Lagrange.interpolate (Finset.univ.image v) id f, fun t => Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
    (Finset.mem_image_of_mem v (Finset.mem_univ t))⟩
theorem v467982 {R : Type} [Field R] [Algebra R ℂ] {a c : Matrix μ μ R} {p : ℂ[X]}
    (h : c.map (algebraMap R ℂ) = aeval (a.map (algebraMap R ℂ)) p) : c ∈ Algebra.adjoin R {a} := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap R ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap R ℂ).injective)
  have : c = ∑ k ∈ Finset.range (p.natDegree + 1), φ (p.coeff k) • a ^ k := Matrix.ext fun i j => by
    refine (LinearMap.congr_fun e _).symm.trans ((congrArg φ (congrFun₂ (h.trans (aeval_eq_sum_range _)) i j)).trans ?_)
    simp only [Matrix.sum_apply, map_sum, Matrix.smul_apply, ← Matrix.map_pow, map_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact this ▸ sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton R a) k) _
open Classical in
theorem w086941 {R : Type} [Field R] (M : Matrix μ μ R) : ∃ (P Q : Matrix μ μ R) (D : μ → R), P.det ≠ 0 ∧ Q.det ≠ 0 ∧
    M = P * diagonal D * Q := by
  obtain ⟨L, L', D, h⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  exact ⟨_, _, D, by simp, by simp, h⟩
open Classical in
theorem w341775 {R : Type} [Field R] {P Q : Matrix μ μ R} (a : P.det ≠ 0) (b : Q.det ≠ 0) (D : μ → R) :
    (P * diagonal D * Q).rank = ∑ i, if D i = 0 then 0 else 1 := by
  rw [rank_mul_eq_left_of_det_ne_zero _ _ b, rank_mul_eq_right_of_det_ne_zero _ _ a, rank_diagonal, Fintype.card_subtype,
    Finset.card_filter]
  simp only [ite_not]
theorem w112382 {R S : Type} [Field R] [Field S] (f : R →+* S) (M : Matrix μ μ R) : (M.map f).rank = M.rank := by
  obtain ⟨P, Q, D, a, b, rfl⟩ := w086941 M
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero f), w341775 a b, w341775 (P := P.map f) (Q := Q.map f)
    ((f.map_det P).symm.trans_ne
    ((_root_.map_ne_zero f).2 a)) ((f.map_det Q).symm.trans_ne ((_root_.map_ne_zero f).2 b))]
  exact Finset.sum_congr rfl fun i _ => by by_cases q : D i = 0 <;> simp [q]
theorem w003892 {T : Type} [Fintype T] [DecidableEq T] (X : T → Matrix ι ι ℂ) : (blockDiagonal X).rank = ∑ t, (X t).rank := by
  choose P Q D a b e using fun t => w086941 (X t)
  obtain rfl := funext e
  rw [blockDiagonal_mul, blockDiagonal_mul, blockDiagonal_diagonal, w341775 (by simp [Finset.prod_eq_zero_iff, a])
    (by simp [Finset.prod_eq_zero_iff, b]), Fintype.sum_prod_type_right]
  simp only [w341775 (a _) (b _)]

variable {β : Matrix ι μ ℂ} {γ : Matrix μ ι ℂ} {X X' Y : (ℂ ≃+* ℂ) → Matrix ι ι ℂ} {a c c' : Matrix μ μ ℂ} {α : ℂ}
variable (β X c) in
def Q : Prop := ∀ σ : ℂ ≃+* ℂ, β.map σ * c = X σ * β.map σ
namespace Q
theorem v122109 : Q β (fun _ => 1) 1 := fun _ => by simp
theorem v665726 : Q β (fun _ => 0) 0 := fun _ => by simp
theorem v078602 {κ : Type} [Fintype κ] {X : κ → _} {c : κ → _} (h : ∀ k, Q β (X k) (c k)) (w : κ → ℂ) :
    Q β (fun σ => ∑ k, w k • X k σ) (∑ k, w k • c k) := fun σ => by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h _ σ]
theorem v343061 {c : Matrix μ μ ℚ} {X : Matrix ι ι ℂ} (h : β * c.map (Rat.cast : ℚ → ℂ) = X * β) : Q β (fun σ => X.map σ) (c.map (Rat.cast : ℚ → ℂ)) :=
  fun σ => by rw [← Matrix.map_mul, ← h, Matrix.map_mul]; exact congrArg _ (Matrix.ext fun _ _ => (map_ratCast σ _).symm)
variable (h : Q β X c)
include h
theorem congr (e : ∀ σ, X σ = X' σ) : Q β X' c := fun σ => e σ ▸ h σ
theorem smul (w : ℂ) : Q β (fun σ => w • X σ) (w • c) := fun σ => by rw [Matrix.mul_smul, h, Matrix.smul_mul]
theorem v480196 : Q β (fun σ => -X σ) (-c) := fun σ => by rw [Matrix.mul_neg, h, Matrix.neg_mul]
theorem exp : Q β (fun σ => exp (X σ)) (exp c) := fun σ => w812465 (h σ)
theorem star : Q β (fun σ => (X (w199037 σ)).map star) (c.map star) := fun σ => by
  have := congrArg (·.map (starRingEnd ℂ)) (h (w199037 σ))
  simp only [Matrix.map_mul] at this
  rwa [show (β.map (w199037 σ)).map (starRingEnd ℂ) = β.map σ from Matrix.ext fun _ _ => star_star _] at this
variable (h' : Q β X' c')
include h'
theorem mul : Q β (fun σ => X σ * X' σ) (c * c') := fun σ => by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Matrix.mul_assoc]
theorem add : Q β (fun σ => X σ + X' σ) (c + c') := fun σ => by rw [Matrix.mul_add, h, h', Matrix.add_mul]
theorem v121055 : Q β (fun σ => X σ - X' σ) (c - c') := fun σ => by rw [Matrix.mul_sub, h, h', Matrix.sub_mul]
omit h h' in
theorem aeval {w : (ℂ ≃+* ℂ) → ℂ} (h : Q β (fun σ => w σ • 1) c) (p : ℂ[X]) : Q β (fun σ => p.eval (w σ) • 1) (aeval c p) := by
  induction p using Polynomial.induction_on with
  | C b => simpa [Algebra.algebraMap_eq_smul_one] using v122109.smul b
  | add p q u v => simpa [add_smul] using u.add v
  | monomial n b u => simpa [pow_succ, ← mul_assoc, smul_smul, mul_comm (w _)] using u.mul h
end Q

variable {K : w032377 E}
theorem w032377.w145165 {t u} (h : ∀ x ∈ E, K.s t x = K.s u x) : t = u := by_contra fun d => by
  simpa [d, h _ (K.mem _).1, K.w141970] using K.w141970 t u
variable (K β γ) in
structure w196953 : Prop where
  w841755 : ∀ p q, β p q ∈ E
  w894435 : ∀ p q, γ p q ∈ E
  w774495 : ∀ t u, β.map (K.s t) * γ.map (K.s u) = if t = u then 1 else 0
  gb : ∑ t, (γ * β).map (K.s t) = 1
variable (K β Y) in
def w599178 : Matrix μ μ ℂ := ∑ t, (β.map (K.s t))ᴴ * Y (K.s t) * β.map (K.s t)
theorem w405450 (h : Q β X c) (h' : Q β X' c') : c'ᵀ * w599178 β Y K * c = w599178 β (fun σ => (X' (w199037 σ))ᵀ * Y σ * X σ) K := by
  simp only [w599178, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, h _]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ (X' _)ᵀ]
  exact congrArg (· * _) ((transpose_mul _ _).symm.trans ((congrArg transpose (h' (w199037 _))).trans (transpose_mul _ _)))
theorem w134968 : w599178 β X K + w599178 β X' K = w599178 β (fun σ => X σ + X' σ) K := by
  simp only [w599178, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
theorem w510280 : (w599178 β X K)ᴴ = w599178 β (fun σ => (X σ)ᴴ) K := by
  simp only [w599178, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
theorem w646448 (h : Q β X c) (e : ∀ σ, (X (w199037 σ))ᵀ * Y σ + Y σ * X σ = 0) : cᵀ * w599178 β Y K + w599178 β Y K * c = 0 := by
  have a := w405450 (Y := Y) (K := K) Q.v122109 h
  have b := w405450 (Y := Y) (K := K) h Q.v122109
  simp only [mul_one, transpose_one, one_mul] at a b
  rw [a, b, w134968]
  simp [e, w599178]
theorem w802607 {a b : Type} {M : Matrix a b ℂ} (m : ∀ p q, M p q ∈ E) {σ τ : ℂ ≃+* ℂ} (h : ∀ x ∈ E, σ x = τ x) : M.map σ = M.map τ :=
  Matrix.ext fun p q => h _ (m p q)
theorem w936330 {a b d : Type} [Fintype b] {M : Matrix a b ℂ} {N : Matrix b d ℂ} (m : ∀ p q, M p q ∈ E) (n : ∀ p q, N p q ∈ E) (p q) :
    (M * N) p q ∈ E := sum_mem fun _ _ => mul_mem (m _ _) (n _ _)
theorem w032377.w661940 {a b : Type} {M : Matrix a b ℂ} (m : ∀ p q, M p q ∈ E) :
    ∃ c : Matrix a b ℚ, c.map (Rat.cast : ℚ → ℂ) = ∑ t, M.map (K.s t) := by
  choose c h using fun p q => K.rat _ (m p q)
  exact ⟨of c, Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact (h p q).symm⟩
namespace w196953
variable (f : w196953 β γ K)
include f
theorem v122109 (σ : ℂ ≃+* ℂ) : β.map σ * γ.map σ = 1 := by
  obtain ⟨t, a⟩ := K.w511153 σ
  rw [w802607 f.w841755 a, w802607 f.w894435 a, f.w774495, if_pos rfl]
theorem w683382 (h : Q β X c) (σ) : X σ = β.map σ * c * γ.map σ := by rw [h, Matrix.mul_assoc, f.v122109, mul_one]
theorem eq (h : Q β X c) : c = ∑ t, γ.map (K.s t) * X (K.s t) * β.map (K.s t) := by
  simp only [Matrix.mul_assoc, ← h _]
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul, ← Finset.sum_mul, f.gb, one_mul]
theorem ext (h : Q β X c) (h' : Q β X' c') (e : ∀ σ, X σ = X' σ) : c = c' := (f.eq (h.congr e)).trans (f.eq h').symm
theorem ext' (h : Q β X c) (h' : Q β X' c') (e : ∀ t, X (K.s t) = X' (K.s t)) : c = c' := by
  simp only [f.eq h, f.eq h', e]
theorem inj (h : Q β X c) (h' : Q β X' c') (e : c = c') (σ) : X σ = X' σ := by rw [f.w683382 h, f.w683382 h', e]
theorem v054334 (W : Fin K.d → Matrix ι ι ℂ) (t) :
    β.map (K.s t) * ∑ u, γ.map (K.s u) * W u * β.map (K.s u) = W t * β.map (K.s t) := by
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, f.w774495]
  rw [Finset.sum_eq_single t (fun u _ d => by simp [d.symm]) (by simp), if_pos rfl, one_mul]
theorem mk' (h : ∀ t, ∃ W : Matrix ι ι ℂ, β.map (K.s t) * c = W * β.map (K.s t)) : Q β (fun σ => β.map σ * c * γ.map σ) c :=
  fun σ => by
    obtain ⟨t, a⟩ := K.w511153 σ
    obtain ⟨W, e⟩ := h t
    simp only [w802607 f.w841755 a, w802607 f.w894435 a, e, Matrix.mul_assoc W, f.v122109, Matrix.mul_one]
theorem w965849 (W : Fin K.d → Matrix ι ι ℂ) : ∃ c X, Q β X c ∧ ∀ t, X (K.s t) = W t :=
  ⟨_, _, f.mk' fun t => ⟨_, f.v054334 W t⟩, fun t => by simp only [f.v054334, Matrix.mul_assoc (W t), f.v122109, mul_one]⟩
theorem ex (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → X σ = X τ) : Q β X (∑ u, γ.map (K.s u) * X (K.s u) * β.map (K.s u)) := fun σ => by
  obtain ⟨t, a⟩ := K.w511153 σ
  rw [w802607 f.w841755 a, e _ _ a, f.v054334 fun u => X (K.s u)]
theorem w285861 (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → X σ = X τ) (s : ∀ σ, (X (w199037 σ)).map star = X σ) :
    ∃ c : Matrix μ μ ℝ, Q β X (c.map ofReal) :=
  ⟨_, (Matrix.ext fun p q => (conj_eq_iff_re.1 (congrFun₂ (f.ext (f.ex e).star (f.ex e) s) p q)).symm :
    _ = (Matrix.map _ re).map ofReal) ▸ f.ex e⟩
theorem w200996 {X : Matrix ι ι ℂ} (m : ∀ p q, X p q ∈ E) : ∃ c : Matrix μ μ ℚ, β * c.map (Rat.cast : ℚ → ℂ) = X * β := by
  obtain ⟨c, h⟩ := K.w661940 (w936330 (w936330 f.w894435 m) f.w841755)
  simp only [Matrix.map_mul] at h
  exact ⟨c, h ▸ f.ex (X := fun σ => X.map σ) (fun _ _ => w802607 m) (RingEquiv.refl ℂ)⟩
theorem trace (h : Q β X c) : c.trace = ∑ t, (X (K.s t)).trace := by
  rw [f.eq h, trace_sum]
  simp only [trace_mul_comm _ (β.map _), ← Matrix.mul_assoc, f.v122109, one_mul]
theorem v301926 (h : Q β X c) : c.rank = ∑ t, (X (K.s t)).rank := by
  let B : Matrix (ι × Fin K.d) μ ℂ := of fun p q => K.s p.2 (β p.1 q)
  let Γ : Matrix μ (ι × Fin K.d) ℂ := of fun q p => K.s p.2 (γ q p.1)
  have a : B * c = (blockDiagonal fun t => X (K.s t)) * B := Matrix.ext fun p q => (congrFun₂ (h (K.s p.2)) p.1 q).trans (by
    simp [B, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type])
  have b : B * Γ = 1 := Matrix.ext fun p q => (congrFun₂ (f.w774495 p.2 q.2) p.1 q.1).trans (by
    split_ifs with d <;> simp [one_apply, Prod.ext_iff, d])
  have d : Γ * B = 1 := Eq.trans (Matrix.ext fun p q => by
    simp [B, Γ, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]) f.gb
  rw [← w003892]
  refine le_antisymm ?_ ?_
  · rw [← one_mul c, ← d, Matrix.mul_assoc, a]; exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
  · rw [← mul_one (blockDiagonal _), ← b, ← Matrix.mul_assoc, ← a]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
theorem w166942 (t) : (γ.map (K.s t))ᴴ * w599178 β Y K * γ.map (K.s t) = Y (K.s t) := by
  simp only [w599178, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, f.w774495]
  rw [Finset.sum_eq_single t (fun u _ d => by simp [d]) (by simp), if_pos rfl, mul_one, ← Matrix.mul_assoc, ← conjTranspose_mul,
    f.v122109, conjTranspose_one, one_mul]
theorem w007445 (e : ∀ σ, X σ * Y σ = 1) : (∑ t, γ.map (K.s t) * X (K.s t) * (γ.map (K.s t))ᴴ) * w599178 β Y K = 1 := by
  rw [← f.gb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [w599178, Matrix.mul_sum, Matrix.mul_assoc, ← Matrix.mul_assoc (γ.map _)ᴴ, ← conjTranspose_mul, f.w774495]
  rw [Finset.sum_eq_single t (fun u _ d => by simp [d]) (by simp), if_pos rfl, conjTranspose_one, Matrix.one_mul,
    ← Matrix.mul_assoc (X _), e, Matrix.one_mul, Matrix.map_mul]
theorem w901610 {M : Matrix μ μ ℝ} {y : (ℂ ≃+* ℂ) → ι → ℂ} (e : M.map ofReal = w599178 β (fun σ => diagonal (y σ)) K) {v : μ → ℝ}
    (z : v ≠ 0) (p : ∀ (σ : ℂ ≃+* ℂ) p, (β.map σ *ᵥ (ofReal ∘ v)) p ≠ 0 → 0 < (y σ p).re) : 0 < v ⬝ᵥ M *ᵥ v := by
  have a : v ⬝ᵥ M *ᵥ v = (star (ofReal ∘ v) ⬝ᵥ M.map ofReal *ᵥ (ofReal ∘ v)).re := by simp [dotProduct, mulVec]
  obtain ⟨t, u⟩ : ∃ t, β.map (K.s t) *ᵥ (ofReal ∘ v) ≠ 0 := not_forall.1 fun u => z (funext fun i => ofReal_eq_zero.1 (by
    simpa [sum_mulVec, ← mulVec_mulVec, u] using (congrFun (congrArg (· *ᵥ (ofReal ∘ v)) f.gb) i).symm))
  obtain ⟨q, u⟩ := Function.ne_iff.1 u
  simp only [a, e, w599178, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec _ (β.map _)ᴴ, ← star_mulVec, re_sum]
  have k : ∀ (w d : ι → ℂ), (star w ⬝ᵥ diagonal d *ᵥ w).re = ∑ p, normSq (w p) * (d p).re := fun w d => by
    simp only [dotProduct, mulVec_diagonal, re_sum, Pi.star_apply, star_def, mul_left_comm, ← normSq_eq_conj_mul_self]
    simp [mul_comm]
  have n : ∀ t q, 0 ≤ normSq ((β.map (K.s t) *ᵥ (ofReal ∘ v)) q) * (y (K.s t) q).re := fun t q =>
    (eq_or_ne _ 0).elim (fun d => by rw [d]; simp) fun d => mul_nonneg (normSq_nonneg _) (p _ q d).le
  simp only [k]
  exact Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun q _ => n t q) ⟨t, Finset.mem_univ t, Finset.sum_pos' (fun q _ => n t q)
    ⟨q, Finset.mem_univ q, mul_pos (normSq_pos.2 u) (p _ q u)⟩⟩
variable (pr : ∀ σ τ : ℂ ≃+* ℂ, σ α = τ α → ∀ x ∈ E, σ x = τ x) (w342685 : Q β (fun σ => σ α • 1) a)
include pr w342685
theorem w067924 (e : c * a = a * c) : Q β (fun σ => β.map σ * c * γ.map σ) c := f.mk' fun t => ⟨_, by
  have g : ∀ u, a * γ.map (K.s u) = K.s u α • γ.map (K.s u) := fun u => by
    simp only [f.eq w342685, Matrix.sum_mul, Matrix.mul_assoc, f.w774495]
    rw [Finset.sum_eq_single u (fun u _ d => by simp [d]) (by simp)]; simp
  rw [← Matrix.mul_one (_ * c), ← f.gb, Matrix.mul_sum, Finset.sum_eq_single t (fun u _ d => ?_) (by simp), Matrix.map_mul,
    ← Matrix.mul_assoc]
  have := congrArg (β.map (K.s t) * · * γ.map (K.s u)) e
  simp only [Matrix.mul_assoc, g] at this
  simp only [← Matrix.mul_assoc, w342685 _, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul] at this
  rw [Matrix.map_mul, ← Matrix.mul_assoc, by_contra fun n => d (w032377.w145165 (pr _ _ (smul_left_injective ℂ n this))), Matrix.zero_mul]⟩
theorem v185148 (h : Q β X c) (e : ∀ t, ∃ w : ℂ, X (K.s t) = w • 1) : ∃ p : ℂ[X], c = aeval a p := by
  choose w e using e
  obtain ⟨p, k⟩ := w597172 (v := fun t => K.s t α) (w := w) fun t u d => congrArg w (w032377.w145165 (pr _ _ d))
  exact ⟨p, f.ext' h (w342685.aeval p) fun t => by rw [e, k]⟩
end w196953
theorem w212131 (K : w032377 E) (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ (m : ℕ) (β : Matrix ι (Fin m) ℂ), ∃ γ, w196953 β γ K := by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  refine ⟨_, of fun p j => if p = (o j).1 then K.a (o j).2 else 0, of fun j p => if p = (o j).1 then K.b (o j).2 else 0,
    fun p j => ?_, fun j p => ?_, fun t u => Matrix.ext fun p q => (o.sum_comp fun j => K.s t (if p = j.1 then K.a j.2 else 0) *
      K.s u (if q = j.1 then K.b j.2 else 0)).trans ?_, Matrix.ext fun j l => ?_⟩
  · rw [of_apply]; split_ifs; exacts [(K.mem _).1, zero_mem _]
  · rw [of_apply]; split_ifs; exacts [(K.mem _).2, zero_mem _]
  · by_cases d : q = p <;> simp [Fintype.sum_prod_type_right, apply_ite (K.s _), d, K.w141970] <;> split_ifs <;>
      simp_all [one_apply]
  · rw [one_apply, if_congr (o.apply_eq_iff_eq.symm.trans Prod.ext_iff) rfl rfl]
    by_cases d : (o l).1 = (o j).1 <;> simp [Matrix.sum_apply, mul_apply, apply_ite (K.s _), d, K.du, @eq_comm _ (o j).1 (o l).1]
theorem v418731 (K : w032377 E) (w706241 : ∃ a ∈ E, a.im ≠ 0) (s : ∀ a ∈ E, star a ∈ E) :
    ∃ α ∈ E, star α = -α ∧ ∀ σ τ : ℂ ≃+* ℂ, σ α = τ α → ∀ x ∈ E, σ x = τ x := by
  obtain ⟨b, m, n⟩ := w706241
  let ℓ := fun t => (K.s t).toRingHom.toRatAlgHom.toLinearMap ∘ₗ (1 - (starRingEnd ℂ).toRatAlgHom.toLinearMap) ∘ₗ E.val.toLinearMap
  obtain ⟨x, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun p : {p : Fin K.d × Fin K.d // p.1 ≠ p.2} =>
    LinearMap.eqLocus (ℓ p.1.1) (ℓ p.1.2)) fun ⟨⟨t, u⟩, d⟩ q => d (w032377.w145165 fun x k => by
      have e : ∀ x ∈ E, K.s t (x - star x) = K.s u (x - star x) := fun x k => q.ge (Submodule.mem_top (x := ⟨x, k⟩))
      have z : K.s u (b - star b) ≠ 0 := (_root_.map_ne_zero _).2 fun z => n (conj_eq_iff_im.1 (sub_eq_zero.1 z).symm)
      have e1 := e _ (mul_mem m (add_mem k (s x k)))
      rw [star_mul', star_add, star_star, add_comm (star x), ← sub_mul, map_mul, map_mul, e b m, map_add, map_add] at e1
      have e2 := e x k
      rw [map_sub, map_sub] at e2
      linear_combination (mul_left_cancel₀ z e1 + e2) / 2)
  have k := sub_mem x.2 (s _ x.2)
  refine ⟨_, k, by simp, fun σ τ e y l => ?_⟩
  obtain ⟨t, a⟩ := K.w511153 σ
  obtain ⟨u, b⟩ := K.w511153 τ
  obtain rfl : t = u := by_contra fun d => h ⟨(t, u), d⟩ ((a _ k).symm.trans (e.trans (b _ k)))
  rw [a y l, b y l]
end w581521.LT.M
