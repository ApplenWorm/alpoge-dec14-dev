module

public import P.M93892

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace w357961.v174784.w303464

structure w294455 (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure w294455.v874962 (τ τ' : w294455 C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem w348047 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))

omit [Fintype C] in
theorem w251793 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by simpa [one_apply] using h
  exact le_rfl

theorem w294455.w720210 (τ : w294455 C R) : ∃ f g, τ.v874962 τ f g := by
  classical
  exact ⟨1, 1, w251793, w251793, vecMul_one _, by simp⟩

theorem w294455.w682196 (τ τ' τ'' : w294455 C R) (h : ∃ f g, τ.v874962 τ' f g) (h' : ∃ f g, τ'.v874962 τ'' f g) :
    ∃ f g, τ.v874962 τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f' * f, g' * g, w348047 h'.col h.col, w348047 h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]

instance : Preorder (w294455 C R) where
  le τ τ' := ∃ f g, τ.v874962 τ' f g
  le_refl := w294455.w720210
  le_trans := w294455.w682196

theorem w294455.w623569 (τ : w294455 C R) : ∃ f g, τ.v874962 ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e) : c' = c).ge
  · ext c
    simp [vecMul_diagonal]

instance : OrderTop (w294455 C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := w294455.w623569

variable (r : w141786 C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

open Classical in
def v748064 (τ : ι → w294455 C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def v651521 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def v929462 (τ : ι → w294455 C R) : ℝ≥0 := r.N Prod.snd Prod.snd (v748064 τ)
def v034729 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (v748064 τ) (v651521 τ t))

theorem w730353 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) : v929462 r τ ≤ v034729 r τ t := w839742 r _ _ _ _ _

theorem w331665 (τ : ι → w294455 C R) : v034729 r τ (0 : Matrix κ ι ℚ) ≤ v929462 r τ := by
  classical
  refine v904578 r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [v651521]

theorem w412996 (τ : ι → w294455 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : v034729 r τ (s * t) ≤ v034729 r τ t := by
  classical
  refine v904578 r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
  · rintro (k | k) (l | l) h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
    · simp at h
    · exact (of_not_not fun e => h (by simp [e]) : k.2 = l.2).ge
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    ext k l
    simp [v651521, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

theorem w019531 (σ : κ → w294455 C R) (τ : ι → w294455 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : v034729 r τ (s * t) + v929462 r σ ≤ v929462 r τ + v034729 r σ s := by
  classical
  have h' : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).v874962 (σ k) f g := fun k i => by
    by_cases e : t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout : v651521 σ s * (of fun (x : κ × C) (y : ι × C) => t x.1 y.1 * f x.1 y.1 x.2 y.2) = v651521 τ (s * t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [v651521, of_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold v034729 v929462
  rw [← hout]
  refine w315646 r _ _ _ (of fun x y => t x.1 y.1 * g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e : t k i = 0
    · simp [v748064, mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [mul_apply] at this
      simp [v748064, mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem w100028 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    v748064 (Sum.elim τ τ') x y =
      fromBlocks (v748064 τ) 0 0 (v748064 τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h : k = i <;> simp [v748064, h]
  · simp [v748064]
  · simp [v748064]
  · by_cases h : k = i <;> simp [v748064, h]

theorem w384608 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) : v929462 r (Sum.elim τ τ') = v929462 r τ + v929462 r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine w989294 r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact w100028 τ τ'

theorem w495150 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : v034729 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (v748064 τ) (v651521 τ t)) (fromRows 0 (v651521 τ' w)) 0 (fromRows (v748064 τ') (v651521 τ' t'))) := by
  refine w989294 r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [w100028, v651521]

theorem w933482 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : v034729 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = v034729 r τ t + v034729 r τ' t' ∧
      v034729 r τ t + v034729 r τ' t' ≤ v034729 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : (fromRows 0 (v651521 τ' (0 : Matrix κ ι' ℚ)) : Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [v651521]
  rw [w495150, w495150, h0]
  exact r.block _ _ _ _ _ _ _

def v725453 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) : ℝ≥0 := v034729 r τ t - v929462 r τ

theorem w076165 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) : (v725453 r τ t : ℝ) = v034729 r τ t - v929462 r τ :=
  NNReal.coe_sub (w730353 r τ t)

theorem w910305 (τ : ι → w294455 C R) : v725453 r τ (0 : Matrix κ ι ℚ) = 0 := tsub_eq_zero_of_le (w331665 r τ)

theorem w595774 (σ : κ → w294455 C R) (τ : ι → w294455 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : v725453 r τ (s * t) ≤ v725453 r σ s ∧ v725453 r τ (s * t) ≤ v725453 r τ t := by
  refine ⟨?_, tsub_le_tsub_right (w412996 r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (w019531 r σ τ s t h)
  rw [← NNReal.coe_le_coe, w076165, w076165]
  push_cast at this
  linarith

theorem w707285 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : v725453 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = v725453 r τ t + v725453 r τ' t' ∧
      v725453 r τ t + v725453 r τ' t' ≤ v725453 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := w933482 r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, w076165, w384608, h₁] at h₃ ⊢
  constructor <;> linarith

def w081900 : w900195 ℚ (w294455 C R) where
  rk _ τ t := v725453 r τ t
  w106771 _ τ := w910305 r τ
  w965123 _ σ τ s t _ h := w595774 r σ τ s t h
  w374375 _ _ τ τ' t t' w _ _ _ := w707285 r τ τ' t t' w

end w357961.v174784.w303464
