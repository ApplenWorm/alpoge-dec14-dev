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

theorem w348047 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c')
    (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c') (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht j c (right_ne_zero_of_mul hj)).trans (hs c' j (left_ne_zero_of_mul hj))

omit [Fintype C] in
theorem w251793 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by_contra fun e => h (one_apply_ne e)
  exact le_rfl

theorem w294455.w720210 (τ : w294455 C R) : ∃ f g, τ.v874962 τ f g := by
  classical
  exact ⟨1, 1, w251793, w251793, vecMul_one _, by simp⟩

theorem w294455.w682196 (τ τ' τ'' : w294455 C R) (h : ∃ f g, τ.v874962 τ' f g)
    (h' : ∃ f g, τ'.v874962 τ'' f g) : ∃ f g, τ.v874962 τ'' f g := by
  obtain ⟨f, g, a⟩ := h
  obtain ⟨f', g', b⟩ := h'
  refine ⟨f' * f, g' * g, w348047 b.col a.col, w348047 b.row a.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, b.out, a.out]
  · rw [← Matrix.mul_assoc, b.con, Matrix.mul_assoc, a.con, Matrix.mul_assoc]

instance : Preorder (w294455 C R) where
  le τ τ' := ∃ f g, τ.v874962 τ' f g
  le_refl := w294455.w720210
  le_trans := w294455.w682196

theorem w294455.w623569 (τ : w294455 C R) : ∃ f g, τ.v874962 ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, fun _ _ h => (h rfl).elim,
    by ext; simp [vecMul_diagonal], by simp⟩
  obtain rfl : c' = c := by_contra fun e => h (diagonal_apply_ne _ e)
  exact le_rfl

instance : OrderTop (w294455 C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := w294455.w623569

variable (r : w141786 C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ]

open Classical in
def v748064 (τ : ι → w294455 C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def v651521 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def v929462 (τ : ι → w294455 C R) : ℝ≥0 := r.N Prod.snd Prod.snd (v748064 τ)
def v034729 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (v748064 τ) (v651521 τ t))

theorem w730353 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) : v929462 r τ ≤ v034729 r τ t :=
  w839742 r _ _ _ _ _

theorem w331665 (τ : ι → w294455 C R) : v034729 r τ (0 : Matrix κ ι ℚ) ≤ v929462 r τ := by
  classical
  have e : fromRows (v748064 τ) (v651521 τ (0 : Matrix κ ι ℚ)) =
      fromRows (1 : Matrix (ι × R) (ι × R) ℚ) (0 : Matrix (κ × R) _ ℚ) * v748064 τ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]; congr 1; ext; simp [v651521]
  rw [v034729, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> simp_all [one_apply]

theorem w412996 (τ : ι → w294455 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    v034729 r τ (s * t) ≤ v034729 r τ t := by
  classical
  let S : Matrix (μ × R) (κ × R) ℚ := of fun x y => if x.2 = y.2 then s x.1 y.1 else 0
  have e : fromRows (v748064 τ) (v651521 τ (s * t)) =
      fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S * fromRows (v748064 τ) (v651521 τ t) := by
    ext (⟨m, x⟩ | ⟨m, x⟩) ⟨i, c⟩ <;>
      simp [S, v651521, mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul,
        mul_assoc, one_apply]
  rw [v034729, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> rcases k with k | k <;> simp_all [S, one_apply]

theorem w019531 (σ : κ → w294455 C R) (τ : ι → w294455 C R) (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    v034729 r τ (s * t) + v929462 r σ ≤ v929462 r τ + v034729 r σ s := by
  have : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).v874962 (σ k) f g := fun k i =>
    if h0 : t k i = 0 then ⟨0, 0, (absurd h0 ·)⟩ else let ⟨f, g, a⟩ := h k i h0; ⟨f, g, fun _ => a⟩
  choose f g a using this
  let F : Matrix (κ × C) (ι × C) ℚ := of fun y z => t y.1 z.1 * f y.1 z.1 y.2 z.2
  let G : Matrix (κ × R) (ι × R) ℚ := of fun y z => t y.1 z.1 * g y.1 z.1 y.2 z.2
  have hout : v651521 σ s * F = v651521 τ (s * t) := by
    ext ⟨m, x⟩ ⟨i, c⟩
    simp only [v651521, F, mul_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : t k i = 0
    · simp [h0]
    · simp only [← (a k i h0).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hcon : v748064 σ * F = G * v748064 τ := by
    ext ⟨k, x⟩ ⟨i, c⟩
    simp [v748064, F, G, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [Fintype.sum_eq_single k fun _ e => by simp [Ne.symm e],
      Fintype.sum_eq_single i fun _ e => by simp [e]]
    by_cases h0 : t k i = 0
    · simp [h0]
    · have := congrFun (congrFun (a k i h0).con x) c
      simp only [mul_apply] at this
      simp only [↓reduceIte, mul_left_comm _ (t k i), mul_assoc, ← Finset.mul_sum, this]
  rw [v034729, v034729, v929462, v929462, ← hout]
  refine w315646 r Prod.snd (v651521 σ s) F G (fun y z hz => ?_) (fun y z hz => ?_) hcon
  · exact (a _ _ (left_ne_zero_of_mul hz)).col _ _ (right_ne_zero_of_mul hz)
  · exact (a _ _ (left_ne_zero_of_mul hz)).row _ _ (right_ne_zero_of_mul hz)

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem w100028 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    v748064 (Sum.elim τ τ') x y =
      fromBlocks (v748064 τ) 0 0 (v748064 τ') (Equiv.sumProdDistrib _ _ _ x)
        (Equiv.sumProdDistrib _ _ _ y) := by
  rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [v748064] <;>
    split_ifs <;> simp_all

theorem w384608 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) :
    v929462 r (Sum.elim τ τ') = v929462 r τ + v929462 r τ' := by
  refine (w989294 r (b := Sum.elim Prod.snd Prod.snd) (a := Sum.elim Prod.snd Prod.snd)
    (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ (w100028 τ τ')).trans
    (r.block _ _ _ _ _ _ 0).1 <;> rintro ⟨_ | _, _⟩ <;> rfl

theorem w495150 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) : v034729 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd))
        (Sum.elim Prod.snd Prod.snd) (fromBlocks (fromRows (v748064 τ) (v651521 τ t))
          (fromRows 0 (v651521 τ' w)) 0 (fromRows (v748064 τ') (v651521 τ' t'))) := by
  refine w989294 r (((Equiv.sumProdDistrib _ _ _).sumCongr
    (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _))
    (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) <;> rfl
  · rintro ⟨_ | _, _⟩ <;> rfl
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) ⟨_ | _, _⟩ <;> simp [v748064, v651521] <;> split_ifs <;> simp_all

theorem w933482 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    v034729 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = v034729 r τ t + v034729 r τ' t' ∧
      v034729 r τ t + v034729 r τ' t' ≤ v034729 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : fromRows (0 : Matrix (ι × R) (ι' × C) ℚ) (v651521 τ' (0 : Matrix κ ι' ℚ)) = 0 := by
    ext (_ | _) _ <;> simp [v651521]
  rw [w495150, w495150, h0]
  exact r.block _ _ _ _ _ _ _

def v725453 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) : ℝ≥0 := v034729 r τ t - v929462 r τ

theorem w076165 (τ : ι → w294455 C R) (t : Matrix κ ι ℚ) :
    (v725453 r τ t : ℝ) = v034729 r τ t - v929462 r τ :=
  NNReal.coe_sub (w730353 r τ t)

theorem w910305 (τ : ι → w294455 C R) : v725453 r τ (0 : Matrix κ ι ℚ) = 0 :=
  tsub_eq_zero_of_le (w331665 r τ)

theorem w595774 (σ : κ → w294455 C R) (τ : ι → w294455 C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    v725453 r τ (s * t) ≤ v725453 r σ s ∧ v725453 r τ (s * t) ≤ v725453 r τ t := by
  have h1 := NNReal.coe_le_coe.2 (w019531 r σ τ s t h)
  have h2 := NNReal.coe_le_coe.2 (w412996 r τ s t)
  push_cast at h1
  refine ⟨NNReal.coe_le_coe.1 ?_, NNReal.coe_le_coe.1 ?_⟩ <;> rw [w076165, w076165] <;> linarith

theorem w707285 (τ : ι → w294455 C R) (τ' : ι' → w294455 C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    v725453 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = v725453 r τ t + v725453 r τ' t' ∧
      v725453 r τ t + v725453 r τ' t' ≤ v725453 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h1, h2⟩ := w933482 r τ τ' t t' w
  have hb := congrArg ((↑) : ℝ≥0 → ℝ) (w384608 r τ τ')
  have w860464 := congrArg ((↑) : ℝ≥0 → ℝ) h1
  have h2' := NNReal.coe_le_coe.2 h2
  push_cast at hb w860464 h2'
  refine ⟨NNReal.coe_injective ?_, NNReal.coe_le_coe.1 ?_⟩ <;>
    simp only [NNReal.coe_add, w076165] <;> linarith

def w081900 : w900195 ℚ (w294455 C R) where
  rk _ τ t := v725453 r τ t
  w106771 _ τ := w910305 r τ
  w965123 _ σ τ s t _ h := w595774 r σ τ s t h
  w374375 _ _ τ τ' t t' w _ _ _ := w707285 r τ τ' t t' w

end w357961.v174784.w303464
