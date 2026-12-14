module

public import P.M36827
public import P.M65924

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace w357961.v174784.w807322
open v747052.Sub

theorem w866650 (M : w924590.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.tov747052.Sub μ} (hX : Z ≤ X ⊔ K)
    (hY : Z ≤ Y ⊔ K) : M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have h₁ : M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K) + M.rel Y K := by
    rw [← M.w899563 Y K, ← M.w899563 (X ⊔ K)]
    refine (M.w473026 (sup_le_sup le_sup_left le_sup_left) K).trans (M.w668624 _ _ _)
  have h₂ : M.rel X K = M.rel (X ⊔ K) (Z ⊔ K) + M.rel Z K := by
    rw [← M.w899563 X K, ← M.w899563 Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.w895721 _ (sup_le hY le_sup_right)) _)) _

theorem w289631 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) : x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x - y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x - y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]

variable {C R C' R' : Type}

def w297073 (r₁ : w879198 C R) (r₂ : w879198 C' R') (r : w879198 (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']

def w911103 (r : w879198 C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (r.N (w499190 0 fun _ => r₀) (Sum.elim (w499190 c a) (w499190 0 fun _ : μ => c₀)) (Matrix.fromCols v 1) : ℝ) =
    (Real.exp c - 1) * r.N (w499190 0 fun _ => r₀) (w499190 0 a) v + Fintype.card μ

def w557975 (r : w879198 C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (w499190 (-c) b) (w499190 0 fun _ : μ => r₀)) (w499190 0 fun _ => c₀) (Matrix.fromRows v 1) : ℝ) =
    (Real.exp c - 1) * r.N (w499190 0 b) (w499190 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : w879198 C R} {r₂ : w879198 C' R'} {r : w879198 (C × C') (R × R')}

theorem w297073.w499190 (h : w297073 r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (b' : κ' → R') (a' : ι' → C')
    (m' : Matrix κ' ι' ℚ) :
    (r.N (w499190 0 fun k : κ × κ' => (b k.1, b' k.2)) (w499190 0 fun i : ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m') : ℝ) =
      r₁.N (w499190 0 b) (w499190 0 a) m * r₂.N (w499190 0 b') (w499190 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [w807322.w499190, Tag.mul, add_zero]
  rfl

theorem w239611 {r : w879198 C R} (hs : r.w633124) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (w499190 c a) m : ℝ) = Real.exp c * r.N b (w499190 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [w499190, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {w870404 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ) (v' : Matrix μ' ι' ℚ)
  (ρ : w256928 r)

omit [DecidableEq μ] in
theorem w868707 (hb' : ∀ u j, r.w170130 (u, a' j) (u, w870404)) (h : ℝ) (k₀ : Tag (R × R')) :
    w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 h fun i => (a i.1, a' i.2)) ≤
      w270753 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ w499190 h fun i => (a i.1, w870404)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine w232329 _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e : j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, w499190, e] using w235138 ρ (hb' (a i.1) i.2) h k₀

omit [DecidableEq μ'] in
theorem w806068 (hb : ∀ i u', r.w170130 (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 h fun i => (a i.1, a' i.2)) ≤
      w270753 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ w499190 h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine w232329 _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e : j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, w499190, e] using w235138 ρ (hb i.1 (a' i.2)) h k₀

def w452285 (c₀ : C) (w870404 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) : (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, w870404)) fun i => (c₀, a' i.2)

theorem w625873 (h : ℝ) :
    w270753 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ w499190 h (w452285 c₀ w870404 a a' μ μ')) =
      w270753 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ w499190 h fun i => (a i.1, w870404)) ⊔
        w270753 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ w499190 h fun i => (c₀, a' i.2)) := by
  rw [← w745588]
  congr 1
  funext i
  cases i <;> rfl

theorem w305467 (h : ℝ) :
    w270753 (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (w499190 h a) (w499190 0 fun _ : μ => c₀) i.1).mul (Sum.elim (w499190 h a') (w499190 0 fun _ : μ' => w870404) i.2)) ≤
      (w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 (h + h) fun i => (a i.1, a' i.2)) ⊔
        w270753 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ w499190 h (w452285 c₀ w870404 a a' μ μ'))) ⊔
        w270753 ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ w499190 0 fun _ => (c₀, w870404)) := by
  rw [w625873]
  refine w949634 ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, w499190, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (w350990 _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (w350990 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (w350990 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (w350990 _ _ (i, j)))
    exact le_rfl

variable {v v'}
theorem w740445 (hs : r.w633124) (hm : w297073 r₁ r₂ r) (hp : w911103 r₁ c₀ r₀ a v) (hp' : w911103 r₂ w870404 r₀' a' v')
    (hu : (r₁.N (w499190 0 fun _ => r₀) (w499190 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (w499190 0 fun _ => r₀') (w499190 0 fun _ => w870404) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ i u', r.w170130 (a i, u') (c₀, u')) (hb' : ∀ u j, r.w170130 (u, a' j) (u, w870404)) :
    (r.N (w499190 0 fun _ => (r₀, r₀')) (w499190 0 (w452285 c₀ w870404 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (w499190 0 fun _ => r₀) (w499190 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (w499190 0 fun _ => r₀') (w499190 0 a') v' -
        r₁.N (w499190 0 fun _ => r₀) (w499190 0 a) v * r₂.N (w499190 0 fun _ => r₀') (w499190 0 a') v' := by
  obtain ⟨ρ⟩ := r.w273739
  have hl : ∀ {ν : Type} [Fintype ν] (t : ν → Tag (C × C')) (q : Matrix (μ × μ') ν ℚ),
      ρ.M.rel (w270753 q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (w499190 0 fun _ => (r₀, r₀')) t q :=
    fun t q => w658308 ρ t _ q
  have hD := hm.w499190 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') a' v'
  have hA := hm.w499190 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') (fun _ : μ' => w870404) 1
  have hB := hm.w499190 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') a' v'
  have hM := hm.w499190 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') (fun _ : μ' => w870404) 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := w866650 ρ.M.tow924590 (w868707 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (w806068 v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← w625873, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine w289631 (c := Fintype.card μ * Fintype.card μ' -
      (Fintype.card μ - r₁.N (w499190 0 fun _ => r₀) (w499190 0 a) v) *
        (Fintype.card μ' - r₂.N (w499190 0 fun _ => r₀') (w499190 0 a') v')) fun c hc => ?_
    have h₁ : w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 c fun i => (a i.1, a' i.2)) ≤
        w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 (c + c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => v146988 _ (ρ.w994005 ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (w868707 (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (w625873 (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := w866650 ρ.M.tow924590 h₁ h₂
    have h₄ := (ρ.M.w473026 (w305467 (c₀ := c₀) (w870404 := w870404) (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (w866650 ρ.M.tow924590 bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (w499190 0 fun _ : μ => r₀) (Sum.elim (w499190 c a) (w499190 0 fun _ : μ => c₀)) (Matrix.fromCols v 1)
      (w499190 0 fun _ : μ' => r₀') (Sum.elim (w499190 c a') (w499190 0 fun _ : μ' => w870404)) (Matrix.fromCols v' 1)
    have e : (fun k : μ × μ' => (w499190 0 (fun _ => r₀) k.1).mul (w499190 0 (fun _ => r₀') k.2)) =
        w499190 0 fun _ => (r₀, r₀') := by funext k; simp [w499190, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, w239611 hs _ _ _ c, w239611 hs _ _ _ (c + c), w239611 hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join

omit [Fintype ι] in
theorem w795297 (h : ℝ) (a : ι → C) : Tag.v480196 ∘ w499190 h a = w499190 (-h) a := rfl

theorem w611826 (r : w879198 C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.v388146.N (w499190 0 b) (w499190 0 a) m = r.N (w499190 0 a) (w499190 0 b) m.transpose := by
  rw [r.w703749, w795297, w795297, neg_zero]

theorem w297073.v388146 (h : w297073 r₁ r₂ r) : w297073 r₁.v388146 r₂.v388146 r.v388146 := fun b a m b' a' m' => by
  rw [r.w703749, r₁.w703749, r₂.w703749, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.v480196, Tag.mul, add_comm]

theorem w557975.v388146 {r : w879198 C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ} (h : w557975 r c₀ r₀ b v) :
    w911103 r.v388146 r₀ c₀ b v.transpose := fun c hc => by
  rw [w611826, r.w703749, Sum.comp_elim, w795297, w795297, w795297, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]

theorem w204434 {r : w879198 C R} {τ t₀ : R} (h : r.w173425 τ t₀) : r.v388146.w170130 τ t₀ := fun b a m c => by
  have e : ∀ τ : R, (Tag.v480196 ∘ fun o : Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.v480196 ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.w703749, r.w703749, e, e]
  exact h _ _ _ _

theorem w234617 {c₀ : C} {r₀ : R} {w870404 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'} {p : Matrix κ μ ℚ}
    {p' : Matrix κ' μ' ℚ} (hs : r.w633124) (hm : w297073 r₁ r₂ r) (hp : w557975 r₁ c₀ r₀ b p)
    (hp' : w557975 r₂ w870404 r₀' b' p')
    (hu : (r₁.N (w499190 0 fun _ => r₀) (w499190 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (w499190 0 fun _ => r₀') (w499190 0 fun _ => w870404) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ k τ', r.w173425 (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.w173425 (τ, b' k) (τ, r₀')) :
    (r.N (w499190 0 (w452285 r₀ r₀' b b' μ μ')) (w499190 0 fun _ => (c₀, w870404))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (w499190 0 b) (w499190 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (w499190 0 b') (w499190 0 fun _ => w870404) p' -
        r₁.N (w499190 0 b) (w499190 0 fun _ => c₀) p * r₂.N (w499190 0 b') (w499190 0 fun _ => w870404) p' := by
  have h := w740445 hs.v388146 hm.v388146 hp.v388146 hp'.v388146 (by rw [w611826, Matrix.transpose_one, hu])
    (by rw [w611826, Matrix.transpose_one, hu']) (fun k τ' => w204434 (hb k τ')) fun τ k => w204434 (hb' τ k)
  simpa only [w611826, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

end w357961.v174784.w807322
