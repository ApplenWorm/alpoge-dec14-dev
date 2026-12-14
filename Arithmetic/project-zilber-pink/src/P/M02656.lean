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

theorem w866650 (M : w924590.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.tov747052.Sub μ}
    (hX : Z ≤ X ⊔ K) (hY : Z ≤ Y ⊔ K) :
    M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have e : M.rel X K = M.rel X (Z ⊔ K) + M.rel Z K := by
    rw [← M.w899563 X K, show X ⊔ K = X ⊔ (Z ⊔ K) from le_antisymm
      (sup_le_sup_left le_sup_right _) (sup_le le_sup_left (sup_le hX le_sup_right)),
      M.rel_add le_sup_right le_sup_right, M.w899563, M.w899563]
  rw [e, add_right_comm]
  gcongr
  calc _ ≤ _ := M.w668624 _ (Y ⊔ K) _
    _ = M.rel X (Y ⊔ K) + M.rel Y K := by
      rw [M.w899563, ← M.w899563 (X ⊔ Y), ← M.w899563 X, sup_assoc, ← sup_assoc Y,
        sup_idem]
    _ ≤ _ := by gcongr; exact M.w895721 _ (sup_le hY le_sup_right)

theorem w289631 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) :
    x ≤ y := by
  by_contra hxy
  have hd : 0 < x - y := by linarith
  obtain ⟨v, w961853, w573381⟩ : ∃ v ≥ (0 : ℝ), v * (x - y) = |c| :=
    ⟨|c| / (x - y), by positivity, div_mul_cancel₀ _ hd.ne'⟩
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) hd.le
  nlinarith [h v w961853, le_abs_self c]

variable {C R C' R' : Type}

def w297073 (r₁ : w879198 C R) (r₂ : w879198 C' R') (r : w879198 (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (m ⊗ₖ m') = r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]
  [Fintype μ'] [DecidableEq μ] [DecidableEq μ']

def w911103 (r : w879198 C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (w499190 0 fun _ => r₀) (Sum.elim (w499190 c a) (w499190 0 fun _ : μ => c₀))
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (w499190 0 fun _ => r₀) (w499190 0 a) v + Fintype.card μ

def w557975 (r : w879198 C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (w499190 (-c) b) (w499190 0 fun _ : μ => r₀)) (w499190 0 fun _ => c₀)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (w499190 0 b) (w499190 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : w879198 C R} {r₂ : w879198 C' R'} {r : w879198 (C × C') (R × R')}

theorem w297073.w499190 (h : w297073 r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ)
    (b' : κ' → R') (a' : ι' → C') (m' : Matrix κ' ι' ℚ) :
    (r.N (w499190 0 fun k : κ × κ' => (b k.1, b' k.2)) (w499190 0 fun i : ι × ι' => (a i.1, a' i.2))
        (m ⊗ₖ m') : ℝ) =
      r₁.N (w499190 0 b) (w499190 0 a) m * r₂.N (w499190 0 b') (w499190 0 a') m' := by
  have e := h (w807322.w499190 0 b) (w807322.w499190 0 a) m (w807322.w499190 0 b')
    (w807322.w499190 0 a') m'
  simp only [Tag.mul, w807322.w499190, add_zero] at e
  exact_mod_cast e

theorem w239611 {r : w879198 C R} (hs : r.w633124) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ)
    (c : ℝ) : (r.N b (w499190 c a) m : ℝ) = Real.exp c * r.N b (w499190 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [w499190, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {w870404 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ)
  (v' : Matrix μ' ι' ℚ) (ρ : w256928 r)

omit [DecidableEq μ] in
theorem w868707 (hb' : ∀ u j, r.w170130 (u, a' j) (u, w870404)) (h : ℝ) (k₀ : Tag (R × R')) :
    w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 h fun i => (a i.1, a' i.2)) ≤
      w270753 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ w499190 h fun i => (a i.1, w870404)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine w232329 _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.1 = i₁ then v' j.2 i₂ else 0,
    fun m => by simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₁ = i₁ := by by_contra w713276; simp [w713276] at hj
    exact w235138 ρ (hb' _ _) h k₀

omit [DecidableEq μ'] in
theorem w806068 (hb : ∀ i u', r.w170130 (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 h fun i => (a i.1, a' i.2)) ≤
      w270753 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ w499190 h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine w232329 _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.2 = i₂ then v j.1 i₁ else 0,
    fun m => by
      simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₂ = i₂ := by by_contra w713276; simp [w713276] at hj
    exact w235138 ρ (hb _ _) h k₀

def w452285 (c₀ : C) (w870404 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) :
    (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, w870404)) fun i => (c₀, a' i.2)

theorem w625873 (h : ℝ) :
    w270753 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ w499190 h (w452285 c₀ w870404 a a' μ μ')) =
      w270753 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ w499190 h fun i => (a i.1, w870404)) ⊔
        w270753 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ w499190 h fun i => (c₀, a' i.2)) := by
  rw [← w745588]
  congr 1
  funext x
  cases x <;> rfl

theorem w305467 (h : ℝ) :
    w270753 (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (w499190 h a) (w499190 0 fun _ : μ => c₀) i.1).mul
          (Sum.elim (w499190 h a') (w499190 0 fun _ : μ' => w870404) i.2)) ≤
      (w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 (h + h) fun i => (a i.1, a' i.2)) ⊔
        w270753 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ w499190 h (w452285 c₀ w870404 a a' μ μ'))) ⊔
        w270753 ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ w499190 0 fun _ => (c₀, w870404)) := by
  refine w949634 ?_
  rintro ⟨i | u, j | u'⟩
  on_goal 4 => refine le_sup_of_le_right ?_; convert w350990 _ _ (u, u') using 2
  on_goal 3 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert w350990 _ _ (Sum.inr (u, j)) using 2
  on_goal 2 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert w350990 _ _ (Sum.inl (i, u')) using 2
  on_goal 1 =>
    refine le_sup_of_le_left (le_sup_of_le_left ?_); convert w350990 _ _ (i, j) using 2
  all_goals try funext m
  all_goals simp [Tag.mul, w499190, w452285, Matrix.kroneckerMap_apply]

variable {v v'}
theorem w740445 (hs : r.w633124) (hm : w297073 r₁ r₂ r) (hp : w911103 r₁ c₀ r₀ a v)
    (hp' : w911103 r₂ w870404 r₀' a' v')
    (hu : (r₁.N (w499190 0 fun _ => r₀) (w499190 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (w499190 0 fun _ => r₀') (w499190 0 fun _ => w870404) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ i u', r.w170130 (a i, u') (c₀, u')) (hb' : ∀ u j, r.w170130 (u, a' j) (u, w870404)) :
    (r.N (w499190 0 fun _ => (r₀, r₀')) (w499190 0 (w452285 c₀ w870404 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (w499190 0 fun _ => r₀) (w499190 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (w499190 0 fun _ => r₀') (w499190 0 a') v' -
        r₁.N (w499190 0 fun _ => r₀) (w499190 0 a) v * r₂.N (w499190 0 fun _ => r₀') (w499190 0 a') v' := by
  obtain ⟨ρ⟩ := w141786.w273739 r
  have hk : (w499190 0 fun _ : μ × μ' => (r₀, r₀')) = fun _ => (⟨(r₀, r₀'), 0⟩ : Tag (R × R')) := rfl
  have hP := hm.w499190 (fun _ => r₀) a v (fun _ => r₀') a' v'
  have hD : ∀ c, (r.N (w499190 0 fun _ => (r₀, r₀')) (w499190 c fun i => (a i.1, a' i.2)) (v ⊗ₖ v') : ℝ) =
      Real.exp c *
        (r₁.N (w499190 0 fun _ => r₀) (w499190 0 a) v * r₂.N (w499190 0 fun _ => r₀') (w499190 0 a') v') :=
    fun c => by rw [w239611 hs, hP]
  have hA := hm.w499190 (fun _ => r₀) a v (fun _ => r₀') (fun _ => w870404) (1 : Matrix μ' μ' ℚ)
  have hB := hm.w499190 (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') a' v'
  have hM := hm.w499190 (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') (fun _ => w870404)
    (1 : Matrix μ' μ' ℚ)
  have w513829 := w239611 hs (w499190 0 fun _ => (r₀, r₀')) (w452285 c₀ w870404 a a' μ μ')
    (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
  have h1 := w866650 ρ.M.tow924590 (w868707 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
    (w806068 v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
  rw [← w625873] at h1
  simp only [w658308, ← hk] at h1
  norm_cast at h1
  have w860464 := NNReal.coe_le_coe.mpr h1
  push_cast at w860464
  rw [hu] at hB hM
  rw [hu'] at hA hM
  refine le_antisymm (by rw [hP, hA, hB] at w860464; linarith)
    ((fun x y (h : ∀ c ≥ (0 : ℝ), _ ≤ _ + x) => w289631 (x := x) (y := y) h) _ _
      fun c hc => ?_)
  have hle : ∀ i : ι × ι',
      w499190 c (fun i => (a i.1, a' i.2)) i ≤ w499190 (c + c) (fun i => (a i.1, a' i.2)) i :=
    fun i => ⟨rfl, show c ≤ c + c by linarith⟩
  have w437781 : w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 c fun i => (a i.1, a' i.2)) ≤
      w270753 (v ⊗ₖ v') (ρ.U ∘ w499190 (c + c) fun i => (a i.1, a' i.2)) ⊔
        pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
    le_sup_of_le_left (w949634 fun i =>
      (w766337 _ (ρ.w994005 (hle i))).trans
        (w350990 (v ⊗ₖ v') (ρ.U ∘ w499190 (c + c) fun i => (a i.1, a' i.2)) i))
  have w655231 := (w868707 v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans (sup_le_sup_right
    (le_sup_left.trans (w625873 (c₀ := c₀) (w870404 := w870404) (a := a) (a' := a') v v' ρ c).ge) _)
  have h3 := (ρ.M.w473026 (w305467 (c₀ := c₀) (w870404 := w870404) (a := a) (a' := a') v v' ρ c)
    (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans
    ((self_le_add_right _ _).trans (w866650 ρ.M.tow924590 (Z := ⊥) bot_le bot_le))
  have comb : ∀ {E S M D X J : ℝ≥0∞}, E ≤ S + M → S + D ≤ X + J → E + D ≤ X + J + M :=
    fun h3 h2 => (add_le_add h3 le_rfl).trans (by rw [add_right_comm]; exact add_le_add h2 le_rfl)
  have h4 := comb h3 (w866650 ρ.M.tow924590 w437781 w655231)
  simp only [w658308, ← hk] at h4
  norm_cast at h4
  have w110434 := NNReal.coe_le_coe.mpr h4
  push_cast at w110434
  have e := hm (w499190 0 fun _ : μ => r₀) (Sum.elim (w499190 c a) (w499190 0 fun _ : μ => c₀))
    (Matrix.fromCols v 1) (w499190 0 fun _ : μ' => r₀') (Sum.elim (w499190 c a') (w499190 0 fun _ : μ' => w870404))
    (Matrix.fromCols v' 1)
  rw [show (fun k : μ × μ' => (w499190 0 (fun _ => r₀) k.1).mul (w499190 0 (fun _ => r₀') k.2)) =
    w499190 0 fun _ => (r₀, r₀') by funext; simp [Tag.mul, w499190]] at e
  rw [e, NNReal.coe_mul, hp c hc, hp' c hc, hD, hD, w513829, hM, Real.exp_add] at w110434
  nlinarith [w110434]
end join

omit [Fintype ι] in
theorem w795297 (h : ℝ) (a : ι → C) : Tag.v480196 ∘ w499190 h a = w499190 (-h) a := rfl

theorem w611826 (r : w879198 C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.v388146.N (w499190 0 b) (w499190 0 a) m = r.N (w499190 0 a) (w499190 0 b) m.transpose := by
  rw [w141786.w703749, w795297, w795297, neg_zero]

theorem w297073.v388146 (h : w297073 r₁ r₂ r) : w297073 r₁.v388146 r₂.v388146 r.v388146 := by
  unfold w297073
  intros
  simp only [w141786.w703749, ← Matrix.kroneckerMap_transpose]
  rw [← h]
  congr 1 <;> funext x <;> simp [Tag.v480196, Tag.mul, add_comm]

theorem w557975.v388146 {r : w879198 C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ}
    (h : w557975 r c₀ r₀ b v) : w911103 r.v388146 r₀ c₀ b v.transpose := by
  intro c hc
  simpa [w141786.w703749, Matrix.transpose_fromCols, Sum.comp_elim, w795297] using h c hc

theorem w204434 {r : w879198 C R} {τ t₀ : R} (h : r.w173425 τ t₀) : r.v388146.w170130 τ t₀ := by
  intro ι κ _ _ b a m t
  simp only [w141786.w703749]
  convert h (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose (-t) using 2 <;> funext o <;> cases o <;> rfl

theorem w234617 {c₀ : C} {r₀ : R} {w870404 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'}
    {p : Matrix κ μ ℚ} {p' : Matrix κ' μ' ℚ} (hs : r.w633124) (hm : w297073 r₁ r₂ r)
    (hp : w557975 r₁ c₀ r₀ b p) (hp' : w557975 r₂ w870404 r₀' b' p')
    (hu : (r₁.N (w499190 0 fun _ => r₀) (w499190 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (w499190 0 fun _ => r₀') (w499190 0 fun _ => w870404) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ k τ', r.w173425 (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.w173425 (τ, b' k) (τ, r₀')) :
    (r.N (w499190 0 (w452285 r₀ r₀' b b' μ μ')) (w499190 0 fun _ => (c₀, w870404))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (w499190 0 b) (w499190 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (w499190 0 b') (w499190 0 fun _ => w870404) p' -
        r₁.N (w499190 0 b) (w499190 0 fun _ => c₀) p * r₂.N (w499190 0 b') (w499190 0 fun _ => w870404) p' := by
  have e := w740445 (v := p.transpose) (v' := p'.transpose) hs.v388146 hm.v388146 hp.v388146 hp'.v388146
    (by rw [w611826, Matrix.transpose_one, hu]) (by rw [w611826, Matrix.transpose_one, hu'])
    (w204434 <| hb · ·) (w204434 <| hb' · ·)
  simpa [w611826, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose] using e

end w357961.v174784.w807322
