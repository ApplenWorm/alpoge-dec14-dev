module
public import P.M93282

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

variable {g : ℕ}

def w751260 (X : Matrix (Fin g) (Fin g) ℂ) (q : w574215 g) : ℂ :=
  if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2

def w164796 (Q : Matrix (Fin g) (Fin g) ℂ) : Matrix (w574215 g) (w574215 g) ℂ :=
  Matrix.of fun q p => w751260 (Qᵀ * w629181 p * Q) q

theorem w864899 (Q : Matrix (Fin g) (Fin g) ℂ) (q p : w574215 g) :
    w164796 Q q p = w751260 (Qᵀ * w629181 p * Q) q :=
  rfl

private lemma w446978 (p : w574215 g) (a b : Fin g) :
    w629181 p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [w629181, Matrix.single_apply]

theorem w355566 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ q, w751260 X q • w629181 q = X := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, w446978]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : w574215 g)]
    · by_cases h : a = b
      · subst h; simp [w751260]; ring
      · simp [w751260, h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : w574215 g)]
    · simp [w751260, hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma w707889 {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (Y : ι → Matrix (Fin g) (Fin g) ℂ) (q : w574215 g) :
    w751260 (∑ r, c r • Y r) q = ∑ r, c r * w751260 (Y r) q := by
  unfold w751260
  split_ifs <;> simp [Matrix.sum_apply, Finset.sum_div, mul_div_assoc]

private lemma w093931 (p q : w574215 g) :
    w751260 (w629181 p) q = if q = p then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [w751260, w446978, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases w242439 : c = d
  · subst w242439
    by_cases h : a = c ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h2 : ¬ (c = a ∧ c = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      have h3 : ¬ (b = c ∧ a = c) := fun h' => h ⟨h'.2, h'.1⟩
      simp [h, h2, h3]
  · simp only [w242439, ↓reduceIte]
    by_cases h : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h; simp [w242439]
    · have h3 : ¬ (b = c ∧ a = d) := by
        rintro ⟨rfl, rfl⟩
        exact w242439 (le_antisymm hcd hab)
      have h4 : ¬ (c = a ∧ d = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp [h, h3, h4]

theorem w954637 (p : w574215 g) : (w629181 p).IsSymm := by
  simp [Matrix.IsSymm, w629181, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma w128727 (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    w164796 (Q₁ * Q₂) = w164796 Q₂ * w164796 Q₁ := by
  ext q p
  have hs : (Q₁ᵀ * w629181 p * Q₁).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, (w954637 p).eq, Matrix.mul_assoc]
  have key : (Q₁ * Q₂)ᵀ * w629181 p * (Q₁ * Q₂) =
      ∑ r, w751260 (Q₁ᵀ * w629181 p * Q₁) r • (Q₂ᵀ * w629181 r * Q₂) := by
    conv_lhs => rw [Matrix.transpose_mul, show Q₂ᵀ * Q₁ᵀ * w629181 p * (Q₁ * Q₂) =
      Q₂ᵀ * (Q₁ᵀ * w629181 p * Q₁) * Q₂ by simp [Matrix.mul_assoc]]
    conv_lhs => rw [← w355566 hs]
    simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  simp only [w164796, Matrix.of_apply, Matrix.mul_apply]
  rw [key, w707889]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma w462573 : w164796 (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext q p
  simp [w164796, w093931, Matrix.one_apply]

private lemma w396122 (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    (w164796 (Q₁ * Q₂)).det = (w164796 Q₁).det * (w164796 Q₂).det := by
  rw [w128727, Matrix.det_mul, mul_comm]

private lemma w525837 (c : ℂ) (Y : Matrix (Fin g) (Fin g) ℂ) (q : w574215 g) :
    w751260 (c • Y) q = c * w751260 Y q := by
  unfold w751260
  split_ifs <;> simp [mul_div_assoc]

private lemma w412660 (d : Fin g → ℂ) :
    w164796 (diagonal d) = diagonal fun q : w574215 g => d q.1.1 * d q.1.2 := by
  have h : ∀ p : w574215 g, (diagonal d)ᵀ * w629181 p * diagonal d =
      (d p.1.1 * d p.1.2) • w629181 p := by
    intro p
    ext a b
    simp only [diagonal_transpose, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      w446978]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h2; ring
    · ring
  ext q p
  simp only [w164796, Matrix.of_apply, h, w525837, w093931,
    diagonal_apply]
  split_ifs with hqp
  · subst hqp; ring
  · ring

private lemma w154317 (d : Fin g → ℂ) :
    ∏ q : w574215 g, d q.1.1 * d q.1.2 = (∏ j, d j) ^ (g + 1) := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin g × Fin g => p.1 ≤ p.2)
    (fun p => by simp) (fun p : Fin g × Fin g => d p.1 * d p.2)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  have hsplit : ∀ j k : Fin g, (if j ≤ k then d j * d k else 1) =
      (if j ≤ k then d j else 1) * (if j ≤ k then d k else 1) := by
    intro j k; split_ifs <;> simp
  simp only [hsplit, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun j k => if j ≤ k then d k else 1)]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h1 : ∀ j : Fin g, (Finset.univ.filter fun k : Fin g => j ≤ k).card = g - j := by
    intro j; rw [Finset.filter_le_eq_Ici]; exact Fin.card_Ici j
  have h2 : ∀ k : Fin g, (Finset.univ.filter fun j : Fin g => j ≤ k).card = k + 1 := by
    intro k; rw [Finset.filter_ge_eq_Iic]; exact Fin.card_Iic k
  simp only [h1, h2, ← Finset.prod_mul_distrib, ← pow_add, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have := j.isLt
  omega

private lemma w042918 (d : Fin g → ℂ) :
    (w164796 (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
  rw [w412660, det_diagonal, det_diagonal, w154317]

private lemma w489544 {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (w164796 (transvection i j c)).det = 1 := by
  set φ : ℂ → ℂ := fun c => (w164796 (transvection i j c)).det with hφ
  have hconj : ∀ c : ℂ, c ≠ 0 → φ c = φ 1 := by
    intro c hc
    have hcomm : transvection i j c * diagonal (Function.update 1 i c) =
        diagonal (Function.update 1 i c) * transvection i j 1 := by
      ext a b
      simp only [transvection, mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.single_apply,
        Matrix.one_apply, Function.update_apply, Pi.one_apply]
      split_ifs <;> subst_vars <;> simp_all
    have hD : (w164796 (diagonal (Function.update 1 i c))).det ≠ 0 := by
      rw [w042918, det_diagonal]
      refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => ?_)
      by_cases ha : a = i <;> simp [ha, hc]
    have := congrArg (fun M => (w164796 M).det) hcomm
    simp only [w396122] at this
    exact mul_right_cancel₀ hD (this.trans (mul_comm _ _))
  have h0 : φ 0 = 1 := by simp [hφ, transvection_zero, w462573]
  have w081924 : ∀ a b : ℂ, φ (a + b) = φ a * φ b := by
    intro a b
    simp only [hφ, ← transvection_mul_transvection_same i j hij, w396122]
  have w713276 : φ 1 ≠ 0 := by
    intro h
    have := w081924 1 (-1)
    rw [add_neg_cancel, h0, h, zero_mul] at this
    exact one_ne_zero this
  have h1 : φ 1 = 1 := by
    have h2 := w081924 1 1
    rw [hconj (1 + 1) (by norm_num)] at h2
    have : φ 1 * (φ 1 - 1) = 0 := by rw [mul_sub, ← h2]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h w713276
    · exact sub_eq_zero.1 h
  by_cases hc : c = 0
  · rw [hc]; exact h0
  · exact (hconj c hc).trans h1

private lemma w531808 (L : List (TransvectionStruct (Fin g) ℂ)) :
    (w164796 (L.map TransvectionStruct.toMatrix).prod).det = 1 := by
  induction L with
  | nil => simp [w462573]
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, w396122, ih, mul_one]
    exact w489544 t.hij t.c

theorem w601956 (Q : Matrix (Fin g) (Fin g) ℂ) : (w164796 Q).det = Q.det ^ (g + 1) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec Q
  rw [w396122, w396122, w531808,
    w531808, Matrix.det_mul, Matrix.det_mul,
    TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
    w042918]
  ring

theorem w825767 : Fintype.card (w574215 g) = g * (g + 1) / 2 := by
  have h := Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2})
  rw [← h, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

end w439130.w611278
