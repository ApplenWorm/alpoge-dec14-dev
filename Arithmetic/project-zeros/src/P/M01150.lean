module

public import P.M22145
public import P.M57646
public import P.M78848
import P.M53674
import P.M17767
import P.M48381

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w339620
open v746865 v747052.Sub Matrix
variable {A : v746865} (d : v622112 A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype J] [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem w295614 (t : J → Matrix κ ι ℤ) :
    w837720 ℚ (blockDiagonal t) = blockDiagonal fun j => w837720 ℚ (t j) :=
  blockDiagonal_map _ _ Int.cast_zero

private theorem w186261 : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.v968609 (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.w921249 (v747052.Sub.v361912 S) (blockDiagonal t) = ∑ j, d.w921249 (S j) (t j) := by
  intro I _
  refine Fintype.induction_empty_option (P := fun I _ => ∀ [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.v968609 (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.w921249 (v747052.Sub.v361912 S) (blockDiagonal t) = ∑ j, d.w921249 (S j) (t j)) ?_ ?_ ?_ I
  · intro I I' _ e ih _ S hS t
    let := Fintype.ofEquiv I' e.symm
    classical
    rw [← e.sum_comp, ← ih (fun j => S (e j)) (fun j => hS (e j)) (fun j => t (e j)),
      ← d.w135930 ((Equiv.refl ι).prodCongr e) ((Equiv.refl κ).prodCongr e)
        (w929122 fun j => hS (e j))]
    congr 1
    · exact w901829.w208474 fun x => by
        rw [w901829.w805911, v089462, v089462]; exact e.forall_congr_right.symm
    · ext ⟨k, j⟩ ⟨i, j'⟩
      by_cases h : j = j' <;> simp [blockDiagonal_apply, h]
  · intro _ S hS t
    simp [d.w384732 (w929122 hS) (w901829.w791961 _ _)]
  · intro I _ ih _ S hS t
    classical
    let e (X : Type) : X ⊕ X × I ≃ X × Option I :=
      ⟨Sum.elim (·, none) fun p => (p.1, some p.2),
        fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j),
        by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    have hS' j : A.v968609 (S (some j)) := hS _
    rw [Fintype.sum_option, ← ih _ hS' fun j => t (some j), ← d.w689042 (hS none) (w929122 hS'),
      ← d.w135930 (e ι) (e κ) (w999643 (hS none) (w929122 hS'))]
    congr 1
    · exact w901829.w208474 fun x => by rw [w901829.w805911, w509559, v089462, v089462, Option.forall]; rfl
    · ext ⟨k, _ | j⟩ ⟨i, _ | j'⟩ <;> simp [e, blockDiagonal_apply, fromBlocks]

theorem w938682 {S : J → A.M.Sub ι} (hS : ∀ j, A.v968609 (S j)) (t : J → Matrix κ ι ℤ) :
    d.w907786 (v747052.Sub.v361912 S) (blockDiagonal t) = ∑ j, d.w907786 (S j) (t j) := by
  rw [← d.w830389 (w929122 hS), w295614, w186261 d J S hS]
  simp [d.w830389 (hS _)]
theorem w290115 {S : J → A.M.Sub ι} (hS : ∀ j, A.v968609 (S j)) (t : J → Matrix κ ι ℚ) :
    d.w921249 (v747052.Sub.v361912 S) (blockDiagonal t) = ∑ j, d.w921249 (S j) (t j) :=
  w186261 d J S hS t
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem w065541 (h₀ : A.v968609 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit}
    (hU : A.v968609 U) {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : w027489 t (q / c : ℚ)) :
    d.w921249 (w550236 S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - w322504.w553964 U) * Real.log c +
      w322504.w553964 U * Real.log q + d.w921249 S₀ t - d.w592511 S₀ t U + 3 * w894435 (2 * Fintype.card ι + 1) := by
  have e1 : fromCols (c • t) (q • 1) = c • fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ)) := by
    ext k (i | u) <;> simp [smul_smul, mul_div_cancel₀ q hc.ne']
  have key := (abs_le.1 (d.w760739 h₀ ht hU (div_pos hq hc) hn)).2
  rw [Rat.cast_div, Real.log_div (Rat.cast_ne_zero.2 hq.ne') (Rat.cast_ne_zero.2 hc.ne')] at key
  rw [e1, d.w372065 (w999643 h₀ hU) _ hc.ne', w182493, ht, top_sup_eq, w322504.w038050, A.mass,
    abs_of_pos (Rat.cast_pos.2 hc), Fintype.card_unit, Nat.cast_one, mul_one, one_mul]
  linear_combination key
theorem w331178 {Γ : A.M.Sub ι'} (hΓ : A.v968609 Γ) (h₀ : A.v968609 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : J → A.M.Sub Unit} (hU : ∀ j, A.v968609 (U j))
    {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ} (hc : ∀ j, c j ≠ 0)
    (hg : ∀ j, w027489 (g j) 1) (w428092 : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((w550236 Γ (w904492.w264436 U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.w921249 (w550236 Γ (w904492.w264436 U)) (fromCols r (q • 1)) ≤
      ∑ j, d.w921249 (w550236 S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * w894435 ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  let T : Matrix J ((ι ⊕ Unit) × J) ℚ := fun j =>
    blockDiagonal (fun j => fromCols (c j • t) (q • 1)) ((), j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := fun p a =>
    Sum.elim (fun i => fromCols (g p.2) 0 i a) (fun _ => fromCols 0 1 p.2 a) p.1
  have hw j : A.v968609 (w550236 S₀ (U j)) := w999643 h₀ (hU j)
  have hT : fromCols r (q • 1) = T * G := by
    ext j (i' | j') <;> simp only [Matrix.mul_apply] <;> simp [T, G, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, blockDiagonal_apply, hr, Finset.mul_sum,
      mul_assoc, ite_mul]
  have hG : w027489 G 1 := by
    rintro ⟨i | u, j⟩ (i' | j') <;> simp [G]
    · exact hg j i i'
    · rw [Matrix.one_apply]; split_ifs <;> simp
  have h₁ : ((w550236 Γ (w904492.w264436 U)).map G : A.M.Sub _) ≤ v747052.Sub.v361912 fun j => w550236 S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine v089462.2 fun j => w509559.2 ⟨?_, ?_⟩
    · convert w428092 j ⟨_, (w509559.1 hx).1, rfl⟩ using 1
      funext i; rw [w830422, w830422]; simp [G, Fintype.sum_sum_type]
    · convert w901829.w380618.1 (w509559.1 hx).2 j using 1
      funext u; rw [w830422]; simp [G, Fintype.sum_sum_type, Matrix.one_apply]
  have le := v146988 T h₁
  rw [v747052.Sub.v708928, ← hT, top] at le
  have key := d.v454453 (w929122 hw) (w999643 hΓ (w739496 hU)) one_pos hG h₁ (by simp [hT])
    (top.trans (top_unique le).symm)
  have w573381 := w290115 d hw fun j => fromCols (c j • t) (q • 1)
  rw [← d.w135930 (Equiv.refl _) (Equiv.punitProd J) (w929122 hw), w901829.w096767] at w573381
  erw [w573381] at key
  simpa using key
omit [DecidableEq J] in
theorem w130503 (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, w027489 t (q / c j : ℚ) := by
  obtain ⟨q, hq, h⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun i =>
      Filter.eventually_ge_atTop (|t k i| * c j))).exists
  exact ⟨q, hq, fun j k i => by exact_mod_cast (le_div_iff₀ (hc j)).2 (h j k i)⟩
end w339620
end w357961
