module

public import P.M80240
public import P.M44968
public import P.M72875

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w707759

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁]

theorem w296800 {W : w630197 p} {S : ℝ} (hS : 100 ≤ S) (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (X : Fin (r + 1) × ν → w131897 → D → ZMod q₁) {T : w131897 → Θ} (hU : w369767 (v908891 (fun o x => X x o) T))
    (w463900 : Real.log (Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ)) ≤ S ^ 2)
    (F₀ : Fin (r + 1) × ν → w131897 → D → ZMod (p ^ n)) (Q : Fin (r + 1) × ν → w131897 → D → Fin (q₁ / p ^ n))
    (w133356 : w369767 (v908891 (v908891 (fun o x => F₀ x o) fun o x => Q x o) T))
    (hpr : v780494 (fun o => ∃ x j, X x o j ≠ v989340 (p ^ n) q₁ (F₀ x o j) (Q x o j)) ≤ S ^ (-78 : ℝ))
    (l : Fin (r + 1)) :
    dist (w851296 W (v908891 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
      (w851296 W (v908891 T (v908891 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
        fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))) ≤ S ^ (-14 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hp0 : 0 < p ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
  have w554030 : ∀ f f' : ZMod (p ^ n), ∀ q q' : Fin (q₁ / p ^ n),
      v989340 (p ^ n) q₁ f q = v989340 (p ^ n) q₁ f' q' → f = f' ∧ q = q' := by
    intro f f' q q' h
    have hlt : ∀ (g : ZMod (p ^ n)) (s : Fin (q₁ / p ^ n)), g.val + p ^ n * (s : ℕ) < q₁ := by
      intro g s
      have h1 : g.val < p ^ n := ZMod.val_lt _
      have h2 : (s : ℕ) + 1 ≤ q₁ / p ^ n := s.isLt
      have h3 : p ^ n * (q₁ / p ^ n) ≤ q₁ := Nat.mul_div_le q₁ (p ^ n)
      nlinarith
    have w573381 := congrArg ZMod.val h
    simp only [v989340, ZMod.val_natCast_of_lt (hlt _ _)] at w573381
    have hm := congrArg (· % p ^ n) w573381
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    have hf : f = f' := ZMod.val_injective _ hm
    refine ⟨hf, Fin.ext ?_⟩
    rw [hm] at w573381
    have := Nat.add_left_cancel w573381
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  set w447730 : w131897 → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁) :=
    v908891 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o with w718250
  set w873665 : w131897 → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁) :=
    fun o => (T o, fun x j => v989340 (p ^ n) q₁ (F₀ x o j) (Q x o j)) with w675658
  have w441061 : Setoid.ker (v908891 T (v908891 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o)) = Setoid.ker w873665 := by
    ext a c
    change (T a, ((fun x : {x : Fin (r + 1) × ν // x.1 < l} => F₀ x a), fun x : {x : Fin (r + 1) × ν // x.1 < l} => Q x a)) =
      (T c, ((fun x : {x : Fin (r + 1) × ν // x.1 < l} => F₀ x c), fun x : {x : Fin (r + 1) × ν // x.1 < l} => Q x c)) ↔
        w873665 a = w873665 c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, w694113⟩ := e
      simp only [w675658, e1, Prod.mk.injEq, true_and]
      funext x j
      rw [congrFun (congrFun e2 x) j, congrFun (congrFun w694113 x) j]
    · intro e
      simp only [w675658, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have hh : ∀ (x : {x : Fin (r + 1) × ν // x.1 < l}) (j : D), F₀ x a j = F₀ x c j ∧ Q x a j = Q x c j := fun x j =>
        w554030 _ _ _ _ (congrFun (congrFun e2 x) j)
      simp only [Prod.mk.injEq, e1, true_and]
      exact ⟨funext fun x => funext fun j => (hh x j).1, funext fun x => funext fun j => (hh x j).2⟩
  have w707145 : w851296 W (v908891 T (v908891 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o)) = w851296 W w873665 := by
    unfold w851296
    rw [w441061]
  rw [w707145]
  have w039229 : Loc w447730 := hU.1.comp fun z => (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1)
  have w546845 : Loc w873665 := w133356.1.comp fun z =>
    (z.2, fun (x : {x : Fin (r + 1) × ν // x.1 < l}) j => v989340 (p ^ n) q₁ (z.1.1 x.1 j) (z.1.2 x.1 j))
  have hr : ∀ Y : w131897 → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁),
      (Set.range Y).ncard ≤ Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have w551961 : (0 : ℝ) ≤ S ^ (-78 : ℝ) := by positivity
  have hτ1 : S ^ (-78 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have hτ : v780494 (fun o => w447730 o ≠ w873665 o) ≤ S ^ (-78 : ℝ) := by
    refine le_trans (w181844.w344807 fun o ho => ?_) hpr
    by_contra hc
    push_neg at hc
    apply ho
    simp only [w718250, w675658, v908891]
    congr 1
    funext x j
    exact hc x j
  refine le_trans (w883580.w301022 _ w039229 w546845 (hr _) (hr _) w551961 hτ1 hτ) ?_
  have w587115 : Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ) ≤ S ^ 2 := by
    have hcle : Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) ≤
        Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ (by
        simp only [Fintype.card_fun]
        exact Nat.pow_le_pow_right (pow_pos (Fintype.card_pos (α := ZMod q₁)) _) (Fintype.card_subtype_le fun x : Fin (r + 1) × ν => x.1 < l))
    rcases Nat.eq_zero_or_pos (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁))) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      positivity
    · exact (Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hcle)).trans w463900
  have w823810 : 0 ≤ Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ) :=
    Real.log_natCast_nonneg _
  set a : ℝ := S ^ (-14 : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have w340976 : a ≤ 1 / 16 := by
    have h1 : a ≤ S ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have : S⁻¹ ≤ 1 / 16 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have w406841 : S ^ (-42 : ℝ) = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
    norm_num
  have w822509 : (S ^ (-78 : ℝ)) ^ ((3 : ℝ) / 4) ≤ a ^ 3 := by
    rw [← w406841, ← Real.rpow_mul hS0.le]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have w673009 : S ^ (-78 : ℝ) * Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ)
      ≤ a ^ 3 := by
    have w642762 : S ^ (-78 : ℝ) * S ^ 2 = S ^ (-76 : ℝ) := by
      rw [← Real.rpow_natCast S 2, ← Real.rpow_add hS0]
      norm_num
    calc _ ≤ S ^ (-78 : ℝ) * S ^ 2 := mul_le_mul_of_nonneg_left w587115 w551961
      _ = S ^ (-76 : ℝ) := w642762
      _ ≤ S ^ (-42 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = a ^ 3 := w406841
  unfold w883580.w001460
  have hsq : √(3 * (S ^ (-78 : ℝ)) ^ ((3 : ℝ) / 4) + S ^ (-78 : ℝ) *
      Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ)) ≤ a / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  push_cast at hsq ⊢
  linarith

end w920300.v493898.w707759
