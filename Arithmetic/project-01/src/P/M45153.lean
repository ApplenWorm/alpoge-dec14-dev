import P.M01580
import P.M49435

set_option autoImplicit false
noncomputable section
namespace w901613.T
open Finset NumberField Matrix Polynomial
variable {L : Type} [Field L] {v : AbsoluteValue L ℝ} {w ε : ℝ} {n n' : ℕ}

def w668408 (v : AbsoluteValue L ℝ) (w : ℝ) : Prop := 1 ≤ w ∧ ∀ (ι : Type) (s : Finset ι) (f : ι → L) (B : ℝ) (j : ℕ), 0 ≤ B →
  s.card ≤ 2 ^ j → (∀ i ∈ s, v (f i) ≤ B) → v (∑ i ∈ s, f i) ≤ w ^ j * B
theorem w277525 : w668408 v 2 := ⟨one_le_two, fun _ s f B j a b c => (v.sum_le s f).trans ((sum_le_card_nsmul _ _ _ c).trans (by
  rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) a))⟩
theorem w537894 (h : ∀ a b, v (a + b) ≤ max (v a) (v b)) : w668408 v 1 := ⟨le_rfl, fun _ s f B _ a _ c => by
  rw [one_pow, one_mul]
  exact sum_induction f (fun x => v x ≤ B) (fun x y p q => (h x y).trans (max_le p q)) (by simpa using a) c⟩
theorem w668408.add (h : w668408 v w) {a b : L} {B : ℝ} (p : v a ≤ B) (q : v b ≤ B) : v (a + b) ≤ w * B := by
  simpa using h.2 _ univ ![a, b] B 1 ((v.nonneg a).trans p) (by simp) (by simp [p, q])
theorem v650697 [NumberField L] {ι S J : Type} [Fintype ι] [Fintype S] [Fintype J] (z : ι → L) (y : J → S → L) (w253539 : ∀ j, y j ≠ 0)
    (e : J → ℕ) (C : ℕ) (h : ∀ v w, w668408 v w → ∀ i, v (z i) ≤ w ^ C * ∏ j, (⨆ s, v (y j s)) ^ e j) :
    w168457 z ≤ C + ∑ j, e j * w168457 (y j) := by
  obtain rfl | z0 := eq_or_ne z 0
  · exact w214858.trans_le (add_nonneg C.cast_nonneg (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (w779849 _)))
  have pos : ∀ (v : AbsoluteValue L ℝ) {κ : Type} [Fintype κ] {x : κ → L}, x ≠ 0 → 0 < ⨆ i, v (x i) := fun v _ _ x a =>
    let ⟨i, b⟩ := Function.ne_iff.1 a
    (v.pos b).trans_le (Finite.le_ciSup (fun i => v (x i)) i)
  have k : ∀ v w, w668408 v w → Real.log (⨆ i, v (z i)) ≤ C * Real.log w + ∑ j, e j * Real.log (⨆ s, v (y j s)) := fun v w a => by
    have p := fun j (_ : j ∈ univ) => pow_pos (pos v (w253539 j)) (e j)
    have w579066 := pow_pos (one_pos.trans_le a.1) C
    refine (Real.log_le_log (pos v z0) (Real.iSup_le (h v w a) (mul_pos w579066 (prod_pos p)).le)).trans_eq ?_
    simp only [Real.log_mul w579066.ne' (prod_pos p).ne', Real.log_prod fun j a => (p j a).ne', Real.log_pow]
  obtain ⟨f, a⟩ := w955610.w074820 z0
  choose f' a' using fun j => w955610.w074820 (w253539 j)
  obtain ⟨T, hT⟩ := (f.union (Set.finite_iUnion f')).exists_finset_coe
  rw [finsum_eq_sum_of_support_subset _ (Set.subset_union_left.trans hT.ge)] at a
  replace a' := fun j => (a' j).trans (congrArg _ (finsum_eq_sum_of_support_subset _
    (((Set.subset_iUnion _ j).trans Set.subset_union_right).trans hT.ge)))
  simp only [w168457, ← mul_div_assoc, ← sum_div]
  rw [add_div' _ _ _ (v778051 L).ne', div_le_div_iff_of_pos_right (v778051 L), a, ← InfinitePlace.sum_mult_eq]
  simp only [a', mul_add, sum_add_distrib, mul_sum, Nat.cast_sum]
  rw [← add_assoc, sum_comm, ← sum_add_distrib, sum_comm (t := T)]
  refine add_le_add (sum_le_sum fun v _ => ?_) (sum_le_sum fun v _ =>
    (k v.1 1 (w537894 v.add_le)).trans_eq (by rw [Real.log_one, mul_zero, zero_add]; rfl))
  simp only [mul_left_comm (e _ : ℝ), ← mul_sum]
  rw [mul_comm (C : ℝ), ← mul_add]
  exact mul_le_mul_of_nonneg_left ((k v.1 2 w277525).trans (add_le_add_left (mul_le_of_le_one_right C.cast_nonneg
    (by linarith [Real.log_two_lt_d9])) _)) (Nat.cast_nonneg _)
theorem w227080 {ι κ W : Type} [Fintype ι] [Fintype κ] [AddCommGroup W] [Module L W] {x : ι → W} (h : LinearIndependent L x)
    (y : κ → W) (a : ∀ i, ∃ c : κ → L, ∑ l, c l • y l = x i) : Fintype.card ι ≤ Module.finrank L (Submodule.span L (Set.range y)) :=
  have := Module.Finite.span_of_finite L (Set.finite_range y)
  (LinearIndependent.of_comp (v := fun i => ⟨x i, (Submodule.mem_span_range_iff_exists_fun L).2 (a i)⟩)
    (Submodule.subtype _) h).fintype_card_le_finrank
def w056596 (v : AbsoluteValue L ℝ) (w ε : ℝ) (n : ℕ) (y z : L) : Prop := v (y - z) ≤ w ^ n * ε * v y
section
variable (h : w668408 v w) (e0 : 0 ≤ ε) (e1 : ε ≤ 1)
include h e0
theorem w056596.rfl (y : L) : w056596 v w ε n y y := by
  have := h.1
  rw [w056596, sub_self, map_zero]; positivity
include e1
theorem w056596.mul {y z y' z' : L} (a : w056596 v w ε n y z) (b : w056596 v w ε n' y' z') : w056596 v w ε (n + (n' + 2)) (y * y') (z * z') := by
  have w247127 := h.1
  have c : v z' ≤ w * (w ^ n' * v y') := by
    have := h.add (le_mul_of_one_le_left (v.nonneg y') (one_le_pow₀ (n := n') w247127)) (((v.map_neg _).trans_le b).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) e1) (v.nonneg _)))
    rwa [neg_sub, add_sub_cancel] at this
  rw [w056596, show y * y' - z * z' = (y - z) * z' + y * (y' - z') by ring]
  refine (h.add (B := w ^ n * ε * v y * (w * (w ^ n' * v y'))) ?_ ?_).trans_eq (by rw [map_mul]; ring) <;> rw [map_mul]
  · exact mul_le_mul a c (v.nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_left b (v.nonneg _)).trans
      ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := n + 1) w247127)).trans_eq (by ring))
theorem w056596.v227210 {ι : Type} (s : Finset ι) {y z : ι → L} (a : ∀ i, w056596 v w ε n (y i) (z i)) :
    w056596 v w ε (s.card * (n + 2)) (∏ i ∈ s, y i) (∏ i ∈ s, z i) := by
  induction s using cons_induction with
  | empty => exact w056596.rfl h e0 _
  | cons i s _ ih =>
    rw [prod_cons, prod_cons, card_cons, add_one_mul, mul_comm (y i), mul_comm (z i)]
    exact ih.mul h e0 e1 (a i)
theorem w056596.fin {r : ℕ} {y z : Fin r → L} (a : ∀ i, w056596 v w ε n (y i) (z i)) :
    w056596 v w ε (r * (n + 2)) (∏ i, y i) (∏ i, z i) := by simpa only [card_fin] using w056596.v227210 h e0 e1 univ a
theorem w874586 {r : ℕ} {A A' : Matrix (Fin r) (Fin r) L} {B : Fin r → ℝ} (a : ∀ i j, w056596 v w ε n (A i j) (A' i j))
    (b : ∀ i j, v (A i j) ≤ B i) (z : A'.det = 0) : v A.det ≤ w ^ (r * r + r * (n + 2)) * ε * ∏ i, B i := by
  have w247127 := h.1
  have w858269 : ∀ i, 0 ≤ B i := fun i => (v.nonneg _).trans (b i i)
  rw [← sub_zero A.det, ← z, det_apply, det_apply, ← sum_sub_distrib, pow_add, mul_assoc, mul_assoc]
  refine h.2 _ _ _ _ _ (mul_nonneg (by positivity) (mul_nonneg e0 (prod_nonneg fun i _ => w858269 i))) ?_ fun σ _ => ?_
  · rw [card_univ, Fintype.card_perm, Fintype.card_fin, pow_mul]
    exact (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le r)
  · rw [← smul_sub, v.map_units_int_smul, ← mul_assoc, ← Equiv.prod_comp σ B]
    refine (w056596.v227210 h e0 e1 univ fun i => a (σ i) i).trans ?_
    rw [card_fin, map_prod]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => b _ _) (by positivity)
end

variable {P S : Type} [Fintype S] {m : ℕ}
def w939384 (c : S → L) (α β : S → Fin m → L) (ξ η : P → L) (p : P) (s : S) : L := c s * ∏ j, (α s j * ξ p + β s j * η p)
structure v327689 (P S : Type) where
  (κ r : ℕ)
  ρ : Fin r → P
  col : Fin r → Fin κ → S
def v327689.D (μ : v327689 P S) (x : P → S → L) : L := (of fun i j => ∏ a, x (μ.ρ i) (μ.col j a)).det
def v327689.B (μ : v327689 P S) (x : P → S → L) (v : AbsoluteValue L ℝ) : ℝ := ∏ i, (⨆ s, v (x (μ.ρ i) s)) ^ μ.κ
def ex (m κ r : ℕ) : ℕ := r * r + r * (κ * (0 + (m * (0 + 2) + 2) + 2) + 2) + 1
theorem v327689.row (μ : v327689 P S) (x : P → S → L) (i j) : v (∏ a, x (μ.ρ i) (μ.col j a)) ≤ (⨆ s, v (x (μ.ρ i) s)) ^ μ.κ := by
  rw [map_prod]
  exact (prod_le_prod₀ (fun _ _ => v.nonneg _) fun a _ => Finite.le_ciSup (fun s => v (x (μ.ρ i) s)) _).trans_eq (by simp)
theorem v327689.w713449 (μ : v327689 P S) (x : P → S → L) : 0 ≤ μ.B x v :=
  prod_nonneg fun _ _ => pow_nonneg (Real.iSup_nonneg fun _ => v.nonneg _) _
theorem v327689.le (h : w668408 v w) (μ : v327689 P S) (w575353 : 0 < μ.r) (x : P → S → L) : w * v (μ.D x) ≤ w ^ ex m μ.κ μ.r * μ.B x v := by
  have w247127 := h.1
  rw [ex, pow_succ', mul_assoc]
  refine mul_le_mul_of_nonneg_left ((w874586 h zero_le_one le_rfl (A' := 0) (fun i j => ?_) (μ.row x)
    (det_eq_zero_of_row_eq_zero ⟨0, w575353⟩ fun _ => rfl)).trans_eq (congrArg (· * _) (mul_one _))) (by positivity)
  rw [w056596, Matrix.zero_apply, sub_zero, mul_one]
  exact le_mul_of_one_le_left (v.nonneg _) (one_le_pow₀ w247127)
variable {c : S → L} {α β : S → Fin m → L} {ξ η : P → L}
theorem v992182 (h : w668408 v w) {θ : ℝ} (hθ : w < θ) (μ : v327689 P S) (I : S → Finset (Fin m)) {k : ℕ}
    (hI : ∀ j a, (I (μ.col j a)).card ≤ k) (R : Finset (Fin μ.r)) (hR : μ.κ * k + 1 < R.card)
    (a : ∀ i ∈ R, η (μ.ρ i) ≠ 0 ∧ ∀ s, ∀ j ∉ I s, θ * v (α s j * ξ (μ.ρ i)) ≤ v (β s j * η (μ.ρ i))) :
    θ * v (μ.D (w939384 c α β ξ η)) ≤ w ^ ex m μ.κ μ.r * μ.B (w939384 c α β ξ η) v := by
  have w247127 := h.1
  have t0 : 0 < θ := by linarith
  have e0 : 0 ≤ w / θ := by positivity
  have e1 := (div_le_one t0).2 hθ.le
  rw [← le_div_iff₀' t0, ex, pow_succ, mul_div_right_comm, mul_div_assoc]
  refine w874586 h e0 e1 (A' := of fun i j => ∏ a, c (μ.col j a) * ∏ l, if i ∈ R ∧ l ∉ I (μ.col j a) then
    β (μ.col j a) l * η (μ.ρ i) else α (μ.col j a) l * ξ (μ.ρ i) + β (μ.col j a) l * η (μ.ρ i)) (fun i j => ?_) (μ.row _)
    (by_contra fun z => ?_)
  · refine w056596.fin h e0 e1 fun b => (w056596.rfl h e0 _).mul h e0 e1 (w056596.fin h e0 e1 fun l => ?_)
    split_ifs with d
    swap
    · exact w056596.rfl h e0 _
    have p := (a i d.1).2 _ l d.2
    rw [w056596, add_sub_cancel_right, pow_zero, one_mul, div_mul_eq_mul_div, le_div_iff₀' t0]
    generalize α _ l * _ = y at *
    generalize β _ l * _ = z at *
    have q := h.add (le_max_left (v (y + z)) (v y)) ((v.map_neg y).trans_le (le_max_right _ _))
    rw [add_neg_cancel_comm] at q
    rcases max_cases (v (y + z)) (v y) with u | u <;> rw [u.1] at q <;> nlinarith [v.nonneg (y + z)]
  · let Q : Fin μ.r → L[X] := fun j => ∏ a, C (c (μ.col j a)) * ∏ l,
      if l ∈ I (μ.col j a) then C (α (μ.col j a) l) * X + C (β (μ.col j a) l) else C (β (μ.col j a) l)
    have d : ∀ j, (Q j).natDegree < μ.κ * k + 1 := fun j => Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans
      ((sum_le_card_nsmul _ _ k fun b _ => (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans
        ((sum_le_sum (g := fun l => if l ∈ I (μ.col j b) then 1 else 0) fun l _ => by
          split_ifs
          exacts [natDegree_linear_le, (natDegree_C _).le]).trans (by simpa using hI j b)))).trans (by simp)))
    refine (hR.trans_le ?_).false
    have := (linearIndependent_rows_of_det_ne_zero z).comp _ (Subtype.val_injective (p := (· ∈ R)))
    simpa using (w227080 this (fun (l : Fin (μ.κ * k + 1)) j => (Q j).coeff l) fun i =>
      ⟨fun l => (η (μ.ρ i) ^ m) ^ μ.κ * (ξ (μ.ρ i) / η (μ.ρ i)) ^ (l : ℕ), funext fun j => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_comm (_ ^ (_ : ℕ)) ((Q j).coeff _)]
        rw [Fin.sum_univ_eq_sum_range fun l => (Q j).coeff l * _ ^ l, ← eval_eq_sum_range' (d j), eval_prod,
          ← Fin.prod_const, ← prod_mul_distrib]
        refine prod_congr rfl fun b _ => ?_
        rw [eval_mul, eval_C, eval_prod, mul_left_comm, ← Fin.prod_const, ← prod_mul_distrib]
        refine congrArg _ (prod_congr rfl fun l _ => ?_)
        have := (a i i.2).1
        by_cases u : l ∈ I (μ.col j b)
        · rw [if_pos u, if_neg fun z => z.2 u, eval_add, eval_mul, eval_C, eval_X, eval_C]
          field_simp
        · rw [if_neg u, if_pos ⟨i.2, u⟩, eval_C, mul_comm]⟩).trans (finrank_range_le_card _)
theorem w938749 {J : Type} [Fintype J] (a b : J → ℝ) (a0 : ∀ j, 0 ≤ a j) {θ : ℝ} (h : 1 ≤ θ) :
    ∃ i ≤ Fintype.card J, ∀ j, b j ≤ θ ^ (2 * i) * a j ∨ θ ^ (2 * i + 2) * a j ≤ b j := by
  by_contra! n
  choose f f1 f2 using fun i : Fin (Fintype.card J + 1) => n i (Nat.le_of_lt_succ i.2)
  simpa using Fintype.card_le_of_injective f (Function.Injective.of_lt_imp_ne fun i j c e => ((f2 i).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (show _ ≤ 2 * j.1 by omega)) (a0 _))).not_gt (e ▸ f1 j))
theorem w739387 {F : Type} [Field F] [Fintype F] (u : Fin n ↪ F) (hn : 2 * n ≤ Fintype.card F) (f : F → ℝ)
    (f1 : ∀ x, 1 ≤ f x ^ 2) {t : ℝ} (h : ∀ a, a ≠ 0 → ∀ b, (∑ i, f (a * u i + b)) ^ 2 ≤ t) : n ≤ 2 * t := by
  classical
  have t0 : 0 ≤ t := (sq_nonneg _).trans (h 1 one_ne_zero 0)
  have s1 : (Fintype.card F : ℝ) ≤ ∑ x, f x ^ 2 := by simpa using sum_le_sum fun x (_ : x ∈ univ) => f1 x
  have s2 : ∑ a, ∑ b, (∑ i, f (a * u i + b)) ^ 2 ≤ n ^ 2 * ∑ x, f x ^ 2 + Fintype.card F * (Fintype.card F * t) := by
    rw [← add_sum_erase _ _ (mem_univ 0)]
    refine add_le_add (by simp [mul_pow, mul_sum]) ((sum_le_card_nsmul _ _ _ fun a b =>
      sum_le_card_nsmul _ _ t fun c _ => h a (mem_erase.1 b).1 c).trans ?_)
    simp only [nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (by positivity)
  have w624511 : n * (Fintype.card F * ∑ x, f x ^ 2) ≤ ∑ a, ∑ b, (∑ i, f (a * u i + b)) ^ 2 := by
    simp only [sq, sum_mul_sum]
    rw [← Fintype.sum_prod_type', sum_comm, ← nsmul_eq_mul]
    refine le_of_eq_of_le (by rw [card_fin]) (card_nsmul_le_sum univ _ _ fun i _ => ?_)
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => ?_) (mem_univ i))
    · rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_congr rfl fun a _ => (Equiv.sum_comp (Equiv.addLeft (a * u i)) fun x => f x * f x).symm
    obtain rfl | e := eq_or_ne i j
    · exact sum_nonneg fun _ _ => mul_self_nonneg _
    rw [(Finite.injective_iff_bijective.1 (show Function.Injective fun p : F × F => (p.1 * u i + p.2, p.1 * u j + p.2) from
      fun p q z => ?_)).sum_comp fun p => f p.1 * f p.2, Fintype.sum_prod_type, ← sum_mul_sum]
    · exact mul_self_nonneg _
    obtain ⟨z, z'⟩ := Prod.mk.inj z
    have : p.1 = q.1 := mul_right_cancel₀ (sub_ne_zero.2 (u.injective.ne e)) (by linear_combination z - z')
    exact Prod.ext this (by linear_combination z - u i * this)
  have p0 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have : (2 * n : ℝ) ≤ Fintype.card F := by exact_mod_cast hn
  have n0 := n.cast_nonneg (α := ℝ)
  refine le_of_mul_le_mul_left ?_ (mul_pos p0 p0)
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul (show (Fintype.card F : ℝ) / 2 ≤ Fintype.card F - n by linarith) s1
    p0.le (by linarith)) n0]

end w901613.T
