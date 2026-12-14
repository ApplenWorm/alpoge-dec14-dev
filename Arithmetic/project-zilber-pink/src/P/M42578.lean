module
public import P.M45975

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w883580.v589840
open w357961 w357961.w080701 Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℝ≥0 :=
  ∑ i, if x i = v then w i else 0

def w690952 (x : ι → OnePoint (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image x

def w336717 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : ℝ :=
  (w322081 (w690952 x) (push w x) : ℝ) ^ 2 - (max (w387250 (w690952 x) (push w x)) 0) ^ 2

def w608385 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  w827764 Finset.univ fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0

def w839332 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : Prop :=
  ((Finset.univ.filter fun v => w608385 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
    w608385 w x i (x i) = x i

variable (w : ι → ℝ≥0)

theorem w810437 (x : ι → OnePoint (ZMod p)) : 0 ≤ w336717 w x := by
  unfold w336717
  have h1 := w707304 (w690952 x) (push w x)
  have h0 : (0 : ℝ) ≤ max (w387250 (w690952 x) (push w x)) 0 := le_max_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg h0 h0)]

theorem w864662 (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    w608385 w (Function.update x i v) i = w608385 w x i := by
  unfold w608385
  congr 1
  funext u
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · rw [Function.update_of_ne hj]

theorem w576477 (x : ι → OnePoint (ZMod p)) (P : OnePoint (ZMod p) → Prop) :
    ∑ v ∈ w690952 x with P v, (push w x v : ℝ) = ∑ i, if P (x i) then (w i : ℝ) else 0 := by
  simp only [push, NNReal.coe_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : x i ∈ w690952 x := Finset.mem_image_of_mem x (Finset.mem_univ i)
  by_cases hP : P (x i)
  · rw [Finset.sum_eq_single (x i)]
    · simp [hP]
    · intro v _ w573381
      simp [Ne.symm w573381]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hx, hP⟩) h
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun v w573381 => ?_
    have hv' := (Finset.mem_filter.1 w573381).2
    have : x i ≠ v := fun h => hP (h ▸ hv')
    simp [this]

theorem w498568 (x : ι → OnePoint (ZMod p)) : ∑ v ∈ w690952 x, (push w x v : ℝ) = ∑ i, (w i : ℝ) := by
  have h := w576477 w x fun _ => True
  simpa using h

theorem w556728 (x : ι → OnePoint (ZMod p)) :
    (fun v => if v ∈ w690952 x then push w x v else 0) = push w x := by
  funext v
  by_cases w573381 : v ∈ w690952 x
  · simp [w573381]
  · rw [if_neg w573381]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x i ≠ v := fun h => w573381 (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    simp [this]

theorem w381749 (x : ι → OnePoint (ZMod p)) (i : ι) :
    ∑ v, |(push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ)| = w i := by
  have hd : ∀ v, (push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ) =
      if x i = v then (w i : ℝ) else 0 := by
    intro v
    simp only [push, NNReal.coe_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · by_cases h : x i = v <;> simp [h]
    · intro j _ hj
      by_cases h : x j = v <;> simp [h, hj]
    · simp
  simp_rw [hd]
  have ha : ∀ v, |(if x i = v then (w i : ℝ) else 0)| = if x i = v then (w i : ℝ) else 0 := by
    intro v
    split_ifs <;> simp
  simp_rw [ha]
  simp

theorem w818890 {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (w976298 : ∑ i, (w i : ℝ) ≤ 2 * p) (x : ι → OnePoint (ZMod p)) :
    w336717 w x ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
      2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if w839332 w x i then 1 else 0) := by
  have w522544 : (0 : ℝ) ≤ w322081 (w690952 x) (push w x) := NNReal.coe_nonneg _
  have w532320 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / p := by positivity
  have hmax := w707304 (w690952 x) (push w x)
  have w286259 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) * (if w839332 w x i then 1 else 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have w596486 : 0 ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if w839332 w x i then 1 else 0) := by positivity
  have w647923 : w336717 w x ≤ (w322081 (w690952 x) (push w x) : ℝ) ^ 2 := by
    unfold w336717
    nlinarith [sq_nonneg (max (w387250 (w690952 x) (push w x)) 0)]
  by_cases hA : (w322081 (w690952 x) (push w x) : ℝ) ≤ max a ((Fintype.card ι : ℝ) / p) ∨
      (w322081 (w690952 x) (push w x) : ℝ) ≤ w387250 (w690952 x) (push w x)
  · rcases hA with hA | hA
    · have hsq : (w322081 (w690952 x) (push w x) : ℝ) ^ 2 ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 := by
        rcases le_total a ((Fintype.card ι : ℝ) / p) with h | h
        · rw [max_eq_right h] at hA
          nlinarith [mul_le_mul hA hA w522544 w532320, sq_nonneg a]
        · rw [max_eq_left h] at hA
          nlinarith [mul_le_mul hA hA w522544 (le_trans w522544 hA), sq_nonneg ((Fintype.card ι : ℝ) / p)]
      linarith
    · have h0 : w336717 w x = 0 := by
        unfold w336717
        have : max (w387250 (w690952 x) (push w x)) 0 = w322081 (w690952 x) (push w x) :=
          le_antisymm hmax (le_max_of_le_left hA)
        rw [this]
        ring
      rw [h0]
      nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]
  push_neg at hA
  obtain ⟨hA1, hA2⟩ := hA
  set N := w690952 x with hN
  set ω := push w x with hω
  have w989983 : ∑ v ∈ N, (ω v : ℝ) = ∑ i, (w i : ℝ) := w498568 w x
  have w712323 : (N.card : ℝ) ≤ Fintype.card ι := by
    have : N.card ≤ Fintype.card ι := (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
    exact_mod_cast this
  have w616547 : (w322081 N ω : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := w442408 N ω
    rw [← w989983]
    exact_mod_cast h
  have w702062 : 0 < a := by
    by_contra h
    push_neg at h
    have hw0 : ∑ i, (w i : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun i _ => (ha i).trans h
    have : (Fintype.card ι : ℝ) / p < w322081 N ω := lt_of_le_of_lt (le_max_right _ _) hA1
    linarith
  have hfix := w545431 N ω (by rw [w989983]; exact w976298) w702062 (by
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) hA1) (max_lt ?_ hA2)
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_max_right _ _) hA1)
    exact div_le_div_of_nonneg_right w712323 (Nat.cast_nonneg _))
  have w922592 : ∑ i, (w i : ℝ) ≤ Fintype.card ι * a := by
    calc ∑ i, (w i : ℝ) ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => ha i
      _ = Fintype.card ι * a := by simp [Finset.sum_const, Finset.card_univ]
  have w774790 : ((Finset.univ.filter fun v => w827764 N ω v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 := by
    refine hfix.trans ?_
    have : (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * a) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity), w989983]
      calc (∑ i, (w i : ℝ)) * N.card ≤ (Fintype.card ι * a) * Fintype.card ι :=
            mul_le_mul w922592 w712323 (Nat.cast_nonneg _) (by positivity)
        _ = (Fintype.card ι : ℝ) ^ 2 / 2 * (2 * a) := by ring
    linarith
  have w870033 : (0 : ℝ) < w322081 N ω := lt_of_lt_of_le w702062 (le_max_left _ _) |>.trans hA1
  have w082940 : 0 < w322081 N ω := by exact_mod_cast w870033
  have hU := w527945 N ω
  rw [hN, hω, w556728 w x, ← hN, ← hω] at hU
  obtain ⟨w563258, hUp⟩ := hU
  have w302139 := hUp w082940
  have hoff : ∀ i, w608385 w x i = w827764 N ω := by
    intro i
    have hsum := w381749 w x i
    have hlip := w780836 Finset.univ ω (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)
    rw [hsum, w563258] at hlip
    have hwa : (w i : ℝ) < w322081 N ω := lt_of_le_of_lt (ha i) (lt_of_le_of_lt (le_max_left _ _) hA1)
    have w345261 : (0 : ℝ) < w322081 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      have := (abs_le.1 hlip).2
      linarith
    by_contra w713276
    have hne' : w827764 Finset.univ ω ≠ w827764 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      rw [w302139]
      exact fun h => w713276 h.symm
    rcases w422207 Finset.univ ω _ hne' with h | h
    · rw [w563258] at h
      have h2 : (0 : ℝ≥0) < min (w322081 N ω)
          (w322081 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)) :=
        lt_min w082940 (by exact_mod_cast w345261)
      rw [h] at h2
      exact lt_irrefl _ h2
    · rw [hsum, w563258] at h
      linarith
  have w483893 := w941304 N ω w082940
  rw [w989983, hN, hω, w576477 w x (fun v => w827764 (w690952 x) (push w x) v = v), ← hN, ← hω] at w483893
  have w373821 : ∑ i, (if w827764 N ω (x i) = x i then (w i : ℝ) else 0) ≤
      ∑ i, (w i : ℝ) * (if w839332 w x i then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : w827764 N ω (x i) = x i
    · have hb : w839332 w x i := ⟨by rw [hoff i]; exact w774790, by rw [hoff i]; exact h⟩
      simp [h, hb]
    · rw [if_neg h]
      exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h2 : ∑ i, (w i : ℝ) ≤ 2 * ∑ i, (w i : ℝ) * (if w839332 w x i then 1 else 0) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 w286259
  calc w336717 w x ≤ (w322081 N ω : ℝ) ^ 2 := w647923
    _ ≤ (∑ i, (w i : ℝ)) ^ 2 := pow_le_pow_left₀ w522544 w616547 2
    _ ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if w839332 w x i then 1 else 0) := by nlinarith [h3]
    _ ≤ _ := by nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

omit [Fact p.Prime] in
theorem w882828 (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fact p.Prime] in
theorem w902233 (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
  let e : (∀ j, T j) × T i ≃ (∀ j, T j) × T i :=
    { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
      invFun := fun q => (Function.update q.1 i q.2, q.1 i)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hP : ∀ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = (π i (t i) : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
    intro t
    have h := w882828 π i t (t i)
    rwa [Function.update_eq_self] at h
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← e.sum_comp]
  refine Fintype.sum_congr _ _ fun q => ?_
  obtain ⟨t, s⟩ := q
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self, Function.update_self]
  rw [w882828 π i t s, hP t]
  ring

omit [Fact p.Prime] in
theorem w245632 (hπ : ∀ i, ∑ t, π i t = 1) : ∑ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = 1 := by
  rw [← Fintype.prod_sum (fun j (s : T j) => (π j s : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  exact_mod_cast hπ i

theorem w053348 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    (i : ι) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (if w839332 w (fun j => cls j (t j)) i then 1 else 0) ≤
      ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
  have w401770 : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun t _ => by split_ifs <;> simp) (hρ i OnePoint.infty)
  have hπi : ∑ s, (π i s : ℝ) = 1 := by exact_mod_cast hπ i
  set G : (∀ j, T j) → ℝ := fun t => if w839332 w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hinner : ∀ t : ∀ j, T j, ∑ s, (π i s : ℝ) * G (Function.update t i s) ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
    intro t
    set x : ι → OnePoint (ZMod p) := fun j => cls j (t j) with hx
    have w500772 : ∀ s, (fun j => cls j (Function.update t i s j)) = Function.update x i (cls i s) := by
      intro s
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hx]
    have w391614 : ∀ s, G (Function.update t i s) =
        if ((Finset.univ.filter fun v => w608385 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
          w608385 w x i (cls i s) = cls i s then 1 else 0 := by
      intro s
      simp only [hG, w500772 s, w839332, w864662, Function.update_self]
    simp_rw [w391614]
    by_cases hC : ((Finset.univ.filter fun v => w608385 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1
    · have h1 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => w608385 w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ w608385 w x i (cls i s) = cls i s then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v => w608385 w x i v = v), if cls i s = v then (π i s : ℝ) else 0 := by
        intro s
        rw [Finset.sum_ite_eq]
        simp [hC]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ v ∈ Finset.univ.filter (fun v => w608385 w x i v = v), ∑ s, (if cls i s = v then (π i s : ℝ) else 0)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v => w608385 w x i v = v), ρ := Finset.sum_le_sum fun v _ => hρ i v
        _ = ((Finset.univ.filter fun v => w608385 w x i v = v).card : ℝ) * ρ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) * ρ := mul_le_mul_of_nonneg_right hC w401770
        _ = _ := by ring
    · have h0 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => w608385 w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ w608385 w x i (cls i s) = cls i s then 1 else 0) = 0 := by
        intro s
        simp [hC]
      simp_rw [h0]
      simp only [Finset.sum_const_zero]
      positivity
  calc ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * G t
      = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hπi]
        ring
    _ = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) :=
        (w902233 π i G).symm
    _ = ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * ∑ s, (π i s : ℝ) * G (Function.update t i s) := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hinner t) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ = ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
        rw [← Finset.sum_mul, w245632 π hπ, one_mul]

theorem w344747 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (w976298 : ∑ i, (w i : ℝ) ≤ 2 * p) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * w336717 w (fun j => cls j (t j)) ≤
      a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2 := by
  set A : ℝ := a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 with hA
  set Ω : ℝ := ∑ i, (w i : ℝ) with w960449
  set P : (∀ j, T j) → ℝ := fun t => ∏ j, (π j (t j) : ℝ) with hP
  set G : ι → (∀ j, T j) → ℝ := fun i t => if w839332 w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _
  have w286259 : 0 ≤ Ω := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have w703883 : ∑ t, P t = 1 := w245632 π hπ
  have w373821 : ∀ i, ∑ t, P t * G i t ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := fun i => w053348 w cls π hπ hρ i
  have w167635 : ∀ t, w336717 w (fun j => cls j (t j)) ≤ A + 2 * Ω * ∑ i, (w i : ℝ) * G i t :=
    fun t => w818890 w ha w976298 _
  have e1 : ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) = 2 * Ω * ∑ i, (w i : ℝ) * ∑ t, P t * G i t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have e2 : ∑ i, (w i : ℝ) * ∑ t, P t * G i t ≤ ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (w373821 i) (NNReal.coe_nonneg _)
  have w694113 : ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) =
      Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) := by
    rw [← Finset.sum_mul]
  calc ∑ t, P t * w336717 w (fun j => cls j (t j))
      ≤ ∑ t, P t * (A + 2 * Ω * ∑ i, (w i : ℝ) * G i t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (w167635 t) (hP0 t)
    _ = ∑ t, (A * P t + P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t)) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = A * ∑ t, P t + ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ A * 1 + 2 * Ω * (Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1))) := by
        rw [w703883, e1, ← w694113]
        have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * Ω)
        linarith
    _ = A + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * Ω ^ 2 := by ring

end w883580.v589840
