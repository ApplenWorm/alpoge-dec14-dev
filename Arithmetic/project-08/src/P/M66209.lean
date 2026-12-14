module
public import P.M31420

@[expose] public section

namespace w387988

open Complex Finset Matrix Real

namespace w447816

def w250954 (a : ZMod 3) : ℤ := ![0, 1, -1] a

def w588224 (u : Fin 3 → ZMod 3) : ℤ :=
  if u 0 + u 1 + u 2 = 0 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 2 then w250954 (u 0 - u 1) else 0

def w015473 (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, -1, 0, 1] a

def w734302 (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, 1, 0, -1] a

def w487312 (c : ZMod 8) : ℤ := ![1, 0, 1, 0, -1, 0, -1, 0] c

def w610876 (a : ZMod 8) : ZMod 16 := ![0, 1, 4, 9, 0, 9, 4, 1] a

def w720188 (a b c : ZMod 8) : ℤ :=
  w015473 a * if c = 0 ∨ c = 4 then w487312 c else w734302 a * w734302 b * w487312 c

def w703833 (n : ℕ) (w : Fin 3 → ZMod 8) : ℤ :=
  if 4 * (w 0 + w 1 + w 2) = 0 ∧
      w610876 (w 0) + w610876 (w 1) + w610876 (w 2) = 2 * (n : ZMod 16) then
    if 4 * w 2 = 0 then w720188 (w 0) (w 1) (w 2)
    else if 4 * w 0 = 0 then w720188 (w 1) (w 2) (w 0) else w720188 (w 2) (w 0) (w 1)
  else 0

def w103676 (n : ℕ) (v : Fin 3 → ℤ) : ℤ :=
  w588224 (fun i => (v i : ZMod 3)) * w703833 n (fun i => (v i : ZMod 8))

def v487102 (c : Fin 6) (a : ZMod 8) : ℤ :=
  ![![0, 1, 0, -1, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1, 0, -1], ![0, 1, 0, -1, 0, 1, 0, -1],
    ![0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, -1, 0]] c a

def w373034 : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]

def w163124 : Fin 6 → ZMod 8 := ![1, 1, 2, 0, 1, 1]

def w634149 (n : ℕ) (j : Fin 6) (i : Fin 3) : Fin 6 :=
  if n = 1 ∨ n = 13 then ![![4, 0, 3], ![4, 3, 0], ![3, 4, 0], ![0, 4, 3], ![0, 3, 4], ![3, 0, 4]] j i
  else ![![5, 1, 2], ![5, 2, 1], ![2, 5, 1], ![1, 5, 2], ![1, 2, 5], ![2, 1, 5]] j i

def w284544 (n : ℕ) (j : Fin 6) : ℤ := if (n = 7 ∨ n = 13) ∧ j.val % 2 = 1 then -1 else 1

def w360505 (n : ℕ) : ℤ := if n = 1 ∨ n = 19 then 1 else -1

theorem w882208 {α : Type*} (w : Fin 3 → α) : ![w 0, w 1, w 2] = w := by
  ext i; fin_cases i <;> rfl

theorem w821077 (a b c : ZMod 3) :
    w588224 ![a, b, c] ^ 2 = if a + b + c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 then 1 else 0 := by
  revert a b c; decide +kernel

theorem w983172 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    w703833 n ![a, b, c] ^ 2 = if 4 * (a + b + c) = 0 ∧
      w610876 a + w610876 b + w610876 c = 2 * (n : ZMod 16) then 1 else 0 := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem w709678 (r : ZMod 16) : w610876 (r.val : ZMod 8) = r ^ 2 := by
  revert r; decide +kernel

theorem w021635 (z : ℤ) : w610876 (z : ZMod 8) = ((z ^ 2 : ℤ) : ZMod 16) := by
  have h : (((z : ZMod 16).cast : ZMod 8)) = (z : ZMod 8) := ZMod.cast_intCast (by norm_num) z
  rw [ZMod.cast_eq_val] at h
  rw [← h, w709678]; push_cast; rfl

theorem w943416 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    2 * w703833 n ![a, b, c] = ∑ j, w284544 n j * ∏ i, v487102 (w634149 n j i) (![a, b, c] i) := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem w866347 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    ∑ j, w284544 n j * ∏ i, v487102 (w373034 (w634149 n j i)) (![a, b, c] i) =
      2 * w360505 n * w703833 n ![a, b, c] := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem w218828 (c : Fin 6) (s x : ZMod 8) (hs : s ^ 2 = 1) (k : ZMod 8) :
    (∑ a ∈ univ.filter (fun a => s * x * a = k + 4), v487102 c a) -
        v487102 (w373034 c) x * ∑ a ∈ univ.filter (fun a => s * w163124 c * a = k + 4), v487102 c a =
      (∑ a ∈ univ.filter (fun a => s * x * a = k), v487102 c a) -
        v487102 (w373034 c) x * ∑ a ∈ univ.filter (fun a => s * w163124 c * a = k), v487102 c a := by
  revert c s x k; decide +kernel

theorem w674275 (t a b c : ZMod 3) (ht : t ≠ 0) (k : ZMod 3) :
    (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = k),
        w588224 ![u.1, u.2.1, u.2.2]) - w588224 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = k),
          w588224 ![u.1, u.2.1, u.2.2] =
      (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = 0),
        w588224 ![u.1, u.2.1, u.2.2]) - w588224 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = 0),
          w588224 ![u.1, u.2.1, u.2.2] := by
  revert t a b c k; decide +kernel

theorem w668101 : ∀ a b : Fin 24, ((a : ℕ) : ZMod 3) = ((b : ℕ) : ZMod 3) →
    ((a : ℕ) : ZMod 8) = ((b : ℕ) : ZMod 8) → a = b := by
  decide +kernel

theorem w539455 (n : ℕ) (v w : Fin 3 → ℤ) : w103676 n (v + 24 • w) = w103676 n v := by
  have h3 : (24 : ZMod 3) = 0 := by decide
  have w376869 : (24 : ZMod 8) = 0 := by decide
  simp [w103676, h3, w376869]

theorem w037169 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (v : Fin 3 → ℤ) :
    w103676 n v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0 := by
  have w694113 : w588224 (fun i => (v i : ZMod 3)) ^ 2 = _ := w821077 (v 0) (v 1) (v 2)
  have w734877 : w703833 n (fun i => (v i : ZMod 8)) ^ 2 = _ := w983172 hn (v 0) (v 1) (v 2)
  have w674330 := ZMod.intCast_eq_intCast_iff' (v 0 + v 1 + v 2) 0 3
  have w399631 := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) 2 3
  have w514551 := ZMod.intCast_eq_intCast_iff' (4 * (v 0 + v 1 + v 2)) 0 8
  have w532452 := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) (2 * n) 16
  push_cast at w674330 w399631 w514551 w532452
  rw [w103676, mul_pow, w694113, w734877, w021635, w021635, w021635]
  push_cast
  simp only [w674330, w399631, w514551, w532452]
  have hq : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hq, Fin.sum_univ_three]
  unfold Int.ModEq
  generalize v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = q
  generalize v 0 + v 1 + v 2 = s
  rcases hn with rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem w748317 {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m] (f : ι → ℤ) (e : ι → ZMod m) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) =
      ∑ k, ((∑ i ∈ univ.filter (fun i => e i = k), f i : ℤ) : ℂ) * ZMod.stdAddChar k := by
  rw [← Finset.sum_fiberwise univ e]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem w883940 (d : ZMod 8 → ℤ) (hd : ∀ k, d (k + 4) = d k) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h4 : (ZMod.stdAddChar (4 : ZMod 8) : ℂ) = -1 := by
    rw [ZMod.stdAddChar_apply, show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by norm_num, ZMod.toCircle_intCast,
      show 2 * (π : ℂ) * I * ((4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) = π * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have h := Fintype.sum_equiv (Equiv.addRight (4 : ZMod 8))
    (fun k => (d (k + 4) : ℂ) * ZMod.stdAddChar (k + 4)) (fun k => (d k : ℂ) * ZMod.stdAddChar k)
    (fun _ => by simp only [Equiv.coe_addRight])
  simp only [hd, AddChar.map_add_eq_mul, h4, mul_neg, mul_one, sum_neg_distrib] at h
  linear_combination -h / 2

theorem w752506 (d : ZMod 3 → ℤ) (hd : ∀ k, d k = d 0) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 one_ne_zero)
  simp only [AddChar.mulShift_apply, one_mul] at h
  rw [sum_congr rfl fun k _ => by rw [hd k], ← mul_sum, h, mul_zero]

theorem w063765 {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 8) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k + 4), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k + 4), f' i =
      (∑ i ∈ univ.filter (fun i => e i = k), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, w748317 f e, w748317 f' e', mul_sum, ← sum_sub_distrib]
  convert w883940 (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem w488865 {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 3) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i =
      (∑ i ∈ univ.filter (fun i => e i = 0), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = 0), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, w748317 f e, w748317 f' e', mul_sum, ← sum_sub_distrib]
  convert w752506 (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem w925737 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 3 → α) → M) :
    ∑ u, F u = ∑ p : α × α × α, F ![p.1, p.2.1, p.2.2] :=
  Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2), fun p => ![p.1, p.2.1, p.2.2], fun u => w882208 u,
    fun _ => rfl⟩ _ _ fun u => congrArg F (w882208 u).symm

noncomputable def w797306 (t : ZMod 3) : ℂ :=
  ∑ u : Fin 3 → ZMod 3, (w588224 u : ℂ) * ZMod.stdAddChar (t * (![2, 1, 0] ⬝ᵥ u))

theorem w136427 (t : ZMod 3) (ht : t ≠ 0) (x : Fin 3 → ZMod 3) :
    ∑ u : Fin 3 → ZMod 3, (w588224 u : ℂ) * ZMod.stdAddChar (t * (x ⬝ᵥ u)) =
      w588224 x * w797306 t := by
  have key := w488865 (fun u : ZMod 3 × ZMod 3 × ZMod 3 => w588224 ![u.1, u.2.1, u.2.2])
    (fun u => w588224 ![u.1, u.2.1, u.2.2]) (fun u => t * (x 0 * u.1 + x 1 * u.2.1 + x 2 * u.2.2))
    (fun u => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2)) (w588224 ![x 0, x 1, x 2])
    (w674275 t (x 0) (x 1) (x 2) ht)
  rw [w882208] at key
  rw [w797306, w925737, w925737]
  convert key using 4 <;> simp [dotProduct, Fin.sum_univ_three]

noncomputable def w070877 (c : Fin 6) (s : ZMod 8) : ℂ :=
  ∑ a, (v487102 c a : ℂ) * ZMod.stdAddChar (s * w163124 c * a)

theorem w737444 (c : Fin 6) (s : ZMod 8) (hs : s ^ 2 = 1) (x : ZMod 8) :
    ∑ a, (v487102 c a : ℂ) * ZMod.stdAddChar (s * x * a) = v487102 (w373034 c) x * w070877 c s :=
  w063765 (v487102 c) (v487102 c) (fun a => s * x * a) (fun a => s * w163124 c * a)
    (v487102 (w373034 c) x) (w218828 c s x hs)

theorem w068884 (s : ZMod 8) (x : Fin 3 → ZMod 8) (f : Fin 3 → ZMod 8 → ℤ) :
    ∑ w : Fin 3 → ZMod 8, (∏ i, (f i (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      ∏ i, ∑ a, (f i a : ℂ) * ZMod.stdAddChar (s * x i * a) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun w _ => ?_
  simp only [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, mul_add, mul_assoc,
    AddChar.map_add_eq_mul]
  ring

theorem w430065 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (j : Fin 6) :
    ∏ i, w070877 (w634149 n j i) s = ∏ i, w070877 (w634149 n 0 i) s := by
  rcases hn with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [w634149, Fin.prod_univ_three, mul_comm, mul_left_comm, mul_assoc]

theorem w684027 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (hs : s ^ 2 = 1)
    (x : Fin 3 → ZMod 8) :
    ∑ w : Fin 3 → ZMod 8, (w703833 n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      w703833 n x * (w360505 n * ∏ i, w070877 (w634149 n 0 i) s) := by
  have hB : ∀ w : Fin 3 → ZMod 8, (w703833 n w : ℂ) =
      ∑ j, (w284544 n j : ℂ) / 2 * ∏ i, (v487102 (w634149 n j i) (w i) : ℂ) := by
    intro w
    have h := w943416 hn (w 0) (w 1) (w 2)
    rw [w882208] at h
    have h' := congrArg (fun z : ℤ => (z : ℂ)) h
    push_cast at h'
    have e : ∑ j, (w284544 n j : ℂ) / 2 * ∏ i, (v487102 (w634149 n j i) (w i) : ℂ) =
        (∑ j, (w284544 n j : ℂ) * ∏ i, (v487102 (w634149 n j i) (w i) : ℂ)) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [e, ← h']
    ring
  have step : ∀ j, ∑ w : Fin 3 → ZMod 8, (∏ i, (v487102 (w634149 n j i) (w i) : ℂ)) *
      ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
        (∏ i, (v487102 (w373034 (w634149 n j i)) (x i) : ℂ)) * ∏ i, w070877 (w634149 n 0 i) s := by
    intro j
    rw [w068884]
    simp only [w737444 _ s hs]
    rw [prod_mul_distrib, w430065 hn]
  have h := w866347 hn (x 0) (x 1) (x 2)
  rw [w882208] at h
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at h'
  calc ∑ w : Fin 3 → ZMod 8, (w703833 n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w))
      = ∑ w : Fin 3 → ZMod 8, ∑ j, (w284544 n j : ℂ) / 2 *
          ((∏ i, (v487102 (w634149 n j i) (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w))) := by
        refine sum_congr rfl fun w _ => ?_
        rw [hB w, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (w284544 n j : ℂ) / 2 * ((∏ i, (v487102 (w373034 (w634149 n j i)) (x i) : ℂ)) *
          ∏ i, w070877 (w634149 n 0 i) s) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, step]
    _ = (∑ j, (w284544 n j : ℂ) * ∏ i, (v487102 (w373034 (w634149 n j i)) (x i) : ℂ)) *
          (∏ i, w070877 (w634149 n 0 i) s) / 2 := by
        rw [sum_mul, sum_div]
        exact sum_congr rfl fun j _ => by ring
    _ = w703833 n x * (w360505 n * ∏ i, w070877 (w634149 n 0 i) s) := by
        rw [h']
        ring

theorem w936052 (t D : ℤ) :
    Complex.exp (-2 * π * I * t * D / 24) =
      ZMod.stdAddChar ((t * D : ℤ) : ZMod 3) * ZMod.stdAddChar ((-3 * t * D : ℤ) : ZMod 8) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ZMod.toCircle_intCast,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

def w783352 (y : Fin 3 → Fin 24) : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) :=
  (fun i => ((y i : ℕ) : ZMod 3), fun i => ((y i : ℕ) : ZMod 8))

theorem w712195 : Function.Bijective w783352 := by
  refine (Fintype.bijective_iff_injective_and_card w783352).2 ⟨fun y y' h => funext fun i => ?_, ?_⟩
  · exact w668101 (y i) (y' i) (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
  · simp [ZMod.card]

theorem w757122 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (t : ℤ) (ht : IsCoprime t 6) :
    ∃ c : ℂ, ∀ x : Fin 3 → ℤ, ∑ y : Fin 3 → Fin 24, (w103676 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * w103676 n x := by
  have h3 : (t : ZMod 3) ≠ 0 := fun h => by
    have := ht.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 h) (by norm_num)
    norm_num [Int.isUnit_iff] at this
  have w376869 : ((-3 * t : ℤ) : ZMod 8) ^ 2 = 1 := by
    have h2 : ¬ (2 : ℤ) ∣ t := fun h => by
      have := ht.isUnit_of_dvd' h (by norm_num)
      norm_num [Int.isUnit_iff] at this
    have hr : (-3 * t) % 8 = 1 ∨ (-3 * t) % 8 = 3 ∨ (-3 * t) % 8 = 5 ∨ (-3 * t) % 8 = 7 := by omega
    have e := ZMod.intCast_mod (-3 * t) 8
    rw [Nat.cast_ofNat] at e
    rw [← e]
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  refine ⟨w797306 t * (w360505 n * ∏ i, w070877 (w634149 n 0 i) ((-3 * t : ℤ) : ZMod 8)),
    fun x => ?_⟩
  have hsplit : ∀ y : Fin 3 → Fin 24, (w103676 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) =
        ((w588224 (w783352 y).1 : ℂ) *
          ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ (w783352 y).1))) *
        ((w703833 n (w783352 y).2 : ℂ) *
          ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ (w783352 y).2))) := by
    intro y
    rw [w936052]
    simp only [w103676, w783352, dotProduct, Int.cast_natCast]
    push_cast
    ring
  have hsum := w712195.sum_comp (fun p : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) =>
    ((w588224 p.1 : ℂ) * ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ p.1))) *
    ((w703833 n p.2 : ℂ) *
      ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ p.2))))
  rw [sum_congr rfl fun y _ => hsplit y, hsum, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, w136427 _ h3, w684027 hn _ w376869]
  simp only [w103676]
  push_cast
  ring

end w447816

open w447816 in
theorem w688770 : w447816 := fun _ hn =>
  ⟨w103676 _, w037169 hn, w539455 _, w757122 hn⟩

end w387988
