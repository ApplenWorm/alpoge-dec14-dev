import P.M03217

set_option autoImplicit false
noncomputable section
namespace w299695
open w810138 Matrix Complex
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g : ℕ}

namespace v921748
variable {ν : Type} {φ : ν → w541248 g → ℂ} {b b' : ℕ} {f f' : w541248 g → ℂ}
theorem const (z : ℂ) : v921748 φ b fun _ => z := ⟨.C z, by simp, fun _ _ => by simp⟩
theorem v910903 (a : ν) : v921748 φ 1 (φ a) := ⟨.X a, by simp, fun _ _ => by simp⟩
theorem mono (h : v921748 φ b f) (hb : b ≤ b' := by norm_num) : v921748 φ b' f := let ⟨P, h1, h2⟩ := h; ⟨P, h1.trans hb, h2⟩
theorem congr (h : v921748 φ b f) (e : ∀ v ∈ w583508 g, f' v = f v) : v921748 φ b f' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun v w573381 => (e v w573381).trans (h2 v w573381)⟩
theorem add (h : v921748 φ b f) (h' : v921748 φ b f') : v921748 φ b fun v => f v + f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun v w573381 => by rw [map_add, ← h2 v w573381, ← h4 v w573381]⟩
theorem mul (h : v921748 φ b f) (h' : v921748 φ b' f') : v921748 φ (b + b') fun v => f v * f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun v w573381 => by rw [map_mul, ← h2 v w573381, ← h4 v w573381]⟩
theorem w040872 (z : ℂ) (h : v921748 φ b f) : v921748 φ b fun v => z * f v := ((const z : v921748 φ 0 _).mul h).mono (by omega)
theorem v480196 (h : v921748 φ b f) : v921748 φ b fun v => -f v := (h.w040872 (-1)).congr fun _ _ => by ring
theorem v121055 (h : v921748 φ b f) (h' : v921748 φ b f') : v921748 φ b fun v => f v - f' v := (h.add h'.v480196).congr fun _ _ => by ring
theorem v078602 {ι : Type} (s : Finset ι) {F : ι → w541248 g → ℂ} (h : ∀ i, v921748 φ b (F i)) : v921748 φ b fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ _ => Finset.sum_insert ha
theorem v227210 {ι : Type} (s : Finset ι) {F : ι → w541248 g → ℂ} (h : ∀ i, v921748 φ b (F i)) :
    v921748 φ (s.card * b) fun v => ∏ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ _ => by simp
  | insert a s ha ih =>
    exact (((h a).mul ih).mono (by rw [Finset.card_insert_of_notMem ha]; nlinarith)).congr fun _ _ => Finset.prod_insert ha
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : w541248 g → Matrix n n ℂ} (h : ∀ i j, v921748 φ b fun v => A v i j) :
    v921748 φ (Fintype.card n * b) fun v => (A v).det :=
  (v078602 Finset.univ fun σ : Equiv.Perm n => (v227210 Finset.univ fun i => h (σ i) i).w040872 ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr
    fun _ _ => Matrix.det_apply' _
theorem rename {ν' : Type} {φ' : ν' → w541248 g → ℂ} (e : ν → ν') (he : ∀ a, φ' (e a) = φ a) (h : v921748 φ b f) : v921748 φ' b f :=
  let ⟨P, h1, h2⟩ := h
  ⟨MvPolynomial.rename e P, (MvPolynomial.totalDegree_rename_le _ _).trans h1, fun v w573381 => by
    rw [h2 v w573381, MvPolynomial.eval_rename]; congr 2; funext a; simp [he]⟩
end v921748

namespace P
def w878625 (w664351 : w878967) (g : ℕ) : Subalgebra ℂ (w217210 g → ℂ) where
  carrier := {F | w043594 F}
  mul_mem' a b := ((w664351 g).2.2.1 _ _ a b).2
  add_mem' a b := ((w664351 g).2.2.1 _ _ a b).1
  algebraMap_mem' z := (w664351 g).1 z
section
variable (w664351 : w878967)
include w664351
theorem w777558 (z : ℂ) : w043594 fun _ : w217210 g => z := (w664351 g).1 z
theorem w660314 : w043594 (1 : w217210 g → ℂ) := (w664351 g).1 1
theorem w195034 (w : w217210 g) : w043594 fun u => u ⬝ᵥ w := ((w664351 g).2.1 w).1
theorem w587922 (w : w217210 g) : w043594 (w337609 w) := ((w664351 g).2.1 w).2
theorem w057905 (i : Fin g) : w043594 fun u : w217210 g => u i := by simpa using w195034 w664351 (Pi.single i 1)
theorem w689460 {F F' : w217210 g → ℂ} (h : w043594 F) (h' : w043594 F') : w043594 fun u => F u * F' u := (w878625 w664351 g).mul_mem h h'
theorem w476676 {F F' : w217210 g → ℂ} (h : w043594 F) (h' : w043594 F') : w043594 fun u => F u + F' u := (w878625 w664351 g).add_mem h h'
theorem w878220 {F F' : w217210 g → ℂ} (h : w043594 F) (h' : w043594 F') : w043594 fun u => F u - F' u := (w878625 w664351 g).sub_mem h h'
theorem w047932 {F : w217210 g → ℂ} (h : w043594 F) (k : ℕ) : w043594 fun u => F u ^ k := (w878625 w664351 g).pow_mem h k
theorem w695498 {ι : Type} (s : Finset ι) {F : ι → w217210 g → ℂ} (h : ∀ i, w043594 (F i)) : w043594 fun u => ∑ i ∈ s, F i u := by
  have : w043594 (∑ i ∈ s, F i) := (w878625 w664351 g).sum_mem fun i _ => h i
  convert this using 2; simp
theorem w067082 (M : ℕ) (v : w541248 g) (i : Fin g) : w043594 (w951289 M v i) := w195034 w664351 fun j => (w469781 M v)⁻¹ j i
theorem w555021 {v : w541248 g} (h : v ∈ w583508 g) : v ∈ w624951 g := (w664351 g).2.2.2.1 h
theorem w289422 (M : ℕ) (c : w529675 g M) : w075604 (w268332 M c) := ((w664351 g).2.2.2.2.2.2.2 M c 0).1
theorem w560035 {M : ℕ} (hM : w435135 g M) (k : Fin g → ℤ) (c : w613553 g → ℕ) : w075604 (w385834 M k c) :=
  (w664351 g).2.2.2.2.2.2.1 _ _ _ (by
    have : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) hM.1
    have := Nat.le_of_dvd this hM.2
    omega)
variable {μ : (w217210 g → ℂ) → w541248 g → ℂ} (hμ : w075604 μ) {v : w541248 g} (w573381 : v ∈ w624951 g)
include hμ
omit w664351 in
theorem w075604.w040872 (z : ℂ) (F : w217210 g → ℂ) : μ (fun u => z * F u) v = z * μ F v := hμ.smul z F v
include w573381
omit w664351 in
theorem w075604.add' {F F' : w217210 g → ℂ} (h : w043594 F) (h' : w043594 F') : μ (fun u => F u + F' u) v = μ F v + μ F' v :=
  hμ.add F F' h h' v w573381
theorem w075604.sub' {F F' : w217210 g → ℂ} (h : w043594 F) (h' : w043594 F') : μ (fun u => F u - F' u) v = μ F v - μ F' v := by
  have := hμ.add' w573381 (w878220 w664351 h h') h'
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm
theorem w075604.v078602 {ι : Type} (s : Finset ι) (z : ι → ℂ) {F : ι → w217210 g → ℂ} (h : ∀ i, w043594 (F i)) :
    μ (fun u => ∑ i ∈ s, z i * F i u) v = ∑ i ∈ s, z i * μ (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.w040872 (v := v) 0 fun _ => 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hμ.add' w573381 (w689460 w664351 (w777558 w664351 _) (h a)) (w695498 w664351 s fun i => w689460 w664351 (w777558 w664351 _) (h i)), ih, hμ.w040872]
end

theorem w702381 (M : ℕ) (v : w541248 g) (i j : Fin g) : v674267 M v j i = v674267 M v i j := by
  have h : (v817012 M v)ᵀ = v817012 M v := by ext i j; simp [v817012, mul_comm]
  have : (v674267 M v)ᵀ = v674267 M v := by simp [v674267, transpose_mul, h, Matrix.mul_assoc]
  exact congrFun (congrFun this i) j

def w151962 (F : ℕ → ℂ → ℂ) (n : ℕ) : Prop := ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x

theorem v387606 {G G' : ℕ → ℂ → ℂ} (h : w151962 G 3) (h' : w151962 G' 3) (i j : ℕ) (s ε t : ℂ) (hi : i < 3 := by norm_num)
    (hj : j < 3 := by norm_num) : HasDerivAt (fun t => G i ((s + t) / 2) * G' j ((s + ε * t) / 2))
      ((G (i + 1) ((s + t) / 2) * G' j ((s + ε * t) / 2) + ε * (G i ((s + t) / 2) * G' (j + 1) ((s + ε * t) / 2))) / 2) t := by
  have a := (h i hi ((s + t) / 2)).comp t (((hasDerivAt_id t).const_add s).div_const 2)
  have b := (h' j hj ((s + ε * t) / 2)).comp t ((((hasDerivAt_id t).const_mul ε).const_add s).div_const 2)
  refine HasDerivAt.congr_deriv (a.mul b) ?_
  simp only [Function.comp, id]; ring

theorem w264436 {D : Type} [Fintype D] {z : D → ℂ} {F F' : ℂ → ℂ} {P P' : D → ℂ → ℂ} (e : ∀ x, F x = ∑ d, z d * P d x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hP : ∀ d x, HasDerivAt (P d) (P' d x) x) (x : ℂ) : F' x = ∑ d, z d * P' d x :=
  (hF x).unique (by rw [funext e]; exact HasDerivAt.fun_sum fun d _ => (hP d x).const_mul (z d))

theorem v233583 {D : Type} [Fintype D] (z : D → ℂ) {a b : ℕ → ℂ → ℂ} {G G' : D → ℕ → ℂ → ℂ} (K : ℂ) (ha : w151962 a 4)
    (hb : w151962 b 4) (hG : ∀ d, w151962 (G d) 3) (hG' : ∀ d, w151962 (G' d) 3) (w277002 : b 0 0 = 1) (w583709 : b 2 0 = 0)
    (e : ∀ s t, a 0 s * b 0 t * K = ∑ d, z d * (G d 0 ((s + t) / 2) * G' d 0 ((s + -1 * t) / 2))) :
    a 2 0 * K = ∑ d, z d * (G d 1 0 * G' d 1 0) ∧ a 3 0 * K = ∑ d, z d * ((G d 2 0 * G' d 1 0 + G d 1 0 * G' d 2 0) / 2) ∧
      a 4 0 * K = ∑ d, z d * ((G d 3 0 * G' d 1 0 + 2 * (G d 2 0 * G' d 2 0) + G d 1 0 * G' d 3 0) / 4) := by
  have w932084 := fun s => w264436 (w264436 (e s) (fun t => ((hb 0 (by norm_num) t).const_mul _).mul_const K)
    fun d t => v387606 (hG d) (hG' d) 0 0 s (-1) t) (fun t => ((hb 1 (by norm_num) t).const_mul _).mul_const K)
    (fun d t => ((v387606 (hG d) (hG' d) 1 0 s (-1) t).fun_add ((v387606 (hG d) (hG' d) 0 1 s (-1) t).const_mul _)).div_const 2) 0
  have w847787 : ∀ s, a 0 s * K = ∑ d, z d * (G d 0 ((0 + s) / 2) * G' d 0 ((0 + 1 * s) / 2)) := fun s => by
    simpa [w277002] using e s 0
  have A := fun k hk s => (ha k hk s).mul_const K
  have w153466 := w264436 (w264436 w847787 (A 0 (by norm_num)) fun d t => v387606 (hG d) (hG' d) 0 0 0 1 t) (A 1 (by norm_num))
    fun d t => ((v387606 (hG d) (hG' d) 1 0 0 1 t).fun_add ((v387606 (hG d) (hG' d) 0 1 0 1 t).const_mul _)).div_const 2
  have O : ∀ s, a 2 s * K = ∑ d, z d * (G d 1 ((0 + s) / 2) * G' d 1 ((0 + 1 * s) / 2)) := fun s => by
    have h1 := w932084 s
    have h2 := w153466 s
    simp only [zero_add, one_add_one_eq_two, w583709, mul_zero, zero_mul, add_zero, one_mul] at h1 h2 ⊢
    rw [h2, ← sub_zero (∑ d, _), h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have w254642 := w264436 O (A 2 (by norm_num)) fun d t => v387606 (hG d) (hG' d) 1 1 0 1 t
  have w130405 := w264436 w254642 (A 3 (by norm_num))
    (fun d t => ((v387606 (hG d) (hG' d) 2 1 0 1 t).fun_add ((v387606 (hG d) (hG' d) 1 2 0 1 t).const_mul _)).div_const 2) 0
  refine ⟨by simpa using O 0, by simpa using w254642 0, w130405.trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  simp only [zero_add, mul_zero, zero_div, one_mul]; ring

def v780494 (a b : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => a 0 x * b 0 x
  | 1, x => a 1 x * b 0 x + a 0 x * b 1 x
  | 2, x => a 2 x * b 0 x + 2 * (a 1 x * b 1 x) + a 0 x * b 2 x
  | _ + 3, x => a 3 x * b 0 x + 3 * (a 2 x * b 1 x) + 3 * (a 1 x * b 2 x) + a 0 x * b 3 x
theorem w151962.v780494 {a b : ℕ → ℂ → ℂ} (ha : w151962 a 4) (hb : w151962 b 4) : w151962 (v780494 a b) 3 := by
  intro k hk x
  have m := fun i j (hi : i < 4) (hj : j < 4) => (ha i hi x).fun_mul (hb j hj x)
  interval_cases k
  · exact m 0 0 (by norm_num) (by norm_num)
  · refine HasDerivAt.congr_deriv ((m 1 0 (by norm_num) (by norm_num)).fun_add (m 0 1 (by norm_num) (by norm_num))) ?_
    simp only [P.v780494]; ring
  · refine HasDerivAt.congr_deriv (((m 2 0 (by norm_num) (by norm_num)).fun_add ((m 1 1 (by norm_num) (by norm_num)).const_mul 2)).fun_add
      (m 0 2 (by norm_num) (by norm_num))) ?_
    simp only [P.v780494]; ring

def v413562 (h T : ℂ) (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => exp (-h * x ^ 2 / 2) * f 0 x / T
  | 1, x => exp (-h * x ^ 2 / 2) * (f 1 x - h * x * f 0 x) / T
  | 2, x => exp (-h * x ^ 2 / 2) * (f 2 x - 2 * h * x * f 1 x + (h ^ 2 * x ^ 2 - h) * f 0 x) / T
  | 3, x => exp (-h * x ^ 2 / 2) * (f 3 x - 3 * h * x * f 2 x + 3 * (h ^ 2 * x ^ 2 - h) * f 1 x +
      (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 0 x) / T
  | _ + 4, x => exp (-h * x ^ 2 / 2) * (f 4 x - 4 * h * x * f 3 x + 6 * (h ^ 2 * x ^ 2 - h) * f 2 x +
      4 * (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 1 x + (h ^ 4 * x ^ 4 - 6 * h ^ 3 * x ^ 2 + 3 * h ^ 2) * f 0 x) / T
theorem w151962.v413562 (h T : ℂ) {f : ℕ → ℂ → ℂ} (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) : w151962 (v413562 h T f) 4 := by
  intro k hk x
  have e := (((hasDerivAt_pow 2 x).const_mul (-h)).div_const 2).cexp
  have x1 := fun c : ℂ => (hasDerivAt_id' x).const_mul c
  have w838305 := ((hasDerivAt_pow 2 x).const_mul (h ^ 2)).sub_const h
  have w862646 := (x1 (3 * h ^ 2)).fun_sub ((hasDerivAt_pow 3 x).const_mul (h ^ 3))
  interval_cases k
  · refine HasDerivAt.congr_deriv ((e.fun_mul (hf 0 x)).div_const T) ?_
    simp only [P.v413562]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((hf 1 x).fun_sub ((x1 h).fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.v413562]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul (((hf 2 x).fun_sub ((x1 (2 * h)).fun_mul (hf 1 x))).fun_add (w838305.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.v413562]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((((hf 3 x).fun_sub ((x1 (3 * h)).fun_mul (hf 2 x))).fun_add
      ((w838305.const_mul 3).fun_mul (hf 1 x))).fun_add (w862646.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.v413562]; push_cast; ring

end P
end w299695
