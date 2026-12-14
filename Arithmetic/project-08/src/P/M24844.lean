module
public import P.M44973
public import P.M99787

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

section w822858
variable {F : Type} [Field F] [NumberField F]

private theorem w925663 : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem w566873 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [w080101 (f a) (∑ i ∈ s, f i)]

private theorem w422196 (n : ℕ) : ht (n : F) ≤ n := by
  have h := w602686 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private def w841495 (H : ℝ) (p : F[X]) (s : ℕ) : Prop :=
  p.natDegree ≤ s ∧ ∀ j, ht (p.coeff j) ≤ s * (1 + H)

private theorem w841495.mono {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s s' : ℕ} (h : w841495 H p s)
    (hs : s ≤ s') : w841495 H p s' :=
  ⟨h.1.trans hs, fun j => (h.2 j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by linarith))⟩

private theorem w841495.C {H : ℝ} {x : F} {s : ℕ} (hx : ht x ≤ s * (1 + H)) :
    w841495 H (Polynomial.C x) s := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hx
  · rw [w158926]; exact (w552000 x).trans hx

private theorem w841495.v480196 {H : ℝ} {p : F[X]} {s : ℕ} (h : w841495 H p s) : w841495 H (-p) s :=
  ⟨by rw [natDegree_neg]; exact h.1, fun j => by rw [coeff_neg, w120988]; exact h.2 j⟩

private theorem w841495.add {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : w841495 H p a)
    (hq : w841495 H q b) : w841495 H (p + q) (a + b + 1) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)),
    fun j => ?_⟩
  rw [coeff_add]
  have h1 := w080101 (p.coeff j) (q.coeff j)
  have h2 := w925663
  have h3 := hp.2 j
  have h4 := hq.2 j
  push_cast
  nlinarith

private theorem w841495.v121055 {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : w841495 H p a)
    (hq : w841495 H q b) : w841495 H (p - q) (a + b + 1) := by
  rw [sub_eq_add_neg]
  exact hp.add hH hq.v480196

private theorem w841495.mul {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : w841495 H p a)
    (hq : w841495 H q b) : w841495 H (p * q) ((a + b + 1) ^ 2) := by
  have hpd := hp.1
  have w146431 := hq.1
  refine ⟨?_, fun j => ?_⟩
  · calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
      _ ≤ a + b := by omega
      _ ≤ (a + b + 1) ^ 2 := by nlinarith
  · rcases le_or_gt j (a + b) with hj | hj
    · rw [coeff_mul]
      refine (w566873 _ _).trans ?_
      have hcard : ((Finset.HasAntidiagonal.antidiagonal j).card : ℝ) ≤ a + b + 1 := by
        rw [Finset.Nat.card_antidiagonal]
        exact_mod_cast (by omega : j + 1 ≤ a + b + 1)
      have w220495 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j,
          ht (p.coeff x.1 * q.coeff x.2) + Real.log 2 ≤ (a + b + 1 : ℝ) * (1 + H) := by
        intro x _
        have h1 := w748277 (p.coeff x.1) (q.coeff x.2)
        have h2 := hp.2 x.1
        have h3 := hq.2 x.2
        have h4 := w925663
        nlinarith
      have hpos : (0 : ℝ) ≤ (a + b + 1 : ℝ) * (1 + H) := by positivity
      calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, ((a + b + 1 : ℝ) * (1 + H)) :=
            Finset.sum_le_sum w220495
        _ = (Finset.HasAntidiagonal.antidiagonal j).card * ((a + b + 1 : ℝ) * (1 + H)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a + b + 1 : ℝ) * ((a + b + 1 : ℝ) * (1 + H)) :=
          mul_le_mul_of_nonneg_right hcard hpos
        _ = (((a + b + 1) ^ 2 : ℕ) : ℝ) * (1 + H) := by push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by
        calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
          _ < j := by omega), w158926]
      positivity

private theorem w841495.v367928 {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {a : ℕ} (hp : w841495 H p a) :
    w841495 H (Polynomial.derivative p) (2 * a) := by
  have hpd := hp.1
  refine ⟨(natDegree_derivative_le p).trans (by omega), fun j => ?_⟩
  rw [coeff_derivative]
  rcases le_or_gt (j + 1) a with hj | hj
  · have h1 := w748277 (p.coeff (j + 1)) ((j : F) + 1)
    have h2 : ht ((j : F) + 1) ≤ a := by
      have := w422196 (F := F) (j + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hj)
    have h3 := hp.2 (j + 1)
    have h4 : (a : ℝ) ≤ a * (1 + H) := by nlinarith
    push_cast
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, w158926]
    positivity

private theorem w841495.v078602 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, w841495 H (f i) a) : w841495 H (∑ i ∈ s, f i) (s.card * (a + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j => by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add hH h2).mono hH (by nlinarith)

private theorem w841495.v227210 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, w841495 H (f i) a) : w841495 H (∏ i ∈ s, f i) ((a + 4) ^ (3 ^ s.card)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, pow_one]
    rw [← Polynomial.C_1]
    exact w841495.C (by rw [w658758]; positivity)
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (h1.mul hH h2).mono hH ?_
    set X := (a + 4) ^ (3 ^ s.card) with w836095
    have hX : a + 4 ≤ X := Nat.le_self_pow (by positivity) _
    have w555566 : (a + 4) ^ (3 ^ (s.card + 1)) = X ^ 3 := by
      rw [w836095, ← pow_mul, pow_succ]
    rw [w555566]
    have h5 : a + X + 1 ≤ 2 * X := by omega
    calc (a + X + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 4 * X ^ 2 := by ring
      _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 3 := by ring

private theorem w841495.det {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X]) {a : ℕ}
    (hM : ∀ i j, w841495 H (M i j) a) :
    w841495 H M.det (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  rw [Matrix.det_apply]
  have h := w841495.v078602 hH Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ i, M (σ i) i) (a := (a + 4) ^ (3 ^ n))
    (fun σ _ => by
      have hp := w841495.v227210 hH Finset.univ (fun i => M (σ i) i) (fun i _ => hM _ _)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]; exact hp
      · rw [h, Units.neg_smul, one_smul]; exact hp.v480196)
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

private theorem w841495.v142131 {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    {a : ℕ} (hM : ∀ i j, w841495 H (M i j) a) (i j : Fin n) :
    w841495 H (M.adjugate i j) (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  classical
  rw [Matrix.adjugate_apply]
  refine w841495.det hH _ (fun i' j' => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [← Polynomial.C_1]; exact w841495.C (by rw [w658758]; positivity)
    · rw [← Polynomial.C_0]; exact w841495.C (by rw [w158926]; positivity)
  · exact hM i' j'

private theorem w841495.w759591 {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s : ℕ} (hp : w841495 H p s) {c : F}
    (hc : ht c ≤ H) : ht (p.eval c) ≤ (((s + 1) * (2 * s + 1) : ℕ) : ℝ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by have := hp.1; omega)]
  refine (w566873 _ _).trans ?_
  have w220495 : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ (2 * s + 1 : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := w748277 (p.coeff i) (c ^ i)
    rw [w773028] at h1
    have h2 := hp.2 i
    have h0 := w552000 c
    have h3 : (i : ℝ) * ht c ≤ s * (1 + H) := by nlinarith
    have := w925663
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), ((2 * s + 1 : ℝ) * (1 + H)) := Finset.sum_le_sum w220495
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end w822858

section w861794
variable {F : Type} [Field F] [NumberField F]

private def w826187 (A n s₀ : ℕ) : ℕ → ℕ
  | 0 => s₀
  | k + 1 => ((2 * w826187 A n s₀ k + A + 1) ^ 2 +
      ((k + 1 + w826187 A n s₀ k + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
      n * ((w826187 A n s₀ k + A + 1) ^ 2 + 1) + 1

private theorem w409037 {H : ℝ} (hH : 0 ≤ H) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (A s₀ : ℕ) (l : Fin (m + 1))
    (hΔ : w841495 H (w887323 m T) A) (hQ : ∀ b a, w841495 H (w175068 m T b a) A)
    (h0 : ∀ a, w841495 H (w208036 m T l a) s₀) (k : ℕ) :
    ∀ a, w841495 H (w758558 m T l k a) (w826187 A (m + 1) s₀ k) := by
  induction k with
  | zero => intro a; simpa [w758558, w826187] using h0 a
  | succ k ih =>
    intro a
    simp only [w758558, w826187]
    have hcast : ((k + 1 : ℕ) : F[X]) = Polynomial.C ((k + 1 : ℕ) : F) :=
      (map_natCast Polynomial.C (k + 1)).symm
    have hk : w841495 H (((k + 1 : ℕ) : F[X])) (k + 1) := by
      rw [hcast]
      refine w841495.C ((w422196 _).trans ?_)
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have t1 := ((ih a).v367928 hH).mul hH hΔ
    have t2 := (hk.mul hH (ih a)).mul hH (hΔ.v367928 hH)
    have w823203 := w841495.v078602 hH Finset.univ
      (fun b => w758558 m T l k b * w175068 m T b a)
      (fun b _ => (ih b).mul hH (hQ b a))
    rw [Finset.card_univ, Fintype.card_fin] at w823203
    exact (t1.v121055 hH t2).add hH w823203

private theorem w545485 (A n s₀ K W : ℕ) (hn : n ≤ A) (hA : A + K + 2 ≤ W) (hs : s₀ ≤ W)
    (hW : 32768 ≤ W) : ∀ k ≤ K, w826187 A n s₀ k ≤ W ^ (6 ^ k) := by
  intro k
  induction k with
  | zero => intro _; simpa [w826187] using hs
  | succ k ih =>
    intro hk
    have hs' := ih (by omega)
    have hX : W ≤ W ^ (6 ^ k) := Nat.le_self_pow (by positivity) _
    have w713293 : W ^ (6 ^ (k + 1)) = (W ^ (6 ^ k)) ^ 6 := by rw [← pow_mul, pow_succ]
    rw [w826187, w713293]
    generalize W ^ (6 ^ k) = X at hs' hX
    generalize w826187 A n s₀ k = s at hs'
    have e1 : 2 * s + A + 1 ≤ 8 * X := by omega
    have e2 : k + 1 + s + 1 ≤ 8 * X := by omega
    have w694113 : 2 * A ≤ 8 * X := by omega
    have w033666 : n ≤ 8 * X := by omega
    have w574061 : s + A + 1 ≤ 8 * X := by omega
    have w727708 : 1 ≤ 8 * X := by omega
    have hU : 32768 ≤ 8 * X := by omega
    generalize w563258 : 8 * X = U at e1 e2 w694113 w033666 w574061 w727708 hU
    have step : ((2 * s + A + 1) ^ 2 + ((k + 1 + s + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
        n * ((s + A + 1) ^ 2 + 1) + 1 ≤
          (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 := by
      gcongr
    have a1 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
    have a2 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a3 : U ^ 3 ≤ U ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have w560602 : 32 * U ^ 4 ≤ U ^ 5 := by
      calc 32 * U ^ 4 ≤ U * U ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = U ^ 5 := by ring
    have p1 : (U ^ 2 + U + U) ^ 2 ≤ 4 * U ^ 4 := by
      have h : U ^ 2 + U + U ≤ 2 * U ^ 2 := by
        have : 2 * U ≤ U ^ 2 := by
          calc 2 * U ≤ U * U := Nat.mul_le_mul_right _ (by omega)
            _ = U ^ 2 := by ring
        omega
      calc (U ^ 2 + U + U) ^ 2 ≤ (2 * U ^ 2) ^ 2 := Nat.pow_le_pow_left h 2
        _ = 4 * U ^ 4 := by ring
    have p2 : U * (U ^ 2 + 1) = U ^ 3 + U := by ring
    have w724196 : (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 ≤ U ^ 5 := by
      rw [p2]
      have : 1 ≤ U ^ 4 := le_trans (by omega) (a1.trans (a2.trans a3))
      linarith
    have hfin : U ^ 5 ≤ X ^ 6 := by
      rw [← w563258]
      have : 8 ^ 5 * X ^ 5 ≤ X * X ^ 5 := Nat.mul_le_mul_right _ (by norm_num; omega)
      calc (8 * X) ^ 5 = 8 ^ 5 * X ^ 5 := by ring
        _ ≤ X * X ^ 5 := this
        _ = X ^ 6 := by ring
    exact le_trans step (le_trans w724196 hfin)

private theorem w714727 {G : ℕ → ℕ} (hG : w767388 G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w245978 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (w714727 hG j b)
    · rw [le_antisymm h h']

private theorem w968255 {G : ℕ → ℕ} (hG : w767388 G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (w245978 hG h b)

private theorem w601569 {G : ℕ → ℕ} (hG : w767388 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := w968255 hG hx (le_max_left i j)
  have hy' := w968255 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w714432 {G : ℕ → ℕ} (hG : w767388 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := w968255 hG hx (le_max_left i j)
  have hy' := w968255 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w101193 {G : ℕ → ℕ} (hG : w767388 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := w968255 hG hx (le_max_left i j)
  have hy' := w968255 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w980010 {G : ℕ → ℕ} (hG : w767388 G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end w861794

section w991617
variable {F : Type} [Field F] [NumberField F]

theorem w592108 {G : ℕ → ℕ} (hG : w767388 G) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (g : ℕ) (H : ℝ) (c : F)
    (w : Fin (m + 1) → F) (hm : m + 1 ≤ g) (hd : ∀ l l' a, (T l l' a).natDegree ≤ 2 * g)
    (hT : ∀ l l' a j, ht ((T l l' a).coeff j) ≤ H) (hc : ht c ≤ H) (hw : ∀ a, ht (w a) ≤ H)
    (l : Fin (m + 1)) (k : ℕ) :
    ht ((∑ a, (w758558 m T l k a).eval c * w a) / (w887323 m T).eval c ^ (k + 1) /
      k.factorial) ≤ (G^[99] (g + k) : ℝ) * (1 + H) := by
  classical
  have hH : 0 ≤ H := (w552000 c).trans hc
  have hg1 : 1 ≤ g := by omega
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hTs : ∀ l l' a, w841495 H (T l l' a) (2 * g) := fun l l' a =>
    ⟨(hd l l' a), fun j => (hT l l' a j).trans (by push_cast; nlinarith)⟩
  have w171548 : ∀ i j, w841495 H (w824580 m T i j) (2 * g) := fun i j => hTs i j 0
  have hΔ : w841495 H (w887323 m T) ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) :=
    w841495.det hH _ w171548
  have hadj : ∀ i j, w841495 H ((w824580 m T).adjugate i j)
      ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) := w841495.v142131 hH _ w171548
  generalize w378312 : (m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1) = w063846 at hΔ hadj
  have hc0 : w841495 H (Polynomial.C ((m + 1 : F)⁻¹)) g := w841495.C (by
    rw [w212495]
    have h1 := w422196 (F := F) (m + 1)
    push_cast at h1
    have h2 : ((m : ℝ) + 1) ≤ g := by exact_mod_cast hm
    nlinarith)
  have w637352 : ∀ a, w841495 H (w208036 m T l a) ((g + w063846 + 1) ^ 2) := fun a => by
    simp only [w208036, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact hc0.mul hH (hadj a l)
  have hN : ∀ l j, w841495 H (∑ a, ∑ b, Polynomial.derivative (T l a b) * T j b a)
      ((m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1)) := fun l j => by
    have h := w841495.v078602 hH Finset.univ (fun a => ∑ b, Polynomial.derivative (T l a b) * T j b a)
      (a := (m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1)) (fun a _ => by
        have h' := w841495.v078602 hH Finset.univ (fun b => Polynomial.derivative (T l a b) * T j b a)
          (fun b _ => ((hTs l a b).v367928 hH).mul hH (hTs j b a))
        rwa [Finset.card_univ, Fintype.card_fin] at h')
    rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize hSn : (m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1) = w116281 at hN
  have hQ : ∀ b a, w841495 H (w175068 m T b a)
      ((g + (m + 1) * ((w116281 + w063846 + 1) ^ 2 + 1) + 1) ^ 2) :=
    fun b a => by
      simp only [w175068, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      refine hc0.mul hH ?_
      have h := w841495.v078602 hH Finset.univ (fun j => (∑ a', ∑ b',
        Polynomial.derivative (T b a' b') * T j b' a') * (w824580 m T).adjugate j a)
        (fun j _ => (hN b j).mul hH (hadj j a))
      rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize w641307 : (g + (m + 1) * ((w116281 + w063846 + 1) ^ 2 + 1) + 1) ^ 2 = w599178 at hQ
  have w453135 := w409037 hH m T (w063846 + w599178 + (m + 1) + 16) ((g + w063846 + 1) ^ 2) l
    (hΔ.mono hH (by omega)) (fun b a => (hQ b a).mono hH (by omega)) w637352 k
  have w217322 := w545485 (w063846 + w599178 + (m + 1) + 16) (m + 1) ((g + w063846 + 1) ^ 2) k
    ((w063846 + w599178 + (m + 1) + 16) + (g + w063846 + 1) ^ 2 + k + 32768) (by omega) (by omega) (by omega)
    (by omega) k le_rfl
  generalize w826187 (w063846 + w599178 + (m + 1) + 16) (m + 1) ((g + w063846 + 1) ^ 2) k = s at w453135 w217322
  have hnum : ht (∑ a, (w758558 m T l k a).eval c * w a) ≤
      (((m + 1) * ((s + 1) * (2 * s + 1) + 2) : ℕ) : ℝ) * (1 + H) := by
    refine (w566873 _ _).trans ?_
    calc _ ≤ ∑ _a : Fin (m + 1), ((((s + 1) * (2 * s + 1) + 2 : ℕ) : ℝ) * (1 + H)) :=
          Finset.sum_le_sum fun a _ => by
            have h1 := w748277 ((w758558 m T l k a).eval c) (w a)
            have h2 := (w453135 a).w759591 hH hc
            have h3 := hw a
            have h4 := w925663
            push_cast at h2 ⊢
            nlinarith
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  have hden : ht ((w887323 m T).eval c ^ (k + 1)) ≤
      (((k + 1) * ((w063846 + 1) * (2 * w063846 + 1)) : ℕ) : ℝ) * (1 + H) := by
    rw [w773028]
    have h1 := hΔ.w759591 hH hc
    have h2 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    calc _ ≤ _ := h3
      _ = _ := by push_cast; ring
  have hfac : ht ((k.factorial : ℕ) : F) ≤ ((k.factorial : ℕ) : ℝ) * (1 + H) :=
    (w422196 _).trans (by
      have : (0 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := by positivity
      nlinarith)
  have hsum : ht ((∑ a, (w758558 m T l k a).eval c * w a) /
      (w887323 m T).eval c ^ (k + 1) /
      k.factorial) ≤ (((m + 1) * ((s + 1) * (2 * s + 1) + 2) + (k + 1) * ((w063846 + 1) * (2 * w063846 + 1)) +
        k.factorial : ℕ) : ℝ) * (1 + H) := by
    have h1 := w879351 ((∑ a, (w758558 m T l k a).eval c * w a) /
      (w887323 m T).eval c ^ (k + 1)) (k.factorial : F)
    have h2 := w879351 (∑ a, (w758558 m T l k a).eval c * w a)
      ((w887323 m T).eval c ^ (k + 1))
    push_cast at hnum hden hfac ⊢
    nlinarith
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hb : ∀ x, x ≤ g + k → x ≤ G^[0] (g + k) := fun x hx => by
    rw [Function.iterate_zero_apply]; exact hx
  have w143865 := hb (m + 1) (by omega)
  have hg0 := hb g (by omega)
  have w532320 := hb k (by omega)
  have c1 := w980010 hG (c := 1) (by norm_num) (g + k)
  have c2 := w980010 hG (c := 2) (by norm_num) (g + k)
  have w915672 := w980010 hG (c := 3) (by norm_num) (g + k)
  have w905775 := w980010 hG (c := 4) (by norm_num) (g + k)
  have w550517 := w980010 hG (c := 6) (by norm_num) (g + k)
  have w349820 := w980010 hG (c := 16) (by norm_num) (g + k)
  have w519137 := w980010 hG (c := 32768) (by norm_num) (g + k)
  have w618006 := (Nat.factorial_le_pow (m + 1)).trans (w601569 hG w143865 w143865)
  have w862516 : w063846 ≤ _ := w378312 ▸ w714432 hG w618006
    (w101193 hG (w601569 hG (w101193 hG (w714432 hG c2 hg0) w905775) (w601569 hG w915672 w143865)) c1)
  have w372569 : w116281 ≤ _ := hSn ▸ w714432 hG w143865 (w101193 hG (w714432 hG w143865 (w101193 hG
    (w601569 hG (w101193 hG (w101193 hG (w714432 hG c2 (w714432 hG c2 hg0)) (w714432 hG c2 hg0)) c1)
      c2) c1)) c1)
  have w016790 : w599178 ≤ _ := w641307 ▸ w601569 hG (w101193 hG (w101193 hG hg0 (w714432 hG w143865 (w101193 hG
    (w601569 hG (w101193 hG (w101193 hG w372569 w862516) c1) c2) c1))) c1) c2
  have w138681 := w101193 hG (w101193 hG (w101193 hG w862516 w016790) w143865) w349820
  have w488780 := w601569 hG (w101193 hG (w101193 hG hg0 w862516) c1) c2
  have hWl := w101193 hG (w101193 hG (w101193 hG w138681 w488780) w532320) w519137
  have w721173 := w217322.trans (w601569 hG hWl (w601569 hG w550517 w532320))
  have w076789 := w101193 hG (w101193 hG (w714432 hG w143865 (w101193 hG (w714432 hG (w101193 hG w721173 c1)
    (w101193 hG (w714432 hG c2 w721173) c1)) c2)) (w714432 hG (w101193 hG w532320 c1)
      (w714432 hG (w101193 hG w862516 c1) (w101193 hG (w714432 hG c2 w862516) c1))))
    ((Nat.factorial_le_pow k).trans (w601569 hG w532320 w532320))
  exact_mod_cast w968255 hG w076789 (by norm_num)

end w991617

end w387988.w897473
