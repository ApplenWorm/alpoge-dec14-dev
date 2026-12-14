module
public import P.M51897
public import P.M86677
public import P.M13905

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w054518
open w357961 w357961.w904492 w920300.w209100

variable {K : Type} [Field K]

def w311579 (D : ℕ) (a b : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i)
  map_add' p q := by simp only [coeff_add, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [smul_eq_C_mul, coeff_C_mul, C_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem w028344 (D : ℕ) (a b p : K[X]) :
    w311579 D a b p = ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i) := rfl

theorem w150382 {p : K[X]} {N : ℕ} (h : p.natDegree < N) :
    p = ∑ i ∈ Finset.range N, p.coeff i • (X : K[X]) ^ i := by
  conv_lhs => rw [p.as_sum_range' N h]
  simp only [← smul_X_eq_monomial]

theorem w333419 {D k : ℕ} (a b : K[X]) (hk : k ≤ D) :
    w311579 D a b (X ^ k) = a ^ k * b ^ (D - k) := by
  rw [w028344, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [coeff_X_pow, hi]
  · intro hk'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk'

theorem w279765 {D D' : ℕ} (a b : K[X]) {p q : K[X]} (hp : p.natDegree ≤ D)
    (hq : q.natDegree ≤ D') : w311579 (D + D') a b (p * q) = w311579 D a b p * w311579 D' a b q := by
  have hL : ∀ i ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D' + 1),
      w311579 (D + D') a b ((p.coeff i • X ^ i) * (q.coeff j • X ^ j)) =
        w311579 D a b (p.coeff i • X ^ i) * w311579 D' a b (q.coeff j • X ^ j) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul, w333419 _ _ (by omega),
      w333419 _ _ (by omega), w333419 _ _ (by omega), smul_mul_smul_comm]
    congr 1
    rw [show D + D' - (i + j) = (D - i) + (D' - j) by omega, pow_add, pow_add]
    ring
  rw [w150382 (N := D + 1) (p := p) (by omega), w150382 (N := D' + 1) (p := q) (by omega),
    Finset.sum_mul_sum]
  simp only [map_sum]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hL i hi j hj

theorem w751764 {D k : ℕ} {a b : K[X]} (ha : a.natDegree ≤ k) (hb : b.natDegree ≤ k)
    (p : K[X]) : (w311579 D a b p).natDegree ≤ k * D := by
  rw [w028344]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  calc (C (p.coeff i) * a ^ i * b ^ (D - i)).natDegree
      ≤ (C (p.coeff i) * a ^ i).natDegree + (b ^ (D - i)).natDegree := natDegree_mul_le
    _ ≤ (a ^ i).natDegree + (b ^ (D - i)).natDegree := by
        gcongr
        exact natDegree_C_mul_le _ _
    _ ≤ i * a.natDegree + (D - i) * b.natDegree := by
        gcongr <;> exact natDegree_pow_le
    _ ≤ i * k + (D - i) * k := by gcongr
    _ = k * D := by rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem w928255 {k : ℕ} (a b : K[X]) {P : K[X]} (hP : P.natDegree ≤ k) (i : ℕ) :
    w311579 (k * i) a b (P ^ i) = w311579 k a b P ^ i := by
  induction i with
  | zero => simp [w028344]
  | succ i ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ, w279765 a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)) hP, ih]

theorem w457215 {D k : ℕ} (a b : K[X]) {P Q p : K[X]} (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k) :
    w311579 (k * D) a b (w311579 D P Q p) = w311579 D (w311579 k a b P) (w311579 k a b Q) p := by
  rw [w028344 D P Q, w028344 D (w311579 k a b P), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_assoc, C_mul', map_smul, show k * D = k * i + k * (D - i) by rw [← mul_add]; congr 1; omega,
    w279765 a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr))
      (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)), w928255 a b hP, w928255 a b hQ, mul_assoc, C_mul']


theorem w911648 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (w881701 g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem w087167 (a b : K[X]) (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    w311579 1 a b (w881701 g i) = C (g i 0) * a + C (g i 1) * b := by
  simp [w028344, Finset.sum_range_succ, w881701]
  ring

theorem w261051 (g' g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    w881701 (g' * g) i = C (g' i 0) * w881701 g 0 + C (g' i 1) * w881701 g 1 := by
  simp only [w881701, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul]
  ring

theorem w776102 {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) : w311579 D X 1 u = u := by
  rw [w028344]
  conv_rhs => rw [u.as_sum_range' (D + 1) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, C_mul_X_pow_eq_monomial]

theorem w732267 (g : GL (Fin 2) K) {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) :
    w311579 D (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1)
      (w311579 D (w881701 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (w881701 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u) = u := by
  have h := w457215 (k := 1) (D := D) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0)
    (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1) (p := u)
    (w911648 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
    (w911648 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1)
  rw [one_mul] at h
  rw [h, w087167, w087167, ← w261051, ← w261051, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h0 : w881701 (1 : Matrix (Fin 2) (Fin 2) K) 0 = X := by simp [w881701]
  have h1 : w881701 (1 : Matrix (Fin 2) (Fin 2) K) 1 = 1 := by simp [w881701]
  rw [h0, h1, w776102 hu]

theorem w536208 (g : GL (Fin 2) K) {q : K[X]} {m : ℕ} (h : w151658.w250793 q m) :
    w151658.w250793
      (w311579 m (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1) q) m := by
  induction h with
  | one =>
    have : w311579 0 (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1) 1 = 1 := by
      simp [w028344]
    rw [this]
    exact w151658.w250793.one
  | @cons α β hαβ q m hq ih =>
    have e1 : w311579 (m + 1) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1)
        ((C α * X + C β) * q) =
        w311579 1 (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) *
          w311579 m (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1) q := by
      rw [show m + 1 = 1 + m by omega]
      exact w279765 _ _ natDegree_linear_le hq.v951357
    have e2 : w311579 1 (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) =
        C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) := by
      simp [w028344, Finset.sum_range_succ, w881701]
      ring
    rw [e1, e2]
    refine w151658.w250793.cons ?_ ih
    intro h0
    apply hαβ
    have h3 : w311579 1 (w881701 (g : Matrix (Fin 2) (Fin 2) K) 0) (w881701 (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) = 0 := by
      rw [e2]
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2]
      simp
    have h4 := w732267 g⁻¹ (D := 1) (u := C α * X + C β) natDegree_linear_le
    rw [inv_inv, h3, map_zero] at h4
    have ha := congrArg (fun p => Polynomial.coeff p 1) h4
    have hb := congrArg (fun p => Polynomial.coeff p 0) h4
    simp at ha hb
    simp [ha.symm, hb.symm]

def w749609 {ι : Type} (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem w328618 {n n' : ℕ} {ι : Type} (f : Fin n → K[X]) (T : K[X] →ₗ[K] K[X])
    (hf : ∀ k : Fin n, f k = T (X ^ (k : ℕ))) (h : ι → K[X]) (hh : ∀ j, (h j).natDegree < n) :
    w749609 f n' * w749609 h n = w749609 (fun j => T (h j)) n' := by
  ext r j
  simp only [w749609, Matrix.mul_apply]
  conv_rhs => rw [w150382 (hh j), map_sum, finsetSum_coeff]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (T ((h j).coeff k • X ^ k)).coeff r) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, hf, mul_comm]

theorem w016841 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    w741098 g e = w749609 (fun j : Fin e => w311579 (e - 1) (w881701 g 0) (w881701 g 1) (X ^ (j : ℕ))) e := by
  ext i j
  simp only [w741098, w749609]
  rw [w333419 _ _ (by have := j.isLt; omega)]

theorem w906926 (q : K[X]) (e e' : ℕ) :
    w165934 q e e' = w749609 (fun j : Fin e => LinearMap.mulLeft K q (X ^ (j : ℕ))) e' := rfl

theorem w431788 (F G : K[X]) (δ n : ℕ) :
    w244730 F G δ n = w749609 (fun i : Fin n => w311579 (n - 1) G F (X ^ (i : ℕ))) (δ * (n - 1) + 1) := by
  ext k i
  simp only [w244730, w749609]
  rw [w333419 _ _ (by have := i.isLt; omega)]

theorem w161769 (g : Matrix (Fin 2) (Fin 2) K) {u : K[X]} {m e : ℕ}
    (hu : u.natDegree + m ≤ e) :
    w741098 g e * w165934 u m e = w165934 (w311579 (e - m) (w881701 g 0) (w881701 g 1) u) m e * w741098 g m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext _ j
    exact j.elim0
  rw [w016841, w016841, w906926, w906926,
    w328618 _ (w311579 (e - 1) (w881701 g 0) (w881701 g 1)) (fun _ => rfl),
    w328618 _ (LinearMap.mulLeft K _) (fun _ => rfl)]
  · congr 1
    funext j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, show e - 1 = (e - m) + (m - 1) by omega,
      w279765 _ _ (by omega) (by rw [natDegree_X_pow]; omega)]
  · intro j
    have hj := j.isLt
    have := w751764 (D := m - 1) (w911648 g 0) (w911648 g 1) (X ^ (j : ℕ))
    omega
  · intro j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply]
    have := natDegree_mul_le (p := u) (q := (X : K[X]) ^ (j : ℕ))
    rw [natDegree_X_pow] at this
    omega

theorem w011260 (g : Matrix (Fin 2) (Fin 2) K) {F G : K[X]} {δ : ℕ}
    (hF : F.natDegree ≤ δ) (hG : G.natDegree ≤ δ) (n : ℕ) :
    w741098 g (δ * (n - 1) + 1) * w244730 F G δ n =
      w244730 (w311579 δ (w881701 g 0) (w881701 g 1) F) (w311579 δ (w881701 g 0) (w881701 g 1) G) δ n := by
  rw [w016841, w431788, w431788, w328618 _ _ (fun _ => rfl)]
  · congr 1
    funext i
    rw [Nat.add_sub_cancel, w457215 _ _ hG hF]
  · intro i
    have := w751764 (D := n - 1) hG hF (X ^ (i : ℕ))
    omega

theorem w495729 (γ : Matrix (Fin 2) (Fin 2) K) (F G : K[X]) (δ n : ℕ) :
    w244730 F G δ n * w741098 γ n =
      w244730 (C (γ 1 0) * G + C (γ 1 1) * F) (C (γ 0 0) * G + C (γ 0 1) * F) δ n := by
  rw [w431788, w431788, w016841, w328618 _ _ (fun _ => rfl)]
  · congr 1
    funext j
    have h := w457215 (k := 1) (D := n - 1) G F (p := X ^ (j : ℕ)) (w911648 γ 0)
      (w911648 γ 1)
    rw [one_mul] at h
    rw [h, w087167, w087167]
  · intro j
    have hj := j.isLt
    have := w751764 (D := n - 1) (w911648 γ 0) (w911648 γ 1) (X ^ (j : ℕ))
    omega

theorem w217198 (α β : GL (Fin 2) K) {F G : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ) {n e : ℕ} {u : K[X]} (hu : u.natDegree + (δ * (n - 1) + 1) ≤ e) :
    w741098 (β : Matrix (Fin 2) (Fin 2) K) e * (w165934 u (δ * (n - 1) + 1) e * w244730 F G δ n) =
      w165934 (w311579 (e - (δ * (n - 1) + 1)) (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
          (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) u) (δ * (n - 1) + 1) e *
        (w244730
            (C ((α⁻¹ : GL (Fin 2) K) 1 0) * w311579 δ (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 1 1) * w311579 δ (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) F)
            (C ((α⁻¹ : GL (Fin 2) K) 0 0) * w311579 δ (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 0 1) * w311579 δ (w881701 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (w881701 (β : Matrix (Fin 2) (Fin 2) K) 1) F) δ n *
          w741098 (α : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [← Matrix.mul_assoc, w161769 _ hu, Matrix.mul_assoc, w011260 _ hF hG,
    ← w495729, Matrix.mul_assoc, ← w582074, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    w593872, Matrix.mul_one]

end w920300.w054518
