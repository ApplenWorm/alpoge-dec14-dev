import Mathlib
import P.M05918

set_option autoImplicit false

namespace w581521.w926680
open Matrix

section w365732
variable {m : ℕ}

def w095548 (q : ℕ) (a : ℚ) : Prop := ∃ z : ℤ, (q : ℚ) * a = z

theorem w224665 {q : ℕ} {a : ℚ} (h : a.den ∣ q) : w095548 q a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ) * a.num, ?_⟩
  have h1 : a * (a.den : ℚ) = a.num := Rat.mul_den_eq_num a
  rw [hk]; push_cast
  calc ((a.den : ℚ) * k) * a = k * (a * a.den) := by ring
    _ = k * a.num := by rw [h1]

theorem w320853 {q : ℕ} {a : ℚ} (hq : 0 < q) (h : w095548 q a) : a.den ∣ q := by
  obtain ⟨z, hz⟩ := h
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have ha : a = (z : ℚ) / (q : ℚ) := by
    rw [eq_div_iff hq', mul_comm]; exact hz
  have h2 := Rat.den_dvd z (q : ℤ)
  rw [Rat.divInt_eq_div] at h2
  push_cast at h2
  rw [← ha] at h2
  exact_mod_cast h2

theorem w673832 {q : ℕ} {a b : ℚ} (ha : w095548 q a) (hb : w095548 q b) : w095548 q (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by push_cast; rw [mul_add, hx, hy]⟩

theorem w975832 {q : ℕ} {a b : ℚ} (ha : w095548 q a) (hb : w095548 q b) : w095548 q (a - b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by push_cast; rw [mul_sub, hx, hy]⟩

theorem w572052 {q : ℕ} {a : ℚ} (ha : w095548 q a) : w095548 q (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by push_cast; rw [mul_neg, hx]⟩

theorem w214212 {p r : ℕ} {a b : ℚ} (ha : w095548 p a) (hb : w095548 r b) : w095548 (p * r) (a * b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by push_cast; rw [← hx, ← hy]; ring⟩

theorem w378196 {p r : ℕ} {a : ℚ} (h : p ∣ r) (ha : w095548 p a) : w095548 r a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨x, hx⟩ := ha
  exact ⟨(k : ℤ) * x, by push_cast; rw [← hx]; ring⟩

theorem w912539 {q : ℕ} (f : Fin m → ℚ) (h : ∀ i, w095548 q (f i)) : w095548 q (∑ i, f i) :=
  Finset.sum_induction f (w095548 q) (fun _ _ => w673832) ⟨0, by simp⟩ (fun i _ => h i)

theorem w696527 {p r : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ)
    (hA : ∀ i j, w095548 p (A i j)) (w573381 : ∀ i, w095548 r (v i)) (i : Fin m) : w095548 (p * r) ((A *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact w912539 _ fun j => w214212 (hA i j) (w573381 j)

theorem w807607 {p r : ℕ} (v : Fin m → ℚ) (A : Matrix (Fin m) (Fin m) ℚ)
    (w573381 : ∀ i, w095548 r (v i)) (hA : ∀ i j, w095548 p (A i j)) (j : Fin m) : w095548 (r * p) ((v ᵥ* A) j) := by
  simp only [Matrix.vecMul, dotProduct]
  exact w912539 _ fun i => w214212 (w573381 i) (hA i j)

def w807577 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ℚ := u ⬝ᵥ (ψ *ᵥ v)

theorem w770178 {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u v : Fin m → ℚ) :
    w807577 ψ u v = - w807577 ψ v u := by
  unfold w807577
  rw [dotProduct_mulVec u, dotProduct_comm, ← mulVec_transpose, hψ, neg_mulVec, dotProduct_neg]

theorem w319460 {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u : Fin m → ℚ) : w807577 ψ u u = 0 := by
  have := w770178 hψ u u; linarith

theorem w583850 {ψ e : Matrix (Fin m) (Fin m) ℚ} (h : eᵀ * ψ = ψ * e) (u v : Fin m → ℚ) :
    w807577 ψ (e *ᵥ u) v = w807577 ψ u (e *ᵥ v) := by
  unfold w807577
  have h1 : (e *ᵥ u) ⬝ᵥ (ψ *ᵥ v) = u ⬝ᵥ (eᵀ *ᵥ (ψ *ᵥ v)) := by rw [dotProduct_mulVec u, vecMul_transpose]
  rw [h1, mulVec_mulVec, h, ← mulVec_mulVec]

theorem w961429 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v w : Fin m → ℚ) (a b : ℚ) :
    w807577 ψ u (a • v - b • w) = a * w807577 ψ u v - b * w807577 ψ u w := by
  simp [w807577, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem w820060 (ψ : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) : w807577 ψ 0 v = 0 := by
  simp [w807577]

theorem w882867 (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ∑ i, (u ᵥ* ψ) i * v i = w807577 ψ u v := by
  unfold w807577; rw [dotProduct_mulVec]; rfl

def w092989 (ψ : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  vecMulVec y (x ᵥ* ψ) - vecMulVec x (y ᵥ* ψ)

theorem w023236 (u w v : Fin m → ℚ) : vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem w601820 (w u t : Fin m → ℚ) : w ᵥ* vecMulVec u t = (w ⬝ᵥ u) • t := by
  funext j
  simp only [Matrix.vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w370671 (ψ : Matrix (Fin m) (Fin m) ℚ) (x y v : Fin m → ℚ) :
    w092989 ψ x y *ᵥ v = w807577 ψ x v • y - w807577 ψ y v • x := by
  unfold w092989 w807577
  rw [sub_mulVec, w023236, w023236, ← dotProduct_mulVec, ← dotProduct_mulVec]

theorem w357846 {A B : Matrix (Fin m) (Fin m) ℚ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem w267917 (A B : Matrix (Fin m) (Fin m) ℚ) (hBA : ∀ v, ∃ w, B *ᵥ v = A *ᵥ w) (x : Fin m → ℚ)
    (hx : ∃ w, x = A *ᵥ w) (hxB : ∀ w, x ≠ B *ᵥ w) : B.rank < A.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, x, ?_, ?_⟩
  · intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    obtain ⟨w, hw⟩ := hBA v
    exact LinearMap.mem_range.2 ⟨w, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hw]⟩
  · obtain ⟨w, rfl⟩ := hx
    exact LinearMap.mem_range.2 ⟨w, Matrix.mulVecLin_apply _ _⟩
  · intro hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hz
    exact hxB w (by rw [← hw, Matrix.mulVecLin_apply])

theorem w678279 (v : Fin m → ℤ) (i0 : Fin m) (h0 : v i0 ≠ 0) :
    ∃ d : ℤ, ∃ a : Fin m → ℤ, d ≠ 0 ∧ (∀ i, d ∣ v i) ∧ ∑ i, a i * v i = d := by
  haveI := IsPrincipalIdealRing.principal (Ideal.span (Set.range v))
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range v))
  have hmem : d ∈ Ideal.span (Set.range v) := by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  have w672845 : ∀ i, d ∣ v i := fun i => by
    have h3 : v i ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at h3
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  refine ⟨d, c, fun h => h0 ?_, w672845, by simpa [smul_eq_mul] using hc⟩
  have h4 := w672845 i0
  rw [h] at h4
  exact zero_dvd_iff.1 h4

theorem w350658 (ψ : Matrix (Fin m) (Fin m) ℚ) (w087246 w105579 : ℕ) (hψ : ψᵀ = -ψ) (hd : ψ.det ≠ 0)
    (h1 : ∀ i j, w095548 w087246 (ψ i j)) (h2 : ∀ i j, w095548 w105579 (ψ⁻¹ i j))
    (e : Matrix (Fin m) (Fin m) ℚ) (w745872 : ℕ) (w221290 : 0 < w745872) (w441559 : e * e = e) (heψ : eᵀ * ψ = ψ * e)
    (he : ∀ i j, w095548 w745872 (e i j)) (he0 : e ≠ 0) :
    ∃ x y : Fin m → ℚ, (∀ i, w095548 1 (x i)) ∧ (∀ i, w095548 (w745872 * w105579) (y i)) ∧ w807577 ψ x y = 1 ∧
      e *ᵥ x = x ∧ e *ᵥ y = y ∧
      (e - w092989 ψ x y) * (e - w092989 ψ x y) = e - w092989 ψ x y ∧
      (e - w092989 ψ x y)ᵀ * ψ = ψ * (e - w092989 ψ x y) ∧
      (∀ i j, w095548 (w745872 * w087246 * w105579) ((e - w092989 ψ x y) i j)) ∧
      (e - w092989 ψ x y).rank < e.rank ∧ (e - w092989 ψ x y) *ᵥ x = 0 ∧ (e - w092989 ψ x y) *ᵥ y = 0 ∧
      e * (e - w092989 ψ x y) = e - w092989 ψ x y := by
  classical
  obtain ⟨i0, w271445, hij⟩ : ∃ i j, e i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact he0 (Matrix.ext fun i j => by simpa using hc i j)
  choose nn hnn using fun i => he i w271445
  have hq : (w745872 : ℚ) ≠ 0 := by positivity
  have w143865 : nn i0 ≠ 0 := by
    intro h
    have h5 := hnn i0
    rw [h] at h5
    push_cast at h5
    exact hij ((mul_eq_zero.1 h5).resolve_left hq)
  obtain ⟨d, a, w579870, w672845, hsum⟩ := w678279 nn i0 w143865
  have w877104 : (d : ℚ) ≠ 0 := by exact_mod_cast w579870
  obtain ⟨x, hxd⟩ : ∃ x : Fin m → ℚ, ∀ i, x i = ((nn i / d : ℤ) : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin m → ℚ, ∀ i, a' i = (a i : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨y, w590547⟩ : ∃ y : Fin m → ℚ, y = e *ᵥ (ψ⁻¹ *ᵥ a') := ⟨_, rfl⟩
  have hxc : ∀ i, x i = (w745872 : ℚ) / d * e i w271445 := by
    intro i; rw [hxd, Int.cast_div (w672845 i) w877104, ← hnn]; ring
  have hcol : ∀ i, ∑ k, e i k * e k w271445 = e i w271445 := fun i => by
    have w911673 := congrFun (congrFun w441559 i) w271445
    rwa [Matrix.mul_apply] at w911673
  have hex : e *ᵥ x = x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hxc]
    rw [← hcol i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have w512847 : (∑ i, nn i / d * a i) = 1 := by
    have h3 : (∑ i, nn i / d * a i) * d = ∑ i, a i * nn i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (a i), mul_right_comm, Int.ediv_mul_cancel (w672845 i)]
    exact mul_right_cancel₀ w579870 (by rw [h3, hsum, one_mul])
  have hxa : x ⬝ᵥ a' = 1 := by
    have e1 : ((∑ i, nn i / d * a i : ℤ) : ℚ) = 1 := by rw [w512847]; simp
    rw [← e1]; push_cast
    simp only [dotProduct, hxd, ha']
  have w314189 : ∀ i, w095548 1 (x i) := fun i => ⟨nn i / d, by rw [hxd]; simp⟩
  have w952765 : ∀ i, w095548 1 (a' i) := fun i => ⟨a i, by rw [ha']; simp⟩
  have w110784 : ∀ i, w095548 (w745872 * w105579) (y i) := fun i => by
    have h7 := w696527 e _ he (w696527 ψ⁻¹ a' h2 w952765) i
    rw [mul_one] at h7
    rw [w590547]; exact h7
  have w421116 : IsUnit ψ.det := isUnit_iff_ne_zero.2 hd
  have w435588 : ψ * ψ⁻¹ = 1 := Matrix.mul_nonsing_inv ψ w421116
  have w497061 : ∀ v, e *ᵥ (e *ᵥ v) = e *ᵥ v := fun v => by rw [mulVec_mulVec, w441559]
  have w681325 : e *ᵥ y = y := by rw [w590547, w497061]
  have hxy : w807577 ψ x y = 1 := by
    rw [w590547, ← w583850 heψ, hex]
    unfold w807577
    rw [mulVec_mulVec, w435588, one_mulVec, hxa]
  have hyx : w807577 ψ y x = -1 := by rw [w770178 hψ, hxy]
  have hxx : w807577 ψ x x = 0 := w319460 hψ x
  have w315725 : w807577 ψ y y = 0 := w319460 hψ y
  obtain ⟨P, hP⟩ : ∃ P, P = w092989 ψ x y := ⟨_, rfl⟩
  have w403388 : ∀ v, P *ᵥ v = w807577 ψ x v • y - w807577 ψ y v • x := fun v => by rw [hP, w370671]
  have hPx : P *ᵥ x = x := by rw [w403388, hxx, hyx]; simp
  have w595624 : P *ᵥ y = y := by rw [w403388, hxy, w315725]; simp
  have w254393 : ∀ v, e *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [w403388, mulVec_sub, mulVec_smul, mulVec_smul, hex, w681325]
  have w834150 : ∀ v, P *ᵥ (e *ᵥ v) = P *ᵥ v := fun v => by
    rw [w403388, w403388, ← w583850 heψ x v, ← w583850 heψ y v, hex, w681325]
  have w967724 : ∀ v, P *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [w403388 v, w403388, w961429, w961429, hxy, hxx, w315725, hyx]
    simp
  have w420572 : (e - P) * (e - P) = e - P := w357846 fun v => by
    rw [← mulVec_mulVec]
    simp only [sub_mulVec, mulVec_sub, w497061, w254393, w834150, w967724]
    abel
  have w571236 : ∀ u : Fin m → ℚ, u ᵥ* ψ = -(ψ *ᵥ u) := fun u => by
    rw [← mulVec_transpose, hψ, neg_mulVec]
  have w462405 : Pᵀ * ψ = ψ * P := w357846 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, w403388 v, hP]
    unfold w092989
    rw [vecMul_sub, w601820, w601820, w571236, w571236, mulVec_sub, mulVec_smul, mulVec_smul]
    unfold w807577
    rw [dotProduct_comm (ψ *ᵥ v) y, dotProduct_comm (ψ *ᵥ v) x]
    simp only [smul_neg, sub_neg_eq_add]
    abel
  have w775362 : (e - P)ᵀ * ψ = ψ * (e - P) := by
    rw [transpose_sub, sub_mul, mul_sub, heψ, w462405]
  have w728678 : ∀ i j, w095548 (w745872 * w087246 * w105579) ((e - P) i j) := fun i j => by
    rw [Matrix.sub_apply, hP]
    unfold w092989
    rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]
    refine w975832 (w378196 ⟨w087246 * w105579, by ring⟩ (he i j)) (w975832 ?_ ?_)
    · exact w378196 ⟨1, by ring⟩ (w214212 (w110784 i) (w807607 x ψ w314189 h1 j))
    · exact w378196 ⟨1, by ring⟩ (w214212 (w314189 i) (w807607 y ψ w110784 h1 j))
  have w002192 : (e - P) *ᵥ x = 0 := by rw [sub_mulVec, hex, hPx, sub_self]
  have w984085 : (e - P) *ᵥ y = 0 := by rw [sub_mulVec, w681325, w595624, sub_self]
  have w803153 : ∀ v, e *ᵥ ((e - P) *ᵥ v) = (e - P) *ᵥ v := fun v => by
    rw [sub_mulVec, mulVec_sub, w497061, w254393]
  have hee' : e * (e - P) = e - P := w357846 fun v => by rw [← mulVec_mulVec, w803153]
  have hlt : (e - P).rank < e.rank := by
    refine w267917 e (e - P) (fun v => ⟨(e - P) *ᵥ v, (w803153 v).symm⟩) x ⟨x, hex.symm⟩ ?_
    intro w hw
    have w376869 : (e - P) *ᵥ x = x := by rw [hw, mulVec_mulVec, w420572]
    rw [w002192] at w376869
    rw [← w376869] at hxa
    simp at hxa
  subst hP
  exact ⟨x, y, w314189, w110784, hxy, hex, w681325, w420572, w775362, w728678, hlt, w002192, w984085, hee'⟩


theorem w455943 (ψ : Matrix (Fin m) (Fin m) ℚ) (w087246 w105579 : ℕ) (w094685 : 0 < w087246) (w423175 : 0 < w105579) (hψ : ψᵀ = -ψ)
    (hd : ψ.det ≠ 0) (h1 : ∀ i j, w095548 w087246 (ψ i j)) (h2 : ∀ i j, w095548 w105579 (ψ⁻¹ i j)) :
    ∀ n (e : Matrix (Fin m) (Fin m) ℚ) (w745872 : ℕ), 0 < w745872 → e.rank ≤ n → e * e = e → eᵀ * ψ = ψ * e →
      (∀ i j, w095548 w745872 (e i j)) →
      ∃ k, ∃ x y : Fin k → Fin m → ℚ, (∀ l i, w095548 1 (x l i)) ∧
        (∀ l i, w095548 (w745872 * (w087246 * w105579) ^ n * w105579) (y l i)) ∧
        (∀ l l', w807577 ψ (x l) (x l') = 0) ∧ (∀ l l', w807577 ψ (y l) (y l') = 0) ∧
        (∀ l l', w807577 ψ (x l) (y l') = if l = l' then 1 else 0) ∧
        (∀ l, e *ᵥ x l = x l) ∧ (∀ l, e *ᵥ y l = y l) ∧ e = ∑ l, w092989 ψ (x l) (y l) := by
  intro n
  induction n with
  | zero =>
    intro e w745872 w221290 hr w441559 heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    · obtain ⟨x, y, -, -, -, -, -, -, -, -, hlt, -⟩ := w350658 ψ w087246 w105579 hψ hd h1 h2 e w745872 w221290 w441559 heψ he he0
      omega
  | succ n ih =>
    intro e w745872 w221290 hr w441559 heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    obtain ⟨x, y, w314189, w110784, hxy, hex, w681325, w420572, w775362, w728678, hlt, w002192, w984085, hee'⟩ :=
      w350658 ψ w087246 w105579 hψ hd h1 h2 e w745872 w221290 w441559 heψ he he0
    obtain ⟨k, X, Y, w598021, w413901, w477127, w294601, hXY, heX, w925119, hsum⟩ :=
      ih (e - w092989 ψ x y) (w745872 * w087246 * w105579) (by positivity) (by omega) w420572 w775362 w728678
    have w573418 : ∀ u v, (e - w092989 ψ x y) *ᵥ u = 0 → (e - w092989 ψ x y) *ᵥ v = v → w807577 ψ u v = 0 :=
      fun u v hu w573381 => by rw [← w573381, ← w583850 w775362, hu, w820060]
    have w055481 : ∀ u v, (e - w092989 ψ x y) *ᵥ u = 0 → (e - w092989 ψ x y) *ᵥ v = v → w807577 ψ v u = 0 :=
      fun u v hu w573381 => by rw [w770178 hψ, w573418 u v hu w573381, neg_zero]
    refine ⟨k + 1, Fin.cons x X, Fin.cons y Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using w314189
      · simpa using w598021 l
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · intro i
        simpa using w378196 ⟨(w087246 * w105579) ^ (n + 1), by ring⟩ (w110784 i)
      · intro i
        simpa using w378196 ⟨1, by ring⟩ (w413901 l i)
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using w319460 hψ x
      · simpa using w573418 x (X l') w002192 (heX l')
      · simpa using w055481 x (X l) w002192 (heX l)
      · simpa using w477127 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using w319460 hψ y
      · simpa using w573418 y (Y l') w984085 (w925119 l')
      · simpa using w055481 y (Y l) w984085 (w925119 l)
      · simpa using w294601 l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using hxy
      · rw [if_neg (Fin.succ_ne_zero l').symm]
        simpa using w573418 x (Y l') w002192 (w925119 l')
      · rw [if_neg (Fin.succ_ne_zero l)]
        simpa using w055481 y (X l) w984085 (heX l)
      · simpa [Fin.succ_inj] using hXY l l'
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hex
      · simp only [Fin.cons_succ]
        rw [← heX l, mulVec_mulVec, hee']
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using w681325
      · simp only [Fin.cons_succ]
        rw [← w925119 l, mulVec_mulVec, hee']
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]
      abel

theorem w730064 {κ : Type} [Fintype κ] (ψ : Matrix (Fin m) (Fin m) ℚ) (M : Matrix (Fin m) κ ℚ) (a b : κ) :
    (Mᵀ * ψ * M) a b = w807577 ψ (fun i => M i a) (fun i => M i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, w807577, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end w365732

theorem w987730 : w190434 := by
  intro m
  refine ⟨2 * m + 3, ?_⟩
  intro ψ e g B hψ hd w240374 w460208 heB w441559 heψ hr
  obtain ⟨w087246, w094685, w367437, w610954⟩ := w240374
  obtain ⟨w105579, w423175, w968002, w977204⟩ := w460208
  obtain ⟨w745872, w221290, w934394, w523411⟩ := heB
  have h1 : ∀ i j, w095548 w087246 (ψ i j) := fun i j => w224665 (w610954 i j)
  have h2 : ∀ i j, w095548 w105579 (ψ⁻¹ i j) := fun i j => w224665 (w977204 i j)
  have he : ∀ i j, w095548 w745872 (e i j) := fun i j => w224665 (w523411 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, w315725, hxy, hex, w681325, hsum⟩ :=
    w455943 ψ w087246 w105579 w094685 w423175 hψ hd h1 h2 m e w745872 w221290 hrm w441559 heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have w206190 : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, w882867, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [w315725]
    · rw [w770178 hψ, neg_neg, hxy]; simp [eq_comm]
  have w209487 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, w092989, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have w572075 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have w513829 : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [w513829]
    ext a b
    rw [w730064]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using w315725 l l'
    · rw [w770178 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [w206190, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [w206190, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← w209487]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have w080042 : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [w209487]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have w480655 : 0 < w745872 * (w087246 * w105579) ^ m * w105579 * w087246 := by positivity
  have w713750 : w745872 * (w087246 * w105579) ^ m * w105579 * w087246 ≤ (B + 2) ^ (2 * m + 3) := by
    calc w745872 * (w087246 * w105579) ^ m * w105579 * w087246 ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', w206190, w209487, w572075, ⟨_, w480655, w713750, fun a j => ?_⟩, ⟨_, w480655, w713750, fun i a => ?_⟩⟩
  · apply w320853 w480655
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact w378196 ⟨w745872 * (w087246 * w105579) ^ m * w105579, by ring⟩ (w807607 (x l) ψ (hxi l) h1 j)
    · exact w572052 (w807607 (y l) ψ (hyi l) h1 j)
  · apply w320853 w480655
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact w378196 ⟨w087246, rfl⟩ (hyi l i)
    · exact w378196 (one_dvd _) (hxi l i)

end w581521.w926680
