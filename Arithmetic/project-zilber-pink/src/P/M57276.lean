import Mathlib
import P.M25747
import P.M88245
set_option autoImplicit false
noncomputable section
namespace w581521.w260135
open Matrix

section
variable {n : ℕ} (L : w148367 n) {R : Type} [Field R] [CharZero R]

theorem w379179 (x : w295602 n R) : ad L R (-x) = -ad L R x := by
  simp only [ad, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem w724535 (y a b : w295602 n R) : ad L R y *ᵥ (ad L R a *ᵥ b) =
    ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b := by
  rw [w446974, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

theorem w923099 (y : w295602 n R) (p q : w295602 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R y *ᵥ (ad L R y *ᵥ (ad L R p *ᵥ q)) =
      (-2 : R) • (ad L R p *ᵥ q) + (2 : R) • (ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q)) := by
  have d : ∀ a b, ad L R y *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b :=
    fun a b => w724535 L y a b
  rw [d p q, Matrix.mulVec_add, d p (ad L R y *ᵥ q), d (ad L R y *ᵥ p) q, hp, hq, w379179, Matrix.neg_mulVec,
    Matrix.mulVec_neg]
  module

theorem w753672 (y : w295602 n R) (h3 : ad L R y ^ 3 = -ad L R y) (p q : w295602 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q) = ad L R p *ᵥ q := by
  set A := ad L R y with hA
  set w := ad L R p *ᵥ q with hw
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => w724535 L y a b
  have h1 : A *ᵥ w = ad L R p *ᵥ (A *ᵥ q) + ad L R (A *ᵥ p) *ᵥ q := d p q
  have h2 : A *ᵥ (A *ᵥ w) = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by
    rw [h1, Matrix.mulVec_add, d p (A *ᵥ q), d (A *ᵥ p) q, hp, hq, w379179, Matrix.neg_mulVec, Matrix.mulVec_neg]
    module
  have w977972 : A *ᵥ (A *ᵥ (A *ᵥ w)) = -(A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have h4 : A *ᵥ (A *ᵥ (A *ᵥ w)) = (-4 : R) • (A *ᵥ w) := by
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, d (A *ᵥ p) (A *ᵥ q), hp, hq, w379179,
      Matrix.neg_mulVec, Matrix.mulVec_neg, h1]
    module
  have h5 : A *ᵥ w = 0 := by
    have : (3 : R) • (A *ᵥ w) = 0 := by
      have e := w977972.symm.trans h4
      calc (3 : R) • (A *ᵥ w) = -(A *ᵥ w) - (-4 : R) • (A *ᵥ w) := by module
        _ = 0 := by rw [e, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have w911673 : A *ᵥ (A *ᵥ w) = 0 := by rw [h5, Matrix.mulVec_zero]
  rw [w911673] at h2
  have : (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q) - w) = 0 := by
    rw [smul_sub]
    calc (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) - (2 : R) • w = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by module
      _ = 0 := h2.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))

theorem w681021 (y : w295602 n R) (h3 : ad L R y ^ 3 = -ad L R y) (u v : w295602 n R) :
    (1 + (2 : R) • ad L R y ^ 2) *ᵥ (ad L R u *ᵥ v) =
      ad L R ((1 + (2 : R) • ad L R y ^ 2) *ᵥ u) *ᵥ ((1 + (2 : R) • ad L R y ^ 2) *ᵥ v) := by
  set A := ad L R y with hA
  have w456816 : ∀ x, (1 + (2 : R) • A ^ 2) *ᵥ x = x + (2 : R) • (A *ᵥ (A *ᵥ x)) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
  have a3 : ∀ x, A *ᵥ (A *ᵥ (A *ᵥ x)) = -(A *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => w724535 L y a b
  set u0 := u + A *ᵥ (A *ᵥ u)
  set u1 := -(A *ᵥ (A *ᵥ u))
  set v0 := v + A *ᵥ (A *ᵥ v)
  set v1 := -(A *ᵥ (A *ᵥ v))
  have hu : u = u0 + u1 := by simp [u0, u1]
  have w573381 : v = v0 + v1 := by simp [v0, v1]
  have hu0 : A *ᵥ u0 = 0 := by simp only [u0, Matrix.mulVec_add, a3, add_neg_cancel]
  have w961853 : A *ᵥ v0 = 0 := by simp only [v0, Matrix.mulVec_add, a3, add_neg_cancel]
  have hu1 : A *ᵥ (A *ᵥ u1) = -u1 := by simp only [u1, Matrix.mulVec_neg, a3, neg_neg]
  have hv1 : A *ᵥ (A *ᵥ v1) = -v1 := by simp only [v1, Matrix.mulVec_neg, a3, neg_neg]
  have w753228 : (1 + (2 : R) • A ^ 2) *ᵥ u = u0 - u1 := by rw [w456816]; simp only [u0, u1]; module
  have w514042 : (1 + (2 : R) • A ^ 2) *ᵥ v = v0 - v1 := by rw [w456816]; simp only [v0, v1]; module
  have k := w753672 L y h3 u1 v1 hu1 hv1
  have z0 : ad L R (0 : w295602 n R) = 0 := by simp [ad]
  have w614099 : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v0)) = 0 := by rw [d u0 v0, hu0, w961853, z0, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero]
  have w704676 : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v1)) = -(ad L R u0 *ᵥ v1) := by
    rw [d u0 v1, hu0, z0, Matrix.zero_mulVec, add_zero, d u0 (A *ᵥ v1), hu0, z0, Matrix.zero_mulVec, add_zero, hv1,
      Matrix.mulVec_neg]
  have w931234 : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v0)) = -(ad L R u1 *ᵥ v0) := by
    rw [d u1 v0, w961853, Matrix.mulVec_zero, zero_add, d (A *ᵥ u1) v0, w961853, Matrix.mulVec_zero, zero_add, hu1, w379179,
      Matrix.neg_mulVec]
  have w341140 : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v1)) = 0 := by
    have e := w923099 L y u1 v1 hu1 hv1
    rw [k] at e
    rw [e]
    module
  have w751357 : ∀ a b c e : w295602 n R, ad L R (a + b) *ᵥ (c + e) =
      ad L R a *ᵥ c + ad L R a *ᵥ e + ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [w823351, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  have hbs : ∀ a b c e : w295602 n R, ad L R (a - b) *ᵥ (c - e) =
      ad L R a *ᵥ c - ad L R a *ᵥ e - ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [sub_eq_add_neg, sub_eq_add_neg, w751357, w379179, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_neg]
    abel
  have L1 : ad L R u *ᵥ v = ad L R u0 *ᵥ v0 + ad L R u0 *ᵥ v1 + ad L R u1 *ᵥ v0 + ad L R u1 *ᵥ v1 := by
    rw [← w751357, ← hu, ← w573381]
  rw [w753228, w514042, hbs, w456816, L1]
  simp only [Matrix.mulVec_add]
  rw [w614099, w704676, w931234, w341140]
  module
end

theorem w561298 {n : ℕ} (X U w220291 w032288 : w427199 n ℂ) (w651203 : X * U = U * X) (w477127 : X * w220291 = w220291 * X) (w492985 : U * w032288 = w032288 * U) :
    ((X * w032288 - w032288 * X) * (U * w220291 - w220291 * U)).trace = 0 := by
  have e1 : (X * w032288 * w220291 * U).trace = (X * w032288 * U * w220291).trace := by
    rw [Matrix.trace_mul_comm (X * w032288 * w220291) U]
    rw [show U * (X * w032288 * w220291) = X * w032288 * U * w220291 by
      rw [← mul_assoc, ← mul_assoc, ← w651203, mul_assoc X U w032288, w492985, ← mul_assoc]]
  have e2 : (w032288 * X * w220291 * U).trace = (w032288 * X * U * w220291).trace := by
    rw [Matrix.trace_mul_comm (w032288 * X * w220291) U]
    rw [show U * (w032288 * X * w220291) = w032288 * X * U * w220291 by
      rw [← mul_assoc, ← mul_assoc, w492985, mul_assoc w032288 U X, ← w651203, ← mul_assoc]]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [e1, e2]
  ring

section
variable (D : w063846) (y : w295602 D.n ℝ)

theorem w497790 (x : w295602 D.n ℝ) : ad D.L ℂ (v337716 x) = (ad D.L ℝ x).map Complex.ofRealHom := by
  ext i j
  simp [ad, v337716, Matrix.sum_apply]

theorem w684046 : w825663 D.L ℂ = (w825663 D.L ℝ).map Complex.ofRealHom := by
  ext i j
  simp [w825663]

theorem w081004 (hy : y ∈ D.X) : ad D.L ℂ (v337716 y) ^ 3 = -ad D.L ℂ (v337716 y) := by
  obtain ⟨h3, -⟩ : y ∈ w715738 D.L := connectedComponentIn_subset _ _ hy
  rw [w497790, ← Matrix.map_pow, h3, Matrix.map_neg _ (map_neg Complex.ofRealHom)]

def w323479 : w427199 D.n ℂ := 1 + (2 : ℂ) • ad D.L ℂ (v337716 y) ^ 2

def w282510 (x : w295602 D.n ℂ) : w295602 D.n ℂ := -(w323479 D y *ᵥ star x)

theorem w709131 : w323479 D y = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2).map Complex.ofRealHom := by
  unfold w323479
  rw [w497790]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, pow_two, Matrix.mul_apply]

theorem w282745 (M : w427199 D.n ℝ) (x : w295602 D.n ℂ) :
    star (M.map Complex.ofRealHom *ᵥ x) = M.map Complex.ofRealHom *ᵥ star x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem w050372 (x z : w295602 D.n ℂ) : star (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (star x) *ᵥ star z := by
  ext k
  simp [Matrix.mulVec, dotProduct, w267255, Pi.star_apply, star_sum, star_mul', Complex.star_def]

theorem w394430 (x : w295602 D.n ℂ) :
    w323479 D y *ᵥ x = x + (2 : ℂ) • (ad D.L ℂ (v337716 y) *ᵥ (ad D.L ℂ (v337716 y) *ᵥ x)) := by
  unfold w323479
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]

theorem w969031 (hy : y ∈ D.X) (x : w295602 D.n ℂ) :
    ad D.L ℂ (v337716 y) *ᵥ (ad D.L ℂ (v337716 y) *ᵥ (ad D.L ℂ (v337716 y) *ᵥ x)) = -(ad D.L ℂ (v337716 y) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show ad D.L ℂ (v337716 y) * ad D.L ℂ (v337716 y) * ad D.L ℂ (v337716 y) = ad D.L ℂ (v337716 y) ^ 3 by rw [pow_succ, pow_two],
    w081004 D y hy, Matrix.neg_mulVec]

theorem w424509 (hy : y ∈ D.X) (x : w295602 D.n ℂ) : w323479 D y *ᵥ (w323479 D y *ᵥ x) = x := by
  rw [w394430 D y x, w394430, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    w969031 D y hy (ad D.L ℂ (v337716 y) *ᵥ x)]
  module

theorem w872285 (hy : y ∈ D.X) (x : w295602 D.n ℂ) : w282510 D y (w282510 D y x) = x := by
  unfold w282510
  rw [star_neg, w709131, w282745, star_star, ← w709131, Matrix.mulVec_neg, neg_neg, w424509 D y hy]

theorem w957563 (hy : y ∈ D.X) (x z : w295602 D.n ℂ) :
    w282510 D y (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (w282510 D y z) *ᵥ w282510 D y x := by
  unfold w282510
  rw [w050372]
  unfold w323479
  rw [w681021 D.L (v337716 y) (w081004 D y hy), w379179, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  conv_rhs => rw [w173504]

theorem w370781 (P : w427199 D.n ℝ) (x : w295602 D.n ℂ) : (x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x).re =
    (fun i => (x i).re) ⬝ᵥ P *ᵥ (fun i => (x i).re) + (fun i => (x i).im) ⬝ᵥ P *ᵥ (fun i => (x i).im) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.star_apply, Complex.star_def]
  try ring

theorem w542588 (hy : y ∈ D.X) (x : w295602 D.n ℂ) (hx : x ≠ 0) : x ⬝ᵥ w825663 D.L ℂ *ᵥ w282510 D y x ≠ 0 := by
  obtain ⟨-, hpd⟩ : y ∈ w715738 D.L := connectedComponentIn_subset _ _ hy
  set P := -(w825663 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) with hP
  have e : x ⬝ᵥ w825663 D.L ℂ *ᵥ w282510 D y x = x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x := by
    unfold w282510
    rw [w709131, w684046, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul, hP, Matrix.map_neg _ (map_neg Complex.ofRealHom),
      Matrix.neg_mulVec]
  rw [e]
  intro h0
  have w795422 := congrArg Complex.re h0
  rw [w370781, Complex.zero_re] at w795422
  have q : ∀ v : w295602 D.n ℝ, 0 ≤ v ⬝ᵥ P *ᵥ v := by
    intro v
    by_cases w573381 : v = 0
    · simp [w573381]
    · have := hpd.dotProduct_mulVec_pos w573381
      rw [star_trivial] at this
      exact this.le
  have hab : (fun i => (x i).re) ≠ 0 ∨ (fun i => (x i).im) ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hx
    funext i
    exact Complex.ext (by simpa using congrFun hc.1 i) (by simpa using congrFun hc.2 i)
  rcases hab with ha | hb
  · have := hpd.dotProduct_mulVec_pos ha
    rw [star_trivial] at this
    linarith [q (fun i => (x i).im)]
  · have := hpd.dotProduct_mulVec_pos hb
    rw [star_trivial] at this
    linarith [q (fun i => (x i).re)]

theorem w171867 (x : w295602 D.n ℝ) : ad D.L ℂ (v337716 y) *ᵥ v337716 x = v337716 (ad D.L ℝ y *ᵥ x) := by
  ext k
  simp [v337716, Matrix.mulVec, dotProduct, w267255]

theorem w513943 (V : w508236 D.n) : ∀ x ∈ w398963 V, v337716 x ∈ v015092 V := by
  intro x hx
  unfold w398963 at hx
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨v, w573381, rfl⟩ := hw; exact Submodule.subset_span ⟨v, w573381, rfl⟩
  | zero => rw [show v337716 (0 : w295602 D.n ℝ) = 0 by ext; simp [v337716]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [show v337716 (a + b) = v337716 a + v337716 b by ext; simp [v337716]]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [show v337716 (r • a) = (r : ℂ) • v337716 a by ext; simp [v337716]]; exact Submodule.smul_mem _ _ ha

theorem w449670 (hy : y ∈ D.X) (V : w508236 D.n) (hV : ∀ x ∈ w398963 V, ad D.L ℝ y *ᵥ x ∈ w398963 V) :
    ∀ w ∈ v015092 V, w282510 D y w ∈ v015092 V := by
  have hA : ∀ w ∈ v015092 V, ad D.L ℂ (v337716 y) *ᵥ w ∈ v015092 V := by
    intro w hw
    unfold v015092 at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, w573381, rfl⟩ := hw
      rw [w171867]
      exact w513943 D V _ (hV _ (Submodule.subset_span ⟨v, w573381, rfl⟩))
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha
  have hs : ∀ w ∈ v015092 V, star w ∈ v015092 V := by
    intro w hw
    unfold v015092 at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, w573381, rfl⟩ := hw
      rw [show star (v337716 (w729349 v)) = v337716 (w729349 v) by ext; simp [v337716, w729349, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]]
      exact Submodule.subset_span ⟨v, w573381, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha
  intro w hw
  unfold w282510
  rw [w394430]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (hs w hw) (Submodule.smul_mem _ _ (hA _ (hA _ (hs w hw)))))

theorem w938483 (V : w508236 D.n) (hp : V ≤ D.w107538 V) :
    v015092 V ≤ Submodule.span ℂ {z | ∃ b ∈ v015092 V, ∃ b' ∈ v015092 V, z = ad D.L ℂ b *ᵥ b'} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, w573381, rfl⟩
  have h := hp w573381
  clear w573381
  unfold w063846.w107538 at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, _, Submodule.subset_span ⟨x', hx', rfl⟩,
      (w131112 D.L x x').symm⟩
  | zero =>
    show v337716 (w729349 (0 : w295602 D.n ℚ)) ∈ _
    rw [show v337716 (w729349 (0 : w295602 D.n ℚ)) = 0 by ext; simp [v337716, w729349]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    show v337716 (w729349 (a + b)) ∈ _
    rw [show v337716 (w729349 (a + b)) = v337716 (w729349 a) + v337716 (w729349 b) by ext; simp [v337716, w729349]]; exact Submodule.add_mem _ ha hb
  | smul q a _ ha =>
    show v337716 (w729349 (q • a)) ∈ _
    rw [show v337716 (w729349 (q • a)) = (q : ℂ) • v337716 (w729349 a) by ext; simp [v337716, w729349]]; exact Submodule.smul_mem _ _ ha
end

theorem w450614 : w705533 := by
  intro D y hy V hsub hst w560020 _ I hI w759487 hab
  have z0 : ad D.L ℂ (0 : w295602 D.n ℂ) = 0 := by simp [ad]
  have w376402 := w449670 D y hy V hst
  have w979407 : ∀ c ∈ v015092 V, ∀ b ∈ I, ad D.L ℂ c *ᵥ b ∈ I := fun c hc b hb => w759487 c hc b hb
  have w085426 : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0 := fun a ha b hb => hab a ha b hb
  have pos : ∀ x, x ⬝ᵥ w825663 D.L ℂ *ᵥ w282510 D y x = 0 → x = 0 := fun x h => by
    by_contra hx
    exact w542588 D y hy x hx h
  have comm : ∀ a b : w295602 D.n ℂ, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a := by
    intro a b h
    have := congrArg (ad D.L ℂ) h
    rw [w446974, z0] at this
    exact sub_eq_zero.mp this
  have s1 : ∀ a ∈ I, ad D.L ℂ a *ᵥ w282510 D y a = 0 := by
    intro a ha
    have hz : ad D.L ℂ a *ᵥ w282510 D y a ∈ I := by
      rw [w173504]
      exact I.neg_mem (w979407 _ (w376402 a (hI ha)) a ha)
    have w774830 : w282510 D y (ad D.L ℂ a *ᵥ w282510 D y a) = ad D.L ℂ a *ᵥ w282510 D y a := by
      rw [w957563 D y hy, w872285 D y hy]
    apply pos
    rw [w774830, w038094, w085426 _ hz a ha]
    simp
  have s2 : ∀ a ∈ I, ∀ b ∈ v015092 V, ad D.L ℂ b *ᵥ a = 0 := by
    intro a ha b hb
    have hu : ad D.L ℂ b *ᵥ a ∈ I := w979407 b hb a ha
    generalize hu' : ad D.L ℂ b *ᵥ a = u at hu
    have hW : ad D.L ℂ a *ᵥ w282510 D y u = 0 := by
      apply pos
      rw [w957563 D y hy a (w282510 D y u), w872285 D y hy u, w709094, w446974, w446974]
      exact w561298 _ _ _ _ (comm _ _ (w085426 a ha _ hu)) (comm _ _ (s1 a ha)) (comm _ _ (s1 _ hu))
    apply pos
    rw [← hu', ← w038094, hu', hW]
    simp
  have w624511 : ∀ a ∈ I, a = 0 := by
    intro a ha
    have hc : ∀ b' ∈ v015092 V, ad D.L ℂ b' *ᵥ w282510 D y a = 0 := by
      intro b' hb'
      have h1 : w282510 D y (ad D.L ℂ b' *ᵥ w282510 D y a) = 0 := by
        rw [w957563 D y hy, w872285 D y hy, w173504, s2 a ha _ (w376402 b' hb'), neg_zero]
      have := congrArg (w282510 D y) h1
      rwa [w872285 D y hy, show w282510 D y 0 = 0 by simp [w282510]] at this
    have key : ∀ w ∈ Submodule.span ℂ {z | ∃ b ∈ v015092 V, ∃ b' ∈ v015092 V, z = ad D.L ℂ b *ᵥ b'},
        w ⬝ᵥ w825663 D.L ℂ *ᵥ w282510 D y a = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, b', hb', rfl⟩ := hw
        rw [← w038094, hc b' hb']
        simp
      | zero => simp
      | add u v _ _ hu w573381 => rw [add_dotProduct, hu, w573381, add_zero]
      | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
    exact pos a (key a (w938483 D V w560020 (hI ha)))
  rw [eq_bot_iff]
  intro a ha
  exact (Submodule.mem_bot ℂ).mpr (w624511 a ha)

theorem w281689 (hz : w322175) (he : w526697) : w240711 := w077640 hz he w450614

end w581521.w260135
