import P.M62871
import P.M25421
import Q.M31110

section

noncomputable section

namespace w403962.w494645

open w357961 w357961.w560388.w846893 Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

variable (p K n x) in
theorem w251555 : Monotone (w714333 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => w606670.2 fun d hd => (w606670.1 hQ d hd).trans hab

variable (p n x) in
theorem w386298 (c : K) : algebraMap K S c ∈ w714333 p K n x 0 := by
  classical
  refine ⟨MvPolynomial.C c, w606670.2 fun d hd => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  obtain rfl : 0 = d := by by_contra h; simp [h] at hd
  simp [v957260]

variable (p K n x) in
theorem w732725 : (1 : S) ∈ w714333 p K n x 0 := by
  simpa using w386298 p n x (1 : K)

theorem w346921 {a b : ℝ} {y z : S} (hy : y ∈ w714333 p K n x a)
    (hz : z ∈ w714333 p K n x b) : y * z ∈ w714333 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, w294710 hQ hR, by simp⟩

theorem w115614 {a : ℝ} {y : S} (hy : y ∈ w714333 p K n x a) (e : ℕ) :
    y ^ e ∈ w714333 p K n x (e * a) := by
  induction e with
  | zero => simpa using w732725 p K n x
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact w346921 ih hy

theorem w389672 (m : ℤ) {k : ℝ} {y : S} (hy : y ∈ w714333 p K n x k) :
    (m : S) * y ∈ w714333 p K n x k := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem w421733 {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ w714333 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    MvPolynomial.aeval g P ∈ w714333 p K n x k :=
  w403962.w237025.w899351 _ (w251555 p K n x) (w732725 p K n x)
    (fun _ _ _ _ => w346921) u g hg P k hP

variable (p K) in
theorem w825008 (v : v973332 fun _ : η => n) :
    (MvPolynomial.X v : v129527 K fun _ : η => n) ∈ w271546 p (fun _ : η => n) K 1 (w269440 p v) :=
  w606670.2 fun d hd => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    simp [hd, v957260, Finsupp.weight_single]

variable (K x) in
theorem w890910 (v : v973332 fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ w714333 p K n x (w269440 p v) :=
  ⟨MvPolynomial.X v, w825008 p K v, by simp [ev]⟩

variable (K n x) in
theorem w396502 (l : η) : w685856 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact w890910 K x ⟨(l, j), hj⟩

variable (K n x) in
theorem w756427 (m : ℤ) : w685856 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
    zero_div]
  exact w386298 p n x _

variable (p K n x) in
private def w546801 : w548559.w560912 S where
  F z := (w714333 p K n x (z / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using w732725 p K n x
  mul ha hb := by simpa [add_div] using w346921 ha hb

private theorem w070547 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    w685856 p K n x c a ↔ w548559.w265716 (w546801 p K n x) c (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key (j : ℕ) : (c : ℝ) * p ^ (j + 1) / p ^ n = ((c * p ^ j : ℤ) : ℝ) / p ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    field_simp
    push_cast
    ring
  refine forall_congr' fun j => ?_
  rw [key]
  exact ⟨fun h hj => h (by omega), fun h hj => h (by omega)⟩

omit [Fact p.Prime] in
private theorem w685856.v938818 {c : ℝ} {a : WittVector p S}
    (h : 0 < n → w685856 p K n x c a) : w685856 p K n x c a :=
  fun j hj => h (by omega) j hj

section CharP

variable [CharP K p]

theorem w685856.add {c : ℕ} {a b : WittVector p S} (ha : w685856 p K n x c a)
    (hb : w685856 p K n x c b) : w685856 p K n x c (a + b) :=
  .v938818 fun hn => (w070547 hn).2
    (((w070547 hn).1 ha).add ((w070547 hn).1 hb))

theorem w685856.v480196 {c : ℕ} {a : WittVector p S} (ha : w685856 p K n x c a) :
    w685856 p K n x c (-a) :=
  .v938818 fun hn => (w070547 hn).2 ((w070547 hn).1 ha).v480196

theorem w685856.mul {c c' : ℕ} {a b : WittVector p S} (ha : w685856 p K n x c a)
    (hb : w685856 p K n x c' b) : w685856 p K n x (c + c' : ℕ) (a * b) :=
  .v938818 fun hn => (w070547 hn).2
    ((((w070547 hn).1 ha).mul ((w070547 hn).1 hb)).v712382 (by push_cast; rfl))

theorem w740156 {η' : Type} {y : η' → WittVector p S} {c : ℕ}
    (hy : ∀ l, w685856 p K n x c (y l)) (k : ℝ) :
    w714333 p K n y k ≤ w714333 p K n x (c * k) := by
  rintro _ ⟨Q, hQ, rfl⟩
  refine w421733 (fun v : v973332 fun _ : η' => n => (y v.1.1).coeff v.1.2)
    (fun v => c * w269440 p v) (fun v => ?_) Q fun d hd => ?_
  · simpa [mul_div_assoc, w269440] using hy v.1.1 v.1.2 v.2
  · have hw : Finsupp.weight (fun v : v973332 fun _ : η' => n => (c : ℝ) * w269440 p v) d =
        c * v957260 p 1 d := by
      simp [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
    rw [hw]
    exact mul_le_mul_of_nonneg_left (w606670.1 hQ d hd) c.cast_nonneg

end CharP

theorem w129323 : w923000 := fun p _ K _ _ n _ _ _ _ x =>
  ⟨w251555 p K n x, w732725 p K n x, fun _ _ _ _ => w346921,
    w396502 K n x, w756427 K n x, fun _ _ _ ha hb => ⟨ha.add hb, ha.v480196⟩,
    fun _ _ _ _ => w685856.mul, fun _ _ _ k hy => w740156 hy k⟩

end w403962.w494645
