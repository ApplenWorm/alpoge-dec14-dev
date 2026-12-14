module

public import P.M54562
public import P.M60539
import P.M38654
import P.M88122
import P.M00188

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
open w903466
namespace w668174
open v746865 w904492 v747052.Sub

theorem w143628 {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * w271316 α β e = 1 := by
  have low : ((w271316 α β e).submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [w271316]
    · have : (i : ℕ) < j := hij
      simp [w271316, this.ne, show (i : ℕ) ≠ j + 1 by omega]
  have high : ((w271316 α β e).submatrix Fin.succ id).det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [w271316]
    · have : (j : ℕ) < i := hij
      simp [w271316, this.ne', show (i : ℕ) + 1 ≠ j by omega]
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  have w581994 : ∀ f : Fin e → Fin (e + 1), ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ,
      s * w271316 α β e = ((w271316 α β e).submatrix f id).det • (1 : Matrix (Fin e) (Fin e) ℤ) := fun f =>
    ⟨_, (Matrix.mul_assoc (Matrix.adjugate _) (w051120 ℤ f) _).trans (by rw [w079189, Matrix.adjugate_mul])⟩
  obtain ⟨s, hs⟩ := w581994 Fin.succ
  obtain ⟨s', hs'⟩ := w581994 Fin.castSucc
  refine ⟨a • s + b • s', ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs, hs', low, high, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

theorem w665730 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    w741098 g.adjugate e * w741098 g e = 1 := by
  rw [← w582074, Matrix.mul_adjugate, hg, one_smul, w593872]

theorem w110156 (p : ℤ × ℤ) (e : ℕ) : w837720 ℚ (w781849 p e) = w781849 (v385319 p) e :=
  w805920 (Int.castRingHom ℚ) p e

theorem w038242 (α β : ℤ) (e : ℕ) : w837720 ℚ (w271316 α β e) = w271316 (α : ℚ) β e :=
  w314081 (Int.castRingHom ℚ) α β e

theorem w479388 (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : w837720 ℚ (w741098 g e) = w741098 (w837720 ℚ g) e :=
  w902598 (Int.castRingHom ℚ) g e

theorem w893910 {R : Type} [CommRing R] {M : v747052.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => v089970 M.W t x i) ∈ N.1 := by
  have sum : (fun _ : Unit => v089970 M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext
    simp [w830422]
  exact sum ▸ N.1.sum_mem fun j _ => h j

theorem w582531 {R : Type} [CommRing R] {M : v747052.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, mul_smul]
  exact N.1.smul_mem b h

theorem w529812 {R : Type} [CommRing R] {M : v747052.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by rw [w744018, v834731]⟩

variable {A : v746865} {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}

theorem w532223 (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.v957874 v (v385319 p) := by
  simp [w494126.u, v999155.v957874, E.cast, w837720, v385319]

theorem w746958 (hp : E.w932892 (v385319 p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← w532223, h, Int.cast_zero])

theorem w079680 (hp : E.w932892 (v385319 p)) (j : ℕ) :
    v569334 (w781849 p (j + 1)) (E.w915440 (j + 1)) = w373349 (w271316 p.2 (-p.1) j) (E.w915440 j) := by
  have off : E.w932892 (((-p.1 : ℤ) : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simpa [v385319, Prod.ext_iff] using h
    · simp only [v999155.v957874, v385319, Int.cast_neg] at h ⊢
      linarith
  rw [v569334, w373349, w110156, w599708 hp.1, w038242, ← E.w933833 off j, v116500, inf_comm,
    Int.cast_neg]
  rfl

theorem w806848 (hp : E.w932892 (v385319 p)) (j : ℕ) :
    w373349 (w781849 p (j + 1)) (E.w915440 (j + 1)) = (E.v892529 (v385319 p)).step (E.w492462 - j) := by
  have idx : E.v498322 (E.w492462 - j) = j + 1 := by
    rw [v999155.v498322, show (E.w492462 - j : ℝ) = ((E.w492462 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [E.w542641 hp, w373349, w110156]
  exact congrArg (fun e => (E.w915440 e).map (w781849 (v385319 p) e)) idx.symm

theorem w093978 (hp : E.w932892 (v385319 p)) : w327685 (E.v892529 (v385319 p)) E.w492462 := E.w775319 hp ▸ E.w093978 hp.1

theorem w818702 (hp : E.w932892 (v385319 p)) : (E.v892529 (v385319 p)).v463997 = ∑ v, (E.z v).v463997 :=
  E.w775319 hp ▸ E.w818702 hp.1

theorem w954041 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem w545664 {y : A.M.F} {R : ℕ} (hy : w327685 y R) :
    ∑ j ∈ Finset.range (2 * R), w322504.w553964 (y.step (R - j)) = R + y.v463997 := by
  rw [← hy.w499633, A.mass, mul_one, add_comm]

theorem w747182 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem w562135 (hp : E.w932892 (v385319 p)) :
    ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (E.w915440 j) - j * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j))) =
      w225675 (E.v892529 (v385319 p)) ^ 2 - E.w492462 ^ 2 := by
  simp only [E.w933723 hp.1, E.w775319 hp]
  rw [(w093978 E hp).w803044, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, w747182,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem w491130 {y : A.M.F} {R : ℕ} (hy : w327685 y R) : |y.v463997| ≤ R := by
  have sum := w545664 hy
  have low : 0 ≤ ∑ j ∈ Finset.range (2 * R), w322504.w553964 (y.step (R - j)) :=
    Finset.sum_nonneg fun _ _ => w322504.w847496 _
  have high := Finset.sum_le_card_nsmul (Finset.range (2 * R)) (fun j => w322504.w553964 (y.step (R - j))) 1
    fun _ _ => (w322504.w168669 le_top).trans_eq A.mass
  rw [Finset.card_range, nsmul_one, Nat.cast_mul, Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem w257955 {y : A.M.F} {R : ℕ} (hy : w327685 y R) : w225675 y.w219048 ≤ R := by
  have hy' := w438137.2 hy
  have w694196 : y.v804745 R := ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha), hy'.2.2⟩
  have one : v296260 (A.M.Sub Unit) = 1 := A.mass
  exact (w560912.w257955 one y).trans (w694196.w847700 R.cast_nonneg one.le)

end w668174
end w357961
