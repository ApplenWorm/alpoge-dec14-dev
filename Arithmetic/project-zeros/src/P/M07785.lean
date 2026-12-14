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
  obtain ⟨x, y, hxy⟩ := h.pow (m := e) (n := e)
  set m := w271316 α β e
  set U : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.succ id
  set L : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.castSucc id
  have hU : U.det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U, m, w271316]
    · intro i j hij
      simp only [U, m, w271316, Matrix.submatrix_apply, id, Fin.val_succ]
      have : (j : ℕ) < i := hij
      split_ifs <;> omega
  have hL : L.det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L, m, w271316]
    · intro i j hij
      simp only [L, m, w271316, Matrix.submatrix_apply, id, Fin.val_castSucc]
      have : (i : ℕ) < j := hij
      split_ifs <;> omega
  let w523471 : Matrix (Fin e) (Fin (e + 1)) ℤ := w051120 ℤ Fin.succ
  let w459411 : Matrix (Fin e) (Fin (e + 1)) ℤ := w051120 ℤ Fin.castSucc
  have w654338 : w523471 * m = U := w079189 _ _
  have hPL : w459411 * m = L := w079189 _ _
  refine ⟨(x • U.adjugate) * w523471 + (y • L.adjugate) * w459411, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, w654338, hPL, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.adjugate_mul, Matrix.adjugate_mul, hU, hL, smul_smul, smul_smul,
    ← add_smul, hxy, one_smul]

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
  have hx : (fun _ : Unit => v089970 M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext u
    simp [w830422]
  exact hx ▸ N.1.sum_mem fun j _ => h j

theorem w582531 {R : Type} [CommRing R] {M : v747052.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, ← smul_smul]
  exact N.1.smul_mem b h

theorem w529812 {R : Type} [CommRing R] {M : v747052.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by funext u; simp [w830422]⟩

variable {A : v746865} {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}

theorem w532223 (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.v957874 v (v385319 p) := by
  simp [w494126.u, w904492.v999155.v957874, E.cast v, v385319]

theorem w746958 (hp : E.w932892 (v385319 p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← w532223, h, Int.cast_zero])

theorem w079680 (hp : E.w932892 (v385319 p)) (j : ℕ) :
    v569334 (w781849 p (j + 1)) (E.w915440 (j + 1)) = w373349 (w271316 p.2 (-p.1) j) (E.w915440 j) := by
  have hneg : E.w932892 (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
      simp [v385319, Prod.ext_iff, h.1, h.2]
    · simp only [w904492.v999155.v957874, v385319] at h ⊢
      linear_combination -h
  have hm : w837720 ℚ (w271316 p.2 (-p.1) j) = w271316 (p.2 : ℚ) (-(p.1 : ℚ)) j := by
    rw [w038242, Int.cast_neg]
  rw [v569334, w373349, w110156, hm, w599708 hp.1, ← w904492.v999155.w933833 E.tov999155 hneg j,
      v116500, inf_comm]
  rfl

theorem w806848 (hp : E.w932892 (v385319 p)) (j : ℕ) :
    w373349 (w781849 p (j + 1)) (E.w915440 (j + 1)) = (E.v892529 (v385319 p)).step (E.w492462 - j) := by
  have hidx : E.v498322 ((E.w492462 : ℝ) - j) = j + 1 := by
    have hc : ⌈((E.w492462 : ℝ) - j)⌉ = (E.w492462 : ℤ) - j := by
      exact_mod_cast Int.ceil_intCast ((E.w492462 : ℤ) - j)
    simp only [w904492.v999155.v498322, hc]
    omega
  rw [w904492.v999155.w542641 E.tov999155 hp, hidx, w373349, w110156]

theorem w093978 (hp : E.w932892 (v385319 p)) : w327685 (E.v892529 (v385319 p)) E.w492462 :=
  w904492.v999155.w775319 E.tov999155 hp ▸ w904492.v999155.w093978 E.tov999155 hp.1

theorem w818702 (hp : E.w932892 (v385319 p)) : (E.v892529 (v385319 p)).v463997 = ∑ v, (E.z v).v463997 :=
  w904492.v999155.w775319 E.tov999155 hp ▸ w904492.v999155.w818702 E.tov999155 hp.1

theorem w954041 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  symm
  refine Finset.sum_nbij' (fun j : ℕ => (R : ℤ) - j)
      (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ioc] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro j _
    simp
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    push_cast
    rfl

theorem w545664 {y : A.M.F} {R : ℕ} (hy : w327685 y R) :
    ∑ j ∈ Finset.range (2 * R), w322504.w553964 (y.step (R - j)) = R + y.v463997 := by
  rw [← hy.w499633, A.mass, mul_one, add_comm]

theorem w747182 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n : ℝ) + 1 - 1 - n = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem w562135 (hp : E.w932892 (v385319 p)) :
    ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (E.w915440 j) - j * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j))) =
      w225675 (E.v892529 (v385319 p)) ^ 2 - E.w492462 ^ 2 := by
  have hl (j : ℕ) :
      w322504.w553964 (E.w915440 j) = ∑ i ∈ Finset.range j, w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - i)) := by
    rw [w904492.v999155.w933723 E.tov999155 hp.1 j, w904492.v999155.w775319 E.tov999155 hp]
  have hn := (w093978 E hp).w803044
  rw [A.mass, mul_one] at hn
  simp only [hl, Finset.sum_sub_distrib, w747182]
  rw [hn, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    push_cast
    ring

theorem w491130 {y : A.M.F} {R : ℕ} (hy : w327685 y R) : |y.v463997| ≤ R := by
  have hs := w545664 hy
  have hlo : 0 ≤ ∑ j ∈ Finset.range (2 * R), w322504.w553964 (y.step (R - j)) :=
    Finset.sum_nonneg fun j _ => w322504.w847496 _
  have hhi :
      ∑ j ∈ Finset.range (2 * R), w322504.w553964 (y.step (R - j)) ≤ ∑ j ∈ Finset.range (2 * R), (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => (w322504.w168669 le_top).trans_eq A.mass
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hhi
  push_cast at hhi
  rw [abs_le]
  constructor <;> linarith

theorem w257955 {y : A.M.F} {R : ℕ} (hy : w327685 y R) : w225675 y.w219048 ≤ R := by
  have hw : y.v804745 R :=
    { low := fun a ha => top_le_iff.1 (hy.2.1.ge.trans (y.anti ha))
      high := fun a ha => by
        have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
        have h3 : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
        exact le_bot_iff.1 ((hy.1 a).le.trans ((y.anti h3).trans hy.2.2.le)) }
  exact (w560912.w257955 (L := A.M.Sub Unit) A.mass y).trans
      (hw.w847700 (Nat.cast_nonneg R) A.mass.le)

end w668174
end w357961
