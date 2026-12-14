module

public import P.M51952
public import P.M57646
public import P.M78848

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace w357961
namespace w339620
open w903466 v746865 Matrix
variable {A : v746865}

theorem w954468 {k : ℕ} (E : w904492.v999155 A.M k) (fin : ∀ v, A.w152852 (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (w581994 : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : w494126 A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose s t hst using prim
  let w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -t v, s v]
  have one : ∀ v, (w858857 v).det = 1 := fun v => by
    rw [Matrix.det_fin_two_of]; linear_combination hst v
  have row : ∀ v j, w837720 ℚ (w858857 v) 0 j = E.g v 0 j := fun v j => by
    rw [w581994 v]; fin_cases j <;> rfl
  have w557112 : ∀ v, (w837720 ℚ (w858857 v)).det ≠ 0 := fun v => by
    rw [w837720, ← Int.cast_det, one]; simp
  refine ⟨⟨⟨fun v => w837720 ℚ (w858857 v), w557112, fun v w hvw => by simpa only [row] using E.w560302 hvw,
    E.z, E.R, E.int⟩, w858857, fun _ => rfl, one, fin, _, fun v =>
      Finset.le_sup (f := fun v => v232916 (w858857 v)) (Finset.mem_univ v)⟩,
    fun v => funext (row v), rfl, rfl, fun v p => by simp [w494126.u, w858857]⟩

structure v817492 (a b c : ℕ) (E : w904492.v999155 A.M 4) (R₀ R₁ : ℕ) (ν : v001272 A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  w073250 : Nat.Coprime a b
  w665695 : 1 ≤ R₀
  w438590 : 1 ≤ R₁
  fin : ∀ v, A.w152852 (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  w581994 : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace v817492
variable {a b c : ℕ} {E : w904492.v999155 A.M 4} {R₀ R₁ : ℕ} {ν : v001272 A} (h : v817492 a b c E R₀ R₁ ν)
include h

theorem w492462 : E.w492462 = 3 * R₀ + R₁ := by
  simp [w904492.v999155.w492462, h.range, Fin.sum_univ_four]; omega

theorem w914958 : a ≠ 0 := by have := h.a_pos; omega

theorem w954070 : b ≠ 0 := by have := h.a_pos; have := h.le; omega

theorem w427085 : c ≠ 0 := by have := h.a_pos; have := h.add; omega

theorem w868032 : Nat.Coprime a c := by
  rw [← h.add, Nat.coprime_self_add_right]; exact h.w073250

theorem w527883 : Nat.Coprime b c := by
  rw [← h.add, Nat.coprime_add_self_right]; exact h.w073250.symm

theorem w724603 : w904492.w327685 (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : w904492.w327685 (E.z v.castSucc) R₀ := by
  have w573381 := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using w573381

theorem v026001 {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (w407711 : u ≠ 0) :
    Disjoint (w473136 u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν => h.off ℓ hν (((w222257 w407711).1 hℓ).trans hu)

theorem w709002 : E.w932892 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have hc : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.w427085
  rw [w904492.v999155.v957874, congrFun h.w581994 v]
  fin_cases v <;> simp; linarith

theorem v834982 (d : v622112 A) {C : ℝ} (hC : d.w719626 C) :
    d.w733565 ν (E.w915440 (2 * E.w492462)) +
        Real.log c * ((E.w492462 + ∑ v, (E.z v).v463997) * (R₁ - (E.z 3).v463997)) ≤
      -d.w664959 ν (E.v892529 (1, -1)) + Real.log c * w225675 (E.z 3).w219048 * w225675 (E.v892529 (1, -1)).w219048 +
        Real.log 2 * (R₁ * E.w492462) + C * E.w492462 ^ 2 * Real.log (2 * E.w492462) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.w427085
  have hu0 : a + c ≠ 0 := by have := h.w427085; omega
  obtain ⟨E', hg, hz, hR, hu⟩ :=
    w954468 E h.fin ![(1, 0), (-1, 1), (0, 1), ((c : ℤ), -(a : ℤ))]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.w868032.symm).neg_right])
    (fun v => by rw [congrFun h.w581994 v]; fin_cases v <;> simp)
  have hoff := h.w709002
  obtain ⟨w325487, w423081⟩ := w132574 (D' := E'.tov999155) hg hz hR hoff
  have w707371 := w971134 (D' := E'.tov999155) hg hz hR (2 * E.w492462)
  have w181890 : E'.w492462 = E.w492462 := by simp only [w904492.v999155.w492462, hR]
  have hq : v385319 (1, -1) = (1, -1) := by simp [v385319]
  have w774704 : ht ((1 : ℤ), (-1 : ℤ)) = 0 := by simp [ht]
  let P : Fin 4 → Finset Nat.Primes := ![∅, ∅, ∅, w473136 (a + c)]
  have w286148 : Pairwise fun v w => Disjoint (P v) (P w) := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp [P] at hvw ⊢
  have hdisj : ∀ v, Disjoint (P v) ν.supp := by
    intro v
    fin_cases v <;> first
      | exact Finset.disjoint_empty_left _
      | exact h.v026001 (dvd_mul_left _ _) hu0
  have key := (hC E' (1, -1) ν P isCoprime_one_left (by rw [hq]; exact w325487) w286148 hdisj).1
  rw [hq, w423081, w181890, w707371, hz, hR, w774704, zero_mul, add_zero] at key
  set y := E.v892529 ((1 : ℚ), (-1 : ℚ)) with hy
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by rw [hu]; simp; omega
  have w870891 : E.R 3 = R₁ := by rw [h.range]; rfl
  have w178860 : ∀ u, w945367 ∅ u = 0 := fun _ => Finset.sum_empty
  have w526539 : w945367 (w473136 (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simp only [w945367, ← w956688 hu0, mul_comm]
  simp only [Fin.sum_univ_four, P, Matrix.cons_val, hu3, w526539, w870891, w178860, Finset.sum_empty,
    mul_zero, zero_add, ← w706765 hu0] at key
  have w110784 : w904492.w327685 y E.w492462 := by rw [hy, ← E.w775319 hoff]; exact E.w093978 hoff.1
  have w332151 : y.v463997 = ∑ v, (E.z v).v463997 := by
    rw [hy, ← E.w775319 hoff]; exact E.w818702 hoff.1
  have hP : 0 ≤ ((E.w492462 : ℝ) + y.v463997) * ((R₁ : ℝ) - (E.z 3).v463997) :=
    mul_nonneg (by linarith [(abs_le.1 (w491130 w110784)).1])
      (by linarith [(abs_le.1 (w491130 h.w724603)).2])
  have hG := (abs_le.1 (w884901 (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at hG
  have hN : 0 ≤ w225675 (E.z 3).w219048 * w225675 y.w219048 := mul_nonneg (w603083 _) (w603083 _)
  have w831488 : Real.log c ≤ Real.log (a + c : ℕ) :=
    Real.log_le_log hc (by exact_mod_cast (show c ≤ a + c by omega))
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.le; have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  rw [← w332151]
  linarith [mul_le_mul_of_nonneg_right w831488 hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (w257955 h.w724603) (w257955 w110784) (w603083 _)
      (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)]

end v817492
end w339620
end w357961
