module

public import P.M51952
public import P.M57646
public import P.M78848

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w339620
open w903466 v746865 Matrix
variable {A : v746865}

theorem w954468 {k : ℕ} (E : w904492.v999155 A.M k) (fin : ∀ v, A.w152852 (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (w581994 : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : w494126 A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose x y h using prim
  let w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -y v, x v]
  have one : ∀ v, (w858857 v).det = 1 := fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first : ∀ v, w837720 ℚ (w858857 v) 0 = E.g v 0 := fun v => by
    rw [w581994]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => w837720 ℚ (w858857 v), fun v => ?_, fun v w h => ?_, E.z, E.R, E.int⟩, w858857, fun _ => rfl, one, fin,
    Finset.univ.sup fun v => v232916 (w858857 v), fun v => Finset.le_sup (f := fun v => v232916 (w858857 v))
      (Finset.mem_univ v)⟩, first, rfl, rfl, fun _ _ => rfl⟩
  · rw [w837720, ← Int.cast_det, one]
    simp
  · simpa only [first] using E.w560302 h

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
  simp [w904492.v999155.w492462, h.range, Fin.sum_univ_four]
  ring
theorem w914958 : a ≠ 0 := by have := h.a_pos; omega
theorem w954070 : b ≠ 0 := by have := h.a_pos; have := h.le; omega
theorem w427085 : c ≠ 0 := by have := h.a_pos; have := h.add; omega
theorem w868032 : Nat.Coprime a c := by rw [← h.add]; simpa using h.w073250
theorem w527883 : Nat.Coprime b c := by rw [← h.add]; simpa using h.w073250.symm
theorem w724603 : w904492.w327685 (E.z 3) R₁ := by simpa [h.range] using E.int 3
theorem int (v : Fin 3) : w904492.w327685 (E.z v.castSucc) R₀ := by
  have := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
theorem v026001 {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (w407711 : u ≠ 0) : Disjoint (w473136 u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((w222257 w407711).1 h₁).trans hu)

theorem w709002 : E.w932892 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (c : ℚ) + a ≠ 0 := by have := h.a_pos; positivity
  rw [w904492.v999155.v957874, congrFun h.w581994 v]
  fin_cases v <;> simp [this]

theorem v834982 (d : v622112 A) {C : ℝ} (hC : d.w719626 C) :
    d.w733565 ν (E.w915440 (2 * E.w492462)) + Real.log c * ((E.w492462 + ∑ v, (E.z v).v463997) * (R₁ - (E.z 3).v463997)) ≤
      -d.w664959 ν (E.v892529 (1, -1)) + Real.log c * w225675 (E.z 3).w219048 * w225675 (E.v892529 (1, -1)).w219048 +
        Real.log 2 * (R₁ * E.w492462) + C * E.w492462 ^ 2 * Real.log (2 * E.w492462) := by
  obtain ⟨E', hg, hz, hR, hu⟩ := w954468 E h.fin ![(1, 0), (-1, 1), (0, 1), (c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.w868032.symm).neg_right])
    (fun v => by rw [congrFun h.w581994 v]; fin_cases v <;> simp)
  have pt : v385319 (1, -1) = (1, -1) := by simp [v385319]
  have hac : a + c ≠ 0 := by have := h.a_pos; omega
  obtain ⟨off, fib⟩ := w132574 hg hz hR h.w709002
  have w492462 : E'.w492462 = E.w492462 := by rw [w904492.v999155.w492462, hR]; rfl
  have u₃ : E'.u 3 (1, -1) = (a + c : ℕ) := by simp [hu, add_comm]
  have star := (hC E' (1, -1) ν (fun v => if v = 3 then w473136 (a + c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases w573381 : v = 3 <;> simp [w573381, show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.v026001 (dvd_mul_left _ _) hac, Finset.disjoint_empty_left _])).1
  have ln : w945367 (w473136 (a + c)) (a + c : ℕ) = Real.log (a + c : ℕ) := by
    simp only [w945367, ← w956688 hac, mul_comm]
  have w642612 : ∀ u, w945367 ∅ u = 0 := fun _ => Finset.sum_empty
  have ht₀ : ht (1, -1) = 0 := by simp [ht]
  simp only [pt, fib, w492462, w971134 hg hz hR, hz, hR, h.range, Fin.sum_univ_four, Fin.reduceEq, reduceIte, u₃, ln,
    w642612, ht₀, ← w706765 hac, Finset.sum_empty, mul_zero, zero_mul, zero_add, add_zero] at star
  have hp : ((1, -1) : ℚ × ℚ) ≠ 0 := h.w709002.1
  have w501155 : w904492.w327685 (E.v892529 (1, -1)) E.w492462 := E.w775319 h.w709002 ▸ E.w093978 hp
  have mean : (E.v892529 (1, -1)).v463997 = ∑ v, (E.z v).v463997 := E.w775319 h.w709002 ▸ E.w818702 hp
  have w464261 := (abs_le.1 (w884901 (Int.natCast_ne_zero.2 hac) (E.v892529 (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at w464261
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.w427085)
  have low : Real.log c ≤ Real.log (a + c : ℕ) := Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have := h.add; omega : a + c ≤ 2 * c)
  have n₀ := mul_nonneg (w603083 (E.z 3).w219048) (w603083 (E.v892529 (1, -1)).w219048)
  have n₁ := mul_le_mul (w257955 h.w724603) (w257955 w501155) (w603083 _) R₁.cast_nonneg
  have m₀ : 0 ≤ (E.w492462 + (E.v892529 (1, -1)).v463997) * (R₁ - (E.z 3).v463997) :=
    mul_nonneg (by linarith [(abs_le.1 (w491130 w501155)).1]) (by linarith [(abs_le.1 (w491130 h.w724603)).2])
  have h₁ := mul_le_mul_of_nonneg_right low m₀
  have h₂ := mul_le_mul_of_nonneg_right high n₀
  have h₃ := mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [w492462] at star
  linarith

end v817492
end w339620
end w357961
