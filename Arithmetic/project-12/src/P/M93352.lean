module

public import P.M89657
public import P.M55782
public import P.M27654
public import P.M94683

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w339620
open w903466 v746865 Matrix v747052.Sub
variable {A : v746865}

def v259673 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem w496228 (v : Fin 3) : (v259673 v).det = 1 := by fin_cases v <;> simp [v259673]

theorem w511981 (v : Fin 3) : (w837720 ℚ (v259673 v)).det ≠ 0 := by
  rw [w837720, ← Int.cast_det, w496228]
  simp

theorem w619109 (v : Fin 3) : v232916 (v259673 v) ≤ 1 :=
  Finset.sup_le fun ⟨i, j⟩ _ => by fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [v259673]

namespace v817492
variable {a b c : ℕ} {E : w904492.v999155 A.M 4} {R₀ R₁ : ℕ} {ν : v001272 A} (h : v817492 a b c E R₀ R₁ ν)
include h

theorem w854611 (v : Fin 3) : w837720 ℚ (v259673 v) 0 = E.g v.castSucc 0 := by
  rw [congrFun h.w581994 v.castSucc]
  ext i
  fin_cases v <;> fin_cases i <;> simp [v259673]

theorem w560302 : Pairwise fun v w : Fin 3 => w837720 ℚ (v259673 v) 0 0 * w837720 ℚ (v259673 w) 0 1 ≠
    w837720 ℚ (v259673 v) 0 1 * w837720 ℚ (v259673 w) 0 0 := fun v w hvw => by
  simpa only [h.w854611] using E.w560302 ((Fin.castSucc_injective 3).ne hvw)

def v395425 : w494126 A 3 :=
  ⟨⟨fun v => w837720 ℚ (v259673 v), w511981, h.w560302, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩, v259673,
    fun _ => rfl, w496228, fun _ => h.fin _, 1, w619109⟩

theorem w763974 : h.v395425.w492462 = 3 * R₀ := by simp [v395425, w904492.v999155.w492462]

theorem w580239 (e : ℕ) (v : Fin 3) : h.v395425.w915440 e ≤ v272779 (w837720 ℚ (v259673 v)) (E.z v.castSucc) R₀ e := iInf_le _ v

theorem w706136 {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.w915440 e = h.v395425.w915440 e ⊓ (w904492.w022620 (E.z 3) R₁).v663963 (w837720 ℚ (v393700 (a : ℤ) c (2 * R₁) e)) := by
  rw [w132795 E h.v395425.tov999155 h.w854611 (fun _ => rfl) (fun v => by rw [h.range]; fin_cases v <;> rfl),
    w815202 he, ← w278522 (Nat.cast_ne_zero.2 h.w427085) (E.det 3) (congrFun h.w581994 3) h.w724603 he, h.range]
  rfl

theorem v847862 : 2 * R₁ ≤ 2 * E.w492462 := by rw [h.w492462]; omega

theorem w069986 : w373349 (fromCols (v393700 (a : ℤ) c (2 * R₁) (2 * E.w492462)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (w550236 (h.v395425.w915440 (2 * E.w492462)) (w904492.w022620 (E.z 3) R₁)) = ⊤ := by
  refine w533060 _ ?_
  rw [← h.w706136 h.v847862, w304395 E le_rfl, w304395 h.v395425.tov999155 (by rw [h.w763974, h.w492462]; omega),
    w240672 h.w724603, h.w763974, A.mass, h.w492462]
  simp [v395425, Fin.sum_univ_four, Fin.sum_univ_three, h.range]
  ring

variable (d : v622112 A)

include d in
theorem w903679 :
    A.w464261 a (E.z 3) (E.z 0) + A.w464261 b (E.z 3) (E.z 1) + A.w464261 c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).v463997) * (R₁ - (E.z 3).v463997) - w664351 (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).v463997) * (R₁ - (E.z 3).v463997) - w664351 (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).v463997) * (R₁ - (E.z 3).v463997) - w664351 (E.z 3) R₁)) ≤
    ∑ ℓ ∈ w473136 a ∪ w473136 b ∪ w473136 c, Real.log ℓ * A.w884184 ℓ
      (fromCols (v393700 (a : ℤ) c (2 * R₁) (2 * E.w492462)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (w550236 (h.v395425.w915440 (2 * E.w492462)) (w904492.w022620 (E.z 3) R₁)) := by
  have one := fun (v : Fin 3) {u : ℕ} (hu : u ≠ 0) (e : v259673 v 0 0 * a + v259673 v 0 1 * c = u) =>
    w587118 d (w797744 h.v395425.tov999155 h.v395425.fin _) (h.fin v.castSucc) (h.fin 3) h.w724603 (w496228 v)
      (h.w580239 _ v) h.w069986 hu fun j i => e ▸ w154964 h.v847862 _ _ j i
  have h₀ := one 0 h.w914958 (by simp [v259673])
  have h₁ := one 1 h.w954070 (by simp [v259673, ← h.add])
  have h₂ := one 2 h.w427085 (by simp [v259673])
  rw [w610662 h.w724603 (R₀ - w560912.v463997 _) 1 fun _ => by rw [one_mul, sub_right_comm]] at h₀ h₁ h₂
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨w138855 h.w914958 h.w427085 h.w868032,
    w138855 h.w954070 h.w427085 h.w527883⟩), Finset.sum_union (w138855 h.w914958 h.w954070 h.w073250)]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at h₀ h₁ h₂
  linarith

theorem v746011 {m : ℝ} (w495872 : d.w921249 (w258429 (E.z 0) R₀) (w872344 (c / a) R₀) ≤
      (E.z 0).v463997 * Real.log (c / a) + m) :
    d.w733565 ν (h.v395425.w915440 (2 * E.w492462)) - d.w664959 ν (E.z 3) + A.w464261 a (E.z 3) (E.z 0) + A.w464261 b (E.z 3) (E.z 1) +
        A.w464261 c (E.z 3) (E.z 2) + d.w731718 (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.w492462 + ∑ v, (E.z v).v463997) * (R₁ - (E.z 3).v463997) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.w492462 + R₀)) + w894435 (2 * E.w492462 + 2 * R₁) + 2 * R₁ * (m + 3 * w894435 (4 * R₀ + 3)) +
          3 * w894435 ((2 * R₀ + 2) * (2 * R₁) + (2 * E.w492462 + 2 * R₁))) ≤
      d.w733565 ν (E.w915440 (2 * E.w492462)) := by
  have hΓ := w797744 h.v395425.tov999155 h.v395425.fin (2 * E.w492462)
  have hS : ∀ j : Fin (2 * R₁), A.v968609 ((E.z 3).step (R₁ - j)) := fun _ => (h.fin 3).2 _
  have w069986 := h.w069986
  rw [w373349, w351798, w182493, v747052.Sub.v117787, w815202 h.v847862] at w069986
  have first : h.v395425.w915440 (2 * E.w492462) ≤ v010477 (E.z 0) R₀ (2 * E.w492462) := by
    simpa [v259673, w797830] using h.w580239 (2 * E.w492462) 0
  obtain ⟨q, hq, real⟩ := w209381 d h.a_pos (h.add ▸ Nat.le_add_right a b) h.v847862 hΓ (h.fin 0) (h.int 0)
    (h.fin 3) first w069986 w495872
  have w660897 := w996940 d _ ν hΓ (w739496 hS) h.w069986 (w473136 a ∪ w473136 b ∪ w473136 c)
    (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨h.v026001 ⟨b * c * (a + c), by ring⟩ h.w914958, h.v026001 ⟨a * c * (a + c), by ring⟩ h.w954070⟩,
        h.v026001 ⟨a * b * (a + c), by ring⟩ h.w427085⟩) hq
  have star : d.w733565 ν (w904492.w022620 (E.z 3) R₁) = -d.w664959 ν (E.z 3) := by
    rw [d.w431786 ν (h.fin 3) h.w724603, neg_neg, w988747 R₁ fun i => d.w733565 ν ((E.z 3).step i)]
    exact d.w931814 ν hS
  have loc := h.w903679 d
  rw [← w904492.w022620, ← h.w706136 h.v847862, star, w815202 h.v847862, Fintype.card_fin, Fintype.card_fin] at w660897
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 h.a_pos
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.w954070)
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.w427085)
  have low : Real.log b ≤ Real.log c := Real.log_le_log hb (by exact_mod_cast h.add ▸ Nat.le_add_left b a)
  have high : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hb.ne']
    exact Real.log_le_log hc (by exact_mod_cast (by have := h.add; have := h.le; omega : c ≤ 2 * b))
  rw [Real.log_div hc.ne' ha.ne', w610662 h.w724603 (((2 * E.w492462 : ℕ) : ℝ) * Real.log 2 +
    (((2 * E.w492462 : ℕ) : ℝ) - 1) * Real.log c - (R₀ - (E.z 0).v463997) * (Real.log c - Real.log a)) (Real.log a)
    fun _ => by ring] at real
  obtain ⟨m₃, m₃'⟩ := abs_le.1 (w491130 h.w724603)
  obtain ⟨m₁, m₁'⟩ := abs_le.1 (w491130 (h.int 1))
  simp only [Fin.castSucc_one] at m₁ m₁'
  have Υ : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have W : (R₀ - (E.z 1).v463997) * (R₁ - (E.z 3).v463997) - w664351 (E.z 3) R₁ ≤ 2 * R₀ * (2 * R₁) := by
    have := mul_le_mul (show R₀ - (E.z 1).v463997 ≤ 2 * R₀ by linarith) (show R₁ - (E.z 3).v463997 ≤ 2 * R₁ by linarith)
      (by linarith) (by positivity)
    linarith [w398794 (z := E.z 3) (R := R₁)]
  have e₁ := mul_le_mul_of_nonneg_left W (sub_nonneg.2 low)
  have e₂ := mul_le_mul_of_nonneg_right (show Real.log c - Real.log b ≤ Real.log 2 by linarith)
    (show (0 : ℝ) ≤ 2 * R₀ * (2 * R₁) by positivity)
  have e₃ := mul_le_mul_of_nonneg_left (show R₁ - (E.z 3).v463997 ≤ 2 * R₁ by linarith)
    (show (0 : ℝ) ≤ 2 * E.w492462 * Real.log 2 by positivity)
  have e₄ := mul_le_mul_of_nonneg_left (w270598 (z := E.z 3) (R := R₁)) Υ
  have e₅ := mul_le_mul_of_nonneg_left
    (show (R₁ - (E.z 3).v463997) * (R₁ - 1 - (E.z 3).v463997) ≤ 4 * R₁ ^ 2 by nlinarith) Υ
  have w492462 : (E.w492462 : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast h.w492462
  rw [Fin.sum_univ_four]
  push_cast at real
  rw [w492462] at real e₃ ⊢
  linarith

end v817492
end w339620
end w357961
