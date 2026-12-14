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

theorem w496228 (v : Fin 3) : (v259673 v).det = 1 := by
  fin_cases v <;> simp [v259673, Matrix.det_fin_two]
theorem w511981 (v : Fin 3) : (w837720 ℚ (v259673 v)).det ≠ 0 := by
  rw [w837720, ← Int.cast_det, w496228]
  simp
theorem w619109 (v : Fin 3) : v232916 (v259673 v) ≤ 1 := by
  fin_cases v <;> decide
namespace v817492
variable {a b c : ℕ} {E : w904492.v999155 A.M 4} {R₀ R₁ : ℕ} {ν : v001272 A} (h : v817492 a b c E R₀ R₁ ν)
include h

theorem w854611 (v : Fin 3) : w837720 ℚ (v259673 v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.w581994 v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [v259673]
theorem w560302 : Pairwise fun v w : Fin 3 => w837720 ℚ (v259673 v) 0 0 * w837720 ℚ (v259673 w) 0 1 ≠
    w837720 ℚ (v259673 v) 0 1 * w837720 ℚ (v259673 w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [v259673] at hvw ⊢
def v395425 : w494126 A 3 :=
  ⟨⟨fun v => w837720 ℚ (v259673 v), w511981, h.w560302, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩,
    v259673, fun _ => rfl, w496228, fun _ => h.fin _, 1, w619109⟩

theorem w763974 : h.v395425.w492462 = 3 * R₀ := by
  simp [v395425, w904492.v999155.w492462]
theorem w580239 (e : ℕ) (v : Fin 3) :
    h.v395425.w915440 e ≤ v272779 (w837720 ℚ (v259673 v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
theorem w706136 {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.w915440 e =
      h.v395425.w915440 e ⊓ (w904492.w022620 (E.z 3) R₁).v663963 (w837720 ℚ (v393700 (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [w132795 E h.v395425.tov999155 h.w854611 (fun _ => rfl)
      (fun v => by fin_cases v <;> simp [v395425, h.range]) e, w815202 he, hR,
    w278522 (Nat.cast_ne_zero.2 h.w427085) (E.det _) (congrFun h.w581994 (Fin.last 3))
      (hR ▸ h.w724603) he]
  rfl
theorem v847862 : 2 * R₁ ≤ 2 * E.w492462 := by
  rw [h.w492462]
  omega
theorem w069986 :
    w373349 (fromCols (v393700 (a : ℤ) c (2 * R₁) (2 * E.w492462))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (w550236 (h.v395425.w915440 (2 * E.w492462)) (w904492.w022620 (E.z 3) R₁)) = ⊤ := by
  refine w533060 _ ?_
  rw [← h.w706136 h.v847862, w304395 _ le_rfl, w304395 _ (by rw [h.w763974, h.w492462]; omega),
    w240672 h.w724603, h.w763974]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, v395425, h.range, h.w492462, A.mass]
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
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (w573381 : v259673 v 0 0 * a + v259673 v 0 1 * c = (u : ℤ)) := by
    have := w587118 d (w797744 _ h.v395425.fin _) (h.fin _) (h.fin 3) h.w724603 (w496228 v)
      (h.w580239 _ v) h.w069986 hu fun j i => by rw [← w573381]; exact w154964 h.v847862 _ _ j i
    rwa [w610662 h.w724603 (R₀ - (E.z v.castSucc).v463997) 1
      (f := fun j => (R₀ : ℝ) - j - (E.z v.castSucc).v463997) fun j => by ring, one_mul] at this
  have ha := key 0 a h.w914958 (by simp [v259673])
  have hb := key 1 b h.w954070 (by simp [v259673]; have := h.add; omega)
  have hc := key 2 c h.w427085 (by simp [v259673])
  simp only [Fin.reduceCastSucc] at ha hb hc
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨w138855 h.w914958 h.w427085 h.w868032,
    w138855 h.w954070 h.w427085 h.w527883⟩),
    Finset.sum_union (w138855 h.w914958 h.w954070 h.w073250)]
  linarith
theorem v746011 {m : ℝ} (w495872 : d.w921249 (w258429 (E.z 0) R₀) (w872344 (c / a) R₀) ≤
      (E.z 0).v463997 * Real.log (c / a) + m) :
    d.w733565 ν (h.v395425.w915440 (2 * E.w492462)) - d.w664959 ν (E.z 3) + A.w464261 a (E.z 3) (E.z 0) +
        A.w464261 b (E.z 3) (E.z 1) + A.w464261 c (E.z 3) (E.z 2) + d.w731718 (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.w492462 + ∑ v, (E.z v).v463997) * (R₁ - (E.z 3).v463997) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.w492462 + R₀)) + w894435 (2 * E.w492462 + 2 * R₁) +
          2 * R₁ * (m + 3 * w894435 (4 * R₀ + 3)) +
          3 * w894435 ((2 * R₀ + 2) * (2 * R₁) + (2 * E.w492462 + 2 * R₁))) ≤
      d.w733565 ν (E.w915440 (2 * E.w492462)) := by
  have hΓ := w797744 _ h.v395425.fin (2 * E.w492462)
  have hS : A.v968609 (w904492.w022620 (E.z 3) R₁) := w739496 fun j => (h.fin 3).2 _
  have hs := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨h.v026001 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _) h.w914958,
      h.v026001 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _) h.w954070⟩,
      h.v026001 (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.w427085⟩
  have w692547 := h.w580239 (2 * E.w492462) 0
  rw [show w837720 ℚ (v259673 0) = 1 by simp [v259673], w797830] at w692547
  have top := h.w069986
  rw [w373349, w351798, w182493, v747052.Sub.v117787, w815202 h.v847862] at top
  obtain ⟨q, hq, w573381⟩ := w209381 d h.a_pos (by have := h.add; omega) h.v847862 hΓ (h.fin 0) (h.int 0)
    (h.fin 3) w692547 top w495872
  have w660897 := w996940 d _ ν hΓ hS h.w069986 _ hs hq
  rw [← h.w706136 h.v847862, w815202 h.v847862] at w660897
  have w937869 : d.w733565 ν (w904492.w022620 (E.z 3) R₁) = -d.w664959 ν (E.z 3) := by
    rw [w904492.w022620, d.w931814 ν fun j => (h.fin 3).2 _, d.w431786 ν (h.fin 3) h.w724603, neg_neg,
      w988747 R₁ fun x => d.w733565 ν ((E.z 3).step x)]
  have loc := h.w903679 d
  have w055743 : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h.w954070
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.w427085
  rw [Real.log_div hc0.ne' (Nat.cast_ne_zero.2 h.w914958)] at w573381
  have hsum : ∑ j, w224881 (E.z 3) R₁ j * ((2 * E.w492462 : ℕ) * Real.log 2 +
      ((2 * E.w492462 : ℕ) - 1 - j) * Real.log c -
        (R₀ - j - (E.z 0).v463997) * (Real.log c - Real.log a)) = _ :=
    w610662 h.w724603 ((2 * E.w492462 : ℕ) * Real.log 2 + ((2 * E.w492462 : ℕ) - 1) * Real.log c -
      (R₀ - (E.z 0).v463997) * (Real.log c - Real.log a)) (Real.log a) fun j => by ring
  rw [hsum] at w573381
  have w201645 : Real.log b ≤ Real.log c :=
    Real.log_le_log w055743 (Nat.cast_le.2 (by have := h.add; omega))
  have w173035 : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero w055743.ne']
    exact Real.log_le_log hc0
      (by exact_mod_cast (by have := h.le; have := h.add; omega : c ≤ 2 * b))
  have L2 := Real.log_nonneg one_le_two
  have w669257 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have w588463 : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have w859874 := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (w491130 (h.int 1) : |(E.z 1).v463997| ≤ R₀)
  have w552374 := abs_le.1 (w491130 h.w724603)
  have M0 := w398794 (z := E.z 3) (R := R₁)
  have w064955 := w270598 (z := E.z 3) (R := R₁)
  have w109557 := sub_nonneg.2 w552374.2
  have D1 : (R₁ : ℝ) - (E.z 3).v463997 ≤ 2 * R₁ := by linarith
  have w214124 := sub_nonneg.2 μ1.2
  have w459039 := mul_le_mul_of_nonneg_right (by linarith : Real.log c - Real.log 2 ≤ Real.log b)
    (mul_nonneg w214124 w109557)
  have w367924 := mul_le_mul_of_nonneg_right w201645 M0
  have w931733 := mul_le_mul_of_nonneg_left w064955 w859874
  have w421781 :=
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).v463997) ^ 2 ≤ 4 * R₁ ^ 2) w859874
  have w255218 := mul_nonneg w859874 w109557
  have w590838 := mul_le_mul_of_nonneg_left (mul_le_mul D1
    (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).v463997 ≤ 8 * R₀ + 2 * R₁) (by linarith)
    (by positivity)) L2
  push_cast [h.w492462, Fintype.card_fin, Fin.sum_univ_four] at w573381 w660897 ⊢
  linarith
end v817492
end w339620
end w357961
