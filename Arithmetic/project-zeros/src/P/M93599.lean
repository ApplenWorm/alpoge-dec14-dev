module

public import P.M29566
public import P.M85615

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w114273
open Flat (w844658)
variable {E : Finset ℝ}

structure w057328 (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem w481693 (hE : ∀ a ∈ E, 0 < a) : ∃ n e, w057328 E n e :=
  ⟨E.card, Fin.cons 0 (E.orderEmbOfFin rfl),
    Fin.strictMono_cons.2
      ⟨fun j => hE _ (E.orderEmbOfFin_mem rfl j), (E.orderEmbOfFin rfl).strictMono⟩,
    Fin.cons_zero _ _, by simpa using E.image_orderEmbOfFin_univ rfl⟩

namespace w057328
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : w057328 E n e)
include h

theorem v688826 {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by
  rw [← h.image] at ha
  simpa using ha

theorem v479103 (k : Fin (n + 1)) : 0 ≤ e k :=
  h.zero.symm.trans_le (h.mono.monotone (Fin.zero_le _))

theorem v585129 (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.v688826 ha
  exact h.zero.symm.trans_lt (h.mono (Fin.succ_pos α))

theorem v029146 (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.v688826 ha
  exact h.mono.monotone (Fin.le_last _)

theorem w354943 (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  refine Fin.cases (.inl h.zero) (fun α => .inr ?_) k
  exact h.image ▸ mem_image_of_mem _ (mem_univ α)

theorem w953085 : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ e, Fin.sum_univ_castSucc e, h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [h.zero, zero_mul, zero_add, Fin.succ_last, hl, mul_zero, add_zero, Fin.succ_castSucc]

end w057328

open Classical in
def w841928 (E : Finset ℝ) (y : ℝ) : Finset (w992292 E) :=
  {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem w072629 {y : ℝ} (b : Bool) : .inl b ∈ w841928 E y := by
  simp [w841928]

theorem w618652 {y : ℝ} {a : E} : .inr a ∈ w841928 E y ↔ (a : ℝ) ≤ y := by
  simp only [w841928, mem_filter, mem_univ, true_and, Sum.inr.injEq]
  exact ⟨fun h => h a rfl, fun h b hb => hb ▸ h⟩

theorem w838554 (hE : ∀ a ∈ E, 0 < a) : w076362 E = w841928 E 0 := by
  ext ((_ | _) | a) <;> simp [w076362, w072629, w618652, hE]

theorem v824745 {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = w841928 E y := by
  ext ((_ | _) | a) <;> simp [w072629, w618652, hy]

theorem w837667 (j : ℕ) : 0 ≤ v489123 j := Real.sqrt_nonneg _

private theorem w073768 {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : v297605) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have hy0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, by rwa [sub_nonneg, div_le_one hy0], (div_pos ha hy0).le,
    by ring, ?_⟩
  ext i
  fin_cases i <;> simp
  field_simp

private theorem v577448 (a b c d : ℝ) :
    dist (!₂[a, b] : v297605) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem w844424 : (0 : v297605) = !₂[0, 0] := by
  ext i
  fin_cases i <;> simp

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem w082551 (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    w844658 (fun v : w841928 E y => w420562 E j L v) =
      (L + y * v489123 j + √(L ^ 2 + (y * v489123 j) ^ 2)) / 2 := by
  have hw : 0 ≤ y * v489123 j := mul_nonneg (hy.elim (·.ge) fun h => (hE y h).le) (w837667 j)
  trans w844658 ![(0 : v297605), !₂[0, L], !₂[y * v489123 j, 0]]
  · apply le_antisymm <;> apply w451163
    · rintro ⟨(_ | _) | a, w573381⟩
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · refine segment_subset_convexHull ?_ ?_ (w073768 (hE _ a.2) (w618652.1 w573381) _)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
    · intro v
      fin_cases v
      · exact subset_convexHull ℝ _ ⟨⟨.inl false, w072629 _⟩, rfl⟩
      · exact subset_convexHull ℝ _ ⟨⟨.inl true, w072629 _⟩, rfl⟩
      · rcases hy with rfl | hy
        · refine subset_convexHull ℝ _ ⟨⟨.inl false, w072629 _⟩, ?_⟩
          simp [w420562, w844424]
        · exact subset_convexHull ℝ _ ⟨⟨.inr ⟨y, hy⟩, w618652.2 le_rfl⟩, rfl⟩
  rw [w078744, w844424]
  simp [v577448, Real.sqrt_sq hL, Real.sqrt_sq hw, abs_of_nonneg hL, abs_of_nonneg hw, add_comm,
    add_left_comm, add_assoc]

theorem w046503 (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    w844658 (fun v : v929462 E => w420562 E j L v) ≤ y * v489123 j := by
  refine (w451163 _ ![(0 : v297605), !₂[y * v489123 j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, w573381⟩
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · simp [v929462] at w573381
    · refine segment_subset_convexHull ?_ ?_ (w073768 (hE _ a.2) (hy _ a.2) _)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [w646768, w844424]
  simp [v577448, Real.sqrt_sq (mul_nonneg hy0 (w837667 j))]

omit hE

def w683969 (φ : w315049 (w992292 E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (w992292 E), .inl false ∈ S → φ.g S = w844658 fun v : S => w420562 E j L v

namespace w683969
variable {j} {φ : w315049 (w992292 E)} (h : w683969 φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ}
  (he : w057328 E n e) (hL : 0 < L)
include h he hL

theorem w465365 (k : Fin (n + 1)) : L + e k * v489123 j / 2 ≤ φ.g (w841928 E (e k)) ∧
    φ.g (w841928 E (e k)) ≤ L + e k * v489123 j / 2 + (e (Fin.last n) * v489123 j) ^ 2 / (4 * L) := by
  rw [h _ (w072629 _), w082551 he.v585129 j hL.le (he.w354943 k)]
  have h1 : L ≤ √(L ^ 2 + (e k * v489123 j) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := (w172147 (x := e k * v489123 j) hL).2
  have h3 : (e k * v489123 j) ^ 2 / (2 * L) / 2 ≤ (e (Fin.last n) * v489123 j) ^ 2 / (4 * L) := by
    rw [div_div, show 2 * L * 2 = 4 * L by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (he.v479103 k) (w837667 j))
      (mul_le_mul_of_nonneg_right (he.mono.monotone (Fin.le_last k)) (w837667 j)) 2) (by linarith)
  constructor <;> linarith

theorem w838554 : φ.g (w076362 E) = L := by
  rw [w114273.w838554 he.v585129, h _ (w072629 _), w082551 he.v585129 j hL.le (.inl rfl),
    zero_mul, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL.le]
  ring

theorem w522996 : φ.g univ ≤ L + e (Fin.last n) * v489123 j := by
  have hX := mul_nonneg (he.v479103 (Fin.last n)) (w837667 j)
  rw [w114273.v824745 he.v029146, h _ (w072629 _),
    w082551 he.v585129 j hL.le (he.w354943 _)]
  have : √(L ^ 2 + (e (Fin.last n) * v489123 j) ^ 2) ≤ L + e (Fin.last n) * v489123 j :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

omit hL in
theorem w648878 : φ.g (v929462 E) ≤ e (Fin.last n) * v489123 j := by
  rw [h _ w379041]
  exact w046503 he.v585129 j (he.v479103 _) he.v029146

end w683969
end w357961.v174784.w114273
