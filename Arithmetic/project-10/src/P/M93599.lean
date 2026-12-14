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

theorem w481693 (hE : ∀ a ∈ E, 0 < a) : ∃ n e, w057328 E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace w057328
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : w057328 E n e)
include h

theorem v688826 {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem v479103 (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem v585129 (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.v688826 ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem v029146 (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.v688826 ha
  exact h.mono.monotone (Fin.le_last _)

theorem w354943 (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem w953085 : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end w057328

open Classical in
def w841928 (E : Finset ℝ) (y : ℝ) : Finset (w992292 E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem w072629 {y : ℝ} (b : Bool) : .inl b ∈ w841928 E y := by simp [w841928]

theorem w618652 {y : ℝ} {a : E} : .inr a ∈ w841928 E y ↔ (a : ℝ) ≤ y := by
  simp only [w841928, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem w838554 (hE : ∀ a ∈ E, 0 < a) : w076362 E = w841928 E 0 := by
  ext (b | a)
  · cases b <;> simp [w076362, w072629]
  · simp [w076362, w618652, hE a a.2]

theorem v824745 {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = w841928 E y := by
  ext (b | a)
  · simp [w072629]
  · simp [w618652, hy a a.2]

theorem w837667 (j : ℕ) : 0 ≤ v489123 j := Real.sqrt_nonneg _

private theorem w073768 {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : v297605) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem v577448 (a b c d : ℝ) : dist (!₂[a, b] : v297605) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem w844424 : (0 : v297605) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem w082551 (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    w844658 (fun v : w841928 E y => w420562 E j L v) = (L + y * v489123 j + √(L ^ 2 + (y * v489123 j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * v489123 j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (w837667 j)
  have h1 : w844658 (fun v : w841928 E y => w420562 E j L v) = w844658 ![0, !₂[0, L], !₂[y * v489123 j, 0]] := by
    refine le_antisymm (w451163 _ _ ?_) (w451163 _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, w573381⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (w073768 (hE a a.2) (w618652.1 w573381) _)
    · fin_cases v
      · exact ⟨⟨_, w072629 false⟩, rfl⟩
      · exact ⟨⟨_, w072629 true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, w072629 false⟩, by simpa [w420562] using w844424⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, w618652.2 le_rfl⟩, rfl⟩
  rw [h1, w078744, w844424, v577448, v577448, v577448]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem w046503 (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    w844658 (fun v : v929462 E => w420562 E j L v) ≤ y * v489123 j := by
  refine (w451163 _ ![0, !₂[y * v489123 j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, w573381⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [v929462] at w573381
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (w073768 (hE a a.2) (hy a a.2) _)
  · rw [w646768, w844424, v577448]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (w837667 j))

omit hE

def w683969 (φ : w315049 (w992292 E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (w992292 E), .inl false ∈ S → φ.g S = w844658 fun v : S => w420562 E j L v

namespace w683969
variable {j} {φ : w315049 (w992292 E)} (h : w683969 φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : w057328 E n e) (hL : 0 < L)
include h he hL

theorem w465365 (k : Fin (n + 1)) : L + e k * v489123 j / 2 ≤ φ.g (w841928 E (e k)) ∧
    φ.g (w841928 E (e k)) ≤ L + e k * v489123 j / 2 + (e (Fin.last n) * v489123 j) ^ 2 / (4 * L) := by
  rw [h _ (w072629 _), w082551 he.v585129 j hL.le (he.w354943 k)]
  have h1 : L ≤ √(L ^ 2 + (e k * v489123 j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * v489123 j)])
  have h2 := (w172147 (x := e k * v489123 j) hL).2
  have h3 : (e k * v489123 j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * v489123 j) ^ 2 / (2 * L) := by
    have := he.v479103 k
    have := w837667 j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * v489123 j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * v489123 j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem w838554 : φ.g (w076362 E) = L := by
  rw [w114273.w838554 he.v585129, h _ (w072629 _), w082551 he.v585129 j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem w522996 : φ.g univ ≤ L + e (Fin.last n) * v489123 j := by
  rw [v824745 he.v029146, h _ (w072629 _), w082551 he.v585129 j hL.le (he.w354943 _)]
  have h0 := mul_nonneg (he.v479103 (Fin.last n)) (w837667 j)
  have : √(L ^ 2 + (e (Fin.last n) * v489123 j) ^ 2) ≤ L + e (Fin.last n) * v489123 j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem w648878 : φ.g (v929462 E) ≤ e (Fin.last n) * v489123 j :=
  (h _ w379041).trans_le (w046503 he.v585129 j (he.v479103 _) he.v029146)

end w683969
end w357961.v174784.w114273
