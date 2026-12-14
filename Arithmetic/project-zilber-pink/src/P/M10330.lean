module

public import P.M53389
public import P.M26220

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

variable {A : v746865} {d : v622112 A}


private theorem w420380 {K : Type} [Field K] (s : OnePoint K) : w904492.v749107 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [w904492.v749107]
  | coe a => simp [w904492.v749107]

theorem w228954 {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (w904492.v749107 s).1 * (w904492.v749107 t).2 - (w904492.v749107 s).2 * (w904492.v749107 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [w904492.v749107]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [w904492.v749107]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [w904492.v749107, sub_eq_zero] using hab

theorem w936940 {k : ℕ} (E : v746865.w494126 A k) (P : Nat.Primes) (nd : Fin k → OnePoint (w637941 P))
    (hnd : Function.Injective nd) (w908846 : ∀ v, w377981 (E.w858857 v) (w904492.v749107 (nd v)) = 0) :
    Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.w858857 v 0 0 * E.w858857 w 0 1 - E.w858857 v 0 1 * E.w858857 w 0 0 := by
  intro v w hvw hdvd
  have hc : ((E.w858857 v 0 0 * E.w858857 w 0 1 - E.w858857 v 0 1 * E.w858857 w 0 0 : ℤ) : w637941 P) = 0 :=
    (CharP.intCast_eq_zero_iff (w637941 P) (P : ℕ) _).mpr hdvd
  push_cast at hc
  have w557112 : ((E.w858857 v).det : w637941 P) = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two] at w557112
  push_cast at w557112
  have hx := w908846 v
  have hy := w908846 w
  simp only [w377981] at hx hy
  set a0 : w637941 P := (E.w858857 v 0 0 : w637941 P)
  set a1 : w637941 P := (E.w858857 v 0 1 : w637941 P)
  set w277002 : w637941 P := (E.w858857 w 0 0 : w637941 P)
  set w747348 : w637941 P := (E.w858857 w 0 1 : w637941 P)
  set x := w904492.v749107 (nd v)
  set y := w904492.v749107 (nd w)
  have hb : w277002 ≠ 0 ∨ w747348 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have w959680 : ((E.w858857 w).det : w637941 P) = 1 := by rw [E.one w]; simp
    rw [Matrix.det_fin_two] at w959680
    push_cast at w959680
    have : (E.w858857 w 0 0 : w637941 P) = 0 := hcon.1
    have : (E.w858857 w 0 1 : w637941 P) = 0 := hcon.2
    simp_all
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : w277002 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : w747348 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := w228954 (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have w350689 : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, w350689] at w557112
  simp at w557112

def w250505 {k : ℕ} (d : v622112 A) (E : v746865.w494126 A k) : ℝ :=
  2 * E.w492462 * (∑ v, d.D (E.z v) + 2000 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462))

open Classical in
theorem w232938 (hA : d.w339979 2000) (ω : v052466) {k : ℕ} (E : v746865.w494126 A k) :
    (∀ (P : Nat.Primes) (nd : Fin k → OnePoint (w637941 P)), Function.Injective nd →
      (∀ v, w377981 (E.w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ (z : OnePoint (w637941 P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.w420401 P (E.z v)) → ∀ (s : OnePoint (w637941 P)) (p : ℚ × ℚ), p ≠ 0 →
        w225675 ((E.h A.mass).v892529 p) ^ 2 ≤ w225675 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.w953472 (2 * w250505 d E / ω.Λ) fun P => ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
      (∀ v, w377981 (E.w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ (z : OnePoint (w637941 P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.w420401 P (E.z v)) → ∀ (s : OnePoint (w637941 P)) (p : ℚ × ℚ), p ≠ 0 →
        w225675 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ w225675 ((E.h A.mass).v892529 p) ^ 2 + 1 := by
  obtain ⟨w336717, w182489, hsum, w418967⟩ := hA.goodReduction E
  have key : ∀ (P : Nat.Primes) (nd : Fin k → OnePoint (w637941 P)), Function.Injective nd →
      (∀ v, w377981 (E.w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ (z : OnePoint (w637941 P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.w420401 P (E.z v)) → ∀ (s : OnePoint (w637941 P)) (p : ℚ × ℚ), p ≠ 0 →
        w225675 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 = w225675 ((E.h A.mass).v892529 p) ^ 2 + 2 * w336717 P := by
    intro P nd hnd w908846 z hz s p hp
    obtain ⟨E', w745764⟩ := E.w492455 P (w936940 E P nd hnd w908846)
    have h1 : w926984 (P : ℕ) (Finset.univ.image nd) z s = E'.v565840.v892529 (w904492.v749107 s) := by
      refine w986345 (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := w908846 v
        simp only [w377981] at this
        simp only [w904492.v999155.v957874, w745764.1 v, w837720, Matrix.map_apply]
        exact this
      · intro v; rw [w745764.2.1 v, hz v]
    rw [h1]
    exact (w418967 P E' w745764).1 p (w904492.v749107 s) hp (w420380 s)
  refine ⟨fun P nd hnd w908846 z hz s p hp => ?_, ?_⟩
  · rw [key P nd hnd w908846 z hz s p hp]
    linarith [w182489 P]
  · unfold v052466.w953472
    set F := ω.S.filter fun P => ¬ ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
      (∀ v, w377981 (E.w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ (z : OnePoint (w637941 P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.w420401 P (E.z v)) → ∀ (s : OnePoint (w637941 P)) (p : ℚ × ℚ), p ≠ 0 →
        w225675 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ w225675 ((E.h A.mass).v892529 p) ^ 2 + 1 with hF
    have w619423 : ∀ P ∈ F, 1 < 2 * w336717 P := by
      intro P hP
      rw [hF, Finset.mem_filter] at hP
      by_contra hle
      push_neg at hle
      apply hP.2
      intro nd hnd w908846 z hz s p hp
      rw [key P nd hnd w908846 z hz s p hp]
      linarith
    have hΛ := ω.w077387
    calc ∑ P ∈ F, ω.w P ≤ ∑ P ∈ F, 2 * w336717 P * Real.log P / ω.Λ := by
          apply Finset.sum_le_sum
          intro P hP
          have hS : P ∈ ω.S := (Finset.mem_filter.mp (hF ▸ hP)).1
          have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
          calc ω.w P ≤ Real.log P / ω.Λ := ω.w719171 P hS
            _ ≤ 2 * w336717 P * Real.log P / ω.Λ := by
              apply div_le_div_of_nonneg_right _ hΛ.le
              nlinarith [w619423 P hP]
      _ = 2 * (∑ P ∈ F, w336717 P * Real.log P) / ω.Λ := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro P _; ring
      _ ≤ 2 * w250505 d E / ω.Λ := by
          apply div_le_div_of_nonneg_right _ hΛ.le
          have := hsum F
          unfold w250505
          linarith


end w883580
