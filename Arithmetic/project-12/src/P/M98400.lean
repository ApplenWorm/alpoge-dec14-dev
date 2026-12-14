module

public import P.M37473
import P.M73340
import P.M88122

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.Lift
open w903466

section Data
variable {K : Type} [Field K] {M : w322504.{0} K}

def w257329 (hc : Function.Injective fun i => ((w074350 i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, w904492.w327685 (z v) ρ) : w904492.v999155 M 3 where
  g v := w904492.w004295 (((w074350 v : ℤ) : K) : OnePoint K)
  det _ := w734484 _
  w560302 := w318072 hc
  z := z
  R _ := ρ
  int := h

variable {hc : Function.Injective fun i => ((w074350 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, w904492.w327685 (z v) ρ}
theorem w968588 : (w257329 hc z ρ h).w492462 = 3 * ρ := by simp [w904492.v999155.w492462, w257329]
def w211627 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(w074350 v : ℤ); 0, 1]
theorem w000117 (v : Fin 3) : (w257329 hc z ρ h).g v = w837720 K (w211627 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w257329, w555958, w211627]
theorem w526974 (v : Fin 3) : v232916 (w211627 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [w211627, w074350]
theorem w388938 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem w612575 (w911673 : ∀ v, ((6 - w074350 v : ℤ) : K) ≠ 0) : (w257329 hc z ρ h).w932892 (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨w388938, fun v => by simpa [w904492.v999155.v957874, w257329, w555958, sub_eq_add_neg] using w911673 v⟩
theorem w165265 {y : M.F} (h : w904492.w327685 y ρ) : w032032 y ρ := (w438137.2 h).2

theorem w951273 [Infinite K] (hM : M.v296260 = 1) {p : K × K} (hp : p ≠ 0) :
    w225675 ((w257329 hc z ρ h).v565840.v892529 p) ≤ ∑ v, w225675 (z v) := by
  let D₀ := w257329 hc (fun _ => (0 : M.F)) 0 fun _ => w904492.w327685.v665726
  have zero : w225675 (D₀.v565840.v892529 p) ≤ 0 := by
    have := ((w165265 (D₀.w093978 hp)).w847700 hM).1
    rwa [w968588, mul_zero, Nat.cast_zero] at this
  have h4 := w904492.w477901 (w257329 hc z ρ h) D₀ rfl p hp
  rwa [w196176.1 (zero.antisymm (w603083 _))] at h4
end Data

theorem w979750 {L : Type*} [w694147 L] (hL : v296260 L = 1) (x : w560912 L) : dist x.w219048 x = |x.v463997| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), w560912.w633724 hL, w560912.w549154 hL, w560912.w432460 hL, sq_abs]
  simp

variable {A : v746865} {d : v622112 A} {C : ℝ} {C₀ : ℕ}

theorem w767305 (P) (y : A.M.F) : A.w420401 P y.w219048 = (A.w420401 P y).w219048 := by
  rw [w560912.w219048, w560912.w219048, v746865.w997375, v746865.w194888]

theorem w525623 : Function.Injective fun i => ((w074350 i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [w074350]
theorem w014154 (v : Fin 3) : ((6 - w074350 v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [w074350]
theorem w523122 (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - w074350 v : ℤ) : w637941 P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [w074350] <;> omega

def w524787 (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, w904492.w327685 (z v) ρ) (fin : ∀ v, A.w152852 (z v)) : v746865.w494126 A 3 :=
  ⟨w257329 w525623 z ρ h, w211627, w000117, fun v => by simp [w211627], fin, 3, w526974⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, w904492.w327685 (z v) ρ) (fin : ∀ v, A.w152852 (z v))
theorem w724315 : (w524787 z ρ h fin).w492462 = 3 * ρ := w968588 (hc := w525623)
theorem w720511 : (w524787 z ρ h fin).w932892 (v385319 (6, 1)) := w612575 (hc := w525623) w014154
theorem w978658 : w032032 ((w524787 z ρ h fin).v892529 (v385319 (6, 1))) (3 * ρ : ℕ) ∧
    ((w524787 z ρ h fin).v892529 (v385319 (6, 1))).v463997 = ∑ v, (z v).v463997 ∧
    w225675 ((w524787 z ρ h fin).v892529 (v385319 (6, 1))) ≤ ∑ v, w225675 (z v) := by
  have off := w720511 h fin
  rw [← w904492.v999155.w775319 _ off, ← w724315 h fin]
  exact ⟨w165265 (w904492.v999155.w093978 _ off.1), w904492.v999155.w818702 _ off.1,
    w951273 (hc := w525623) A.mass off.1⟩
end Exact

theorem w840692 (hA : w339979 d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, w904492.w327685 (z v) ρ) (fin : ∀ v, A.w152852 (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((w524787 z ρ h fin).v892529 (v385319 (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have w042989 := hA.w688688 (w524787 z ρ h fin) (6, 1) isCoprime_one_right (w720511 h fin)
  have hC := hA.nonneg
  have w046116 : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [w724315] at w042989
  refine w042989.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left w046116 (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem w921144 (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, w904492.w327685 (z v) ρ)
    (fin : ∀ v, A.w152852 (z v)) : ∃ E' : w904492.v999155 (A.res P).M 3, (w524787 z ρ h fin).w540751 P E' ∧
      E'.w932892 ((6 : ℤ), (1 : ℤ)) ∧ E'.v892529 ((6 : ℤ), (1 : ℤ)) =
        w512847 (K := AlgebraicClosure (ZMod P)) P (fun v => (w074350 v : ℤ)) (fun v => A.w420401 P (z v)) 6 := by
  let E' := w257329 (w085346 hP) (fun v => A.w420401 P (z v)) ρ fun v => v746865.w267651 P (h v)
  have off : E'.w932892 ((6 : ℤ), (1 : ℤ)) := w612575 (w523122 P hP)
  refine ⟨E', ⟨w000117, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.w775319 off, Int.cast_one]
  exact (w994040 P (w085346 hP) (A.res P).mass E' (fun _ => rfl) 6).symm

theorem w819090 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [w163605 7] with s w513829 p
  exact_mod_cast (w513829.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1

theorem w410713 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ w225675 w ≤ ∑ v, w225675 (y v) + 6 ∧
      w953472 (s.w109547 c) fun p : w353565 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.w420401 p.1 w) (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (w074350 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.w420401 p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [w396236 hA h₀ (c + 2), w819090 h₀, w194841 18, w194841 (6 + 6 * C), w163605 3, w705811]
    with s fib w023496 hl w448414 w513829 ⟨_, _, _, anti⟩ y R D hy hR hD
  have w669257 : 0 ≤ R := (w603083 _).trans ((hy 0).range.w847700 A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have w964825 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one w669257]
  choose z fin w484530 ht w305471 mean using fun v => (hy v).v189190 hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, w904492.w327685 (z v) ρ := fun v => w438137.1 (w484530 v)
  obtain ⟨range, w263706, w463197⟩ := w978658 int fin
  have w492462 := w724315 int fin
  have w008486 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have w830506 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have w021880 := w840692 hA int fin (one_le_pow₀ (by linarith)) w008486
  set E := w524787 z ρ int fin
  have w850081 : |(E.v892529 (v385319 (6, 1))).v463997| ≤ 6 := by
    rw [w263706]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.w219048 hA (v746865.w893040 E.tov999155 fin (v385319 (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (w021880.trans (add_le_add w830506 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (w560912.w257955 (L := A.M.Sub Unit) A.mass _).trans (w463197.trans ?_)
    have : ∀ v, w225675 (z v) ≤ w225675 (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, w305471 v, show w225675 (z v) = dist (z v) 0 from rfl,
        show w225675 (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have w300822 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.w492462) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [w492462, show E.H = 3 from rfl]
      push_cast at w008486 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := w830506.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) w513829 3])
    refine (fib E (by rw [w492462]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, w566051, e⟩ := w921144 p.1 (w023496 p) int fin
    have h₁ : dist (A.w420401 p.1 (E.v892529 (v385319 (6, 1))).w219048) (A.w420401 p.1 (E.v892529 (v385319 (6, 1)))) ≤ 6 :=
      (w586893 _ _ _).trans ((w979750 (L := A.M.Sub Unit) A.mass _).trans_le w850081)
    have h₂ := (hp E' red (6, 1) w566051).trans (anti (Nat.zero_le _))
    have h₃ := w511303 p.1 (w085346 (w023496 p)) (fun v => A.w420401 p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.w420401 p.1 (z v)) (yb v) ≤ 2 + dist (A.w420401 p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.w420401 p.1 (y v)) _).trans (by linarith [w586893 p.1 (z v) (y v), w305471 v])
    rw [e, Sc.w109547, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]

end w357961.w080701.Lift
