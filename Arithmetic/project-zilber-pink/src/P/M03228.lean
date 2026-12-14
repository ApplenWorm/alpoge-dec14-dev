module

public import P.M14040
import P.M73340
import P.M88122

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w339979 w032032 IsRat w953472 w280452 w318072)
export _root_.w357961.w080701 (w555958 w734484 w396236 v040221 w586893 w194888)
export _root_.w357961.w080701 (w570184)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.IsRat
export _root_.w357961.w080701.IsRat (w219048)
end w357961.w534253.w357961.w080701.IsRat
namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (w109547)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.Lift
open _root_.w357961 _root_.w357961.w080701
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
variable {hc : Function.Injective fun i => ((w074350 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ}
  {h : ∀ v, w904492.w327685 (z v) ρ}
theorem w968588 : (w257329 hc z ρ h).w492462 = 3 * ρ := by
  simp [w904492.v999155.w492462, w257329]
def w211627 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(w074350 v : ℤ); 0, 1]
theorem w000117 (v : Fin 3) : (w257329 hc z ρ h).g v = w837720 K (w211627 v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [w257329, w211627, w555958, w837720]
theorem w526974 (v : Fin 3) : v232916 (w211627 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [w211627, w074350]
theorem w388938 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]
theorem w612575 (w911673 : ∀ v, ((6 - w074350 v : ℤ) : K) ≠ 0) :
    (w257329 hc z ρ h).w932892 (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨w388938, fun v => by simpa [w904492.v999155.v957874, w257329, w555958, sub_eq_add_neg] using w911673 v⟩
theorem w165265 {y : M.F} (h : w904492.w327685 y ρ) : w032032 y ρ := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have lt : (ρ : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h.1 a, ← h.2.2]
  exact y.anti (by exact_mod_cast lt)
theorem w951273 [Infinite K] (hM : M.v296260 = 1) {p : K × K} (hp : p ≠ 0) :
    w225675 ((w257329 hc z ρ h).v565840.v892529 p) ≤ ∑ v, w225675 (z v) := by
  have w472858 : w904492.w327685 (0 : M.F) 0 :=
    ⟨fun a => by simp [w560912.w767154, Int.ceil_le], by simp [w560912.w767154],
      by simp [w560912.w767154]⟩
  let D₀ : w904492.v999155 M 3 := { w257329 hc z ρ h with
    z := fun _ => 0, R := fun _ => 0, int := fun _ => w472858 }
  obtain ⟨e, top, bot⟩ : w904492.w327685 (D₀.v565840.v892529 p) 0 := by
    simpa [w904492.v999155.w492462, D₀] using D₀.w093978 hp
  simp only [Nat.cast_zero, neg_zero, zero_add] at top bot
  have zero : D₀.v565840.v892529 p = 0 := w560912.ext <| funext fun a => by
    rw [w560912.w767154]
    split_ifs with ha
    · exact top_le_iff.1 (top ▸ (D₀.v565840.v892529 p).anti ha)
    · have : (0 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast not_le.1 ha)
      rw [e a]
      have one : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ ⌈a⌉ by omega)
      exact le_bot_iff.1 (bot ▸ (D₀.v565840.v892529 p).anti one)
  have w994276 := w904492.w477901 (w257329 hc z ρ h) D₀ rfl p hp
  rw [zero] at w994276
  simpa [w225675, D₀, w257329] using w994276
end Data
theorem w979750 {L : Type*} [w694147 L] (hL : v296260 L = 1) (x : w560912 L) :
    dist x.w219048 x = |x.v463997| := by
  have sq := w560912.w633724 hL x.w219048 x
  rw [w560912.w549154 hL, dist_self, w560912.w432460 hL] at sq
  rw [← Real.sqrt_sq dist_nonneg, sq]
  simp [Real.sqrt_sq_eq_abs]
variable {A : v746865} {d : v622112 A} {C : ℝ} {C₀ : ℕ}
theorem w767305 (P) (y : A.M.F) : A.w420401 P y.w219048 = (A.w420401 P y).w219048 := by
  rw [w560912.w219048, w560912.w219048, (w194888 P y).1]; rfl
theorem w525623 : Function.Injective fun i => ((w074350 i : ℤ) : ℚ) := by
  intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [w074350] at e
theorem w014154 (v : Fin 3) : ((6 - w074350 v : ℤ) : ℚ) ≠ 0 := by
  fin_cases v <;> norm_num [w074350]
theorem w523122 (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) :
    ((6 - w074350 v : ℤ) : w637941 P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff (w637941 P) P.1]
  have pos : (0 : ℤ) < 6 - w074350 v := by fin_cases v <;> simp [w074350]
  exact fun d => by have := Int.le_of_dvd pos d; omega
def w524787 (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, w904492.w327685 (z v) ρ) (fin : ∀ v, A.w152852 (z v)) :
    v746865.w494126 A 3 :=
  ⟨w257329 w525623 z ρ h, w211627, w000117, fun v => by simp [w211627], fin, 3, w526974⟩
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, w904492.w327685 (z v) ρ) (fin : ∀ v, A.w152852 (z v))
theorem w724315 : (w524787 z ρ h fin).w492462 = 3 * ρ := w968588 (hc := w525623)
theorem w720511 : (w524787 z ρ h fin).w932892 (v385319 (6, 1)) := w612575 (hc := w525623) w014154
theorem w978658 : w032032 ((w524787 z ρ h fin).v892529 (v385319 (6, 1))) (3 * ρ : ℕ) ∧
    ((w524787 z ρ h fin).v892529 (v385319 (6, 1))).v463997 = ∑ v, (z v).v463997 ∧
    w225675 ((w524787 z ρ h fin).v892529 (v385319 (6, 1))) ≤ ∑ v, w225675 (z v) := by
  have off := w720511 h fin
  rw [← (w524787 z ρ h fin).w775319 off]
  have range := w165265 ((w524787 z ρ h fin).w093978 off.1)
  rw [w724315] at range
  exact ⟨range, (w524787 z ρ h fin).w818702 off.1, w951273 (hc := w525623) A.mass off.1⟩
end Exact
theorem w840692 (hA : w339979 d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, w904492.w327685 (z v) ρ)
    (fin : ∀ v, A.w152852 (z v)) {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((w524787 z ρ h fin).v892529 (v385319 (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have law := hA.w688688 (w524787 z ρ h fin) (6, 1) isCoprime_one_right (w720511 h fin)
  have H : ((w524787 z ρ h fin).H : ℝ) = 3 := by simp [w524787]
  rw [H, w724315, show ht (6, 1) = Real.log 6 by simp [ht]] at law
  push_cast at law hr
  have w568345 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
  have lx := Real.log_le_self (show (0 : ℝ) ≤ 2 * 3 * (3 * ρ) by positivity)
  have sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * ρ) hr 2
  have w080042 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have t1 : (3 * ρ : ℝ) ^ 2 * Real.log 6 ≤ 6 * r ^ 3 := by
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)]
  have t2 : (3 * ρ : ℝ) ^ 2 * Real.log (2 * 3 * (3 * ρ)) ≤ 6 * r ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left lx (sq_nonneg (3 * ρ : ℝ))]
  have w823203 := mul_le_mul_of_nonneg_left t2 hA.nonneg
  have w846178 : ∑ v, d.D ((w524787 z ρ h fin).z v) = ∑ v, d.D (z v) := rfl
  linarith
private theorem w022842 (P : Nat.Primes) (hP : 7 ≤ P.1) :
    Function.Injective fun i => ((w074350 i : ℤ) : w637941 P) := fun i j e => by
  have d : ((w074350 i - w074350 j : ℤ) : w637941 P) = 0 := by rw [Int.cast_sub, sub_eq_zero]; exact e
  rw [CharP.intCast_eq_zero_iff (w637941 P) P.1] at d
  have b : ∀ i, w074350 i ≤ 3 := by decide
  have := Int.eq_zero_of_abs_lt_dvd d (by have := b i; have := b j; rw [abs_lt]; omega)
  exact (by decide : Function.Injective w074350) (by omega)
theorem w921144 (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ}
    (h : ∀ v, w904492.w327685 (z v) ρ) (fin : ∀ v, A.w152852 (z v)) :
    ∃ E' : w904492.v999155 (A.res P).M 3, (w524787 z ρ h fin).w540751 P E' ∧
      E'.w932892 ((6 : ℤ), (1 : ℤ)) ∧ E'.v892529 ((6 : ℤ), (1 : ℤ)) =
        w512847 (K := AlgebraicClosure (ZMod P)) P (fun v => (w074350 v : ℤ))
          (fun v => A.w420401 P (z v)) 6 := by
  have : Fact P.1.Prime := ⟨P.2⟩
  have hc := w022842 P hP
  have int : ∀ v, w904492.w327685 (A.w420401 P (z v)) ρ := fun v =>
    have r := (w570184 P (δ := 0)).1 (w165265 (h v))
    ⟨fun a => congrArg (A.red P) ((h v).1 a), r.1, r.2 _ (by linarith)⟩
  have off := w612575 (hc := hc) (z := fun v => A.w420401 P (z v)) (h := int) (w523122 P hP)
  refine ⟨w257329 hc _ ρ int, ⟨w000117, fun v => rfl, rfl⟩, off, ?_⟩
  rw [← w904492.v999155.w775319 _ off, Int.cast_one]
  exact (w994040 P hc (A.res P).mass (w257329 hc _ ρ int) (fun v => rfl) 6).symm
theorem w819090 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [w163605 7] with s w513829 p
  exact_mod_cast (w513829.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1) : (7 : ℝ) ≤ p.1.1)
theorem w410713 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ w225675 w ≤ ∑ v, w225675 (y v) + 6 ∧
      w953472 (s.w109547 c) fun p : w353565 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.w420401 p.1 w) (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (w074350 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.w420401 p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * c + 1, ?_⟩
  filter_upwards [w396236 hA h₀ (c + 1), w819090 h₀, w194841 ((6 + 6 * C) * 12 ^ 3 + 100),
    w163605 2, w705811] with s fib w023496 hl w513829 ⟨_, _, _, anti⟩ y R D hy hR hD
  have C0 := hA.nonneg
  have L1 : 100 ≤ s.lam := by nlinarith
  have w859874 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have w669257 : 0 ≤ R := (hy 0).range.v827238 (w280452 A)
  have w101655 : R + 2 * 1 ≤ ((⌈R⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil R]
  have w487391 : ((⌈R⌉₊ + 2 : ℕ) : ℝ) ≤ R + 3 := by push_cast; linarith [Nat.ceil_lt_add_one w669257]
  generalize ⌈R⌉₊ + 2 = ρ at w101655 w487391
  choose z w001209 w646542 w094225 nz w524136 using fun v => (hy v).v189190 hA one_pos w101655
  have int : ∀ v, w904492.w327685 (z v) ρ := fun v =>
    ⟨fun a => by simpa using (w646542 v).1 a, (w646542 v).2.1, (w646542 v).2.2 _ (by linarith)⟩
  obtain ⟨w370625, mean, w117493⟩ := w978658 int w001209
  set F := (w524787 z ρ int w001209).v892529 (v385319 (6, 1)) with hF
  have w190646 : |F.v463997| ≤ 6 := by
    rw [mean, Fin.sum_univ_three]
    linarith [abs_add_three (z 0).v463997 (z 1).v463997 (z 2).v463997, w524136 0, w524136 1, w524136 2]
  have w846338 : ∀ v, w225675 (z v) ≤ w225675 (y v) + 2 := fun v => by
    unfold w225675; linarith [nz v, dist_triangle (z v) (y v) 0]
  have w657335 := w840692 hA int w001209 (r := 12 * s.lam ^ c) (by linarith) (by push_cast; linarith)
  have w641148 : (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 ≤ s.lam ^ (3 * c + 1) :=
    calc (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 = (6 + 6 * C) * 12 ^ 3 * s.lam ^ (3 * c) := by ring
      _ ≤ s.lam * s.lam ^ (3 * c) := by gcongr; linarith
      _ = s.lam ^ (3 * c + 1) := by ring
  have up : 100 * s.lam ^ c ≤ s.lam ^ (c + 1) := by rw [pow_succ]; nlinarith
  have H : ((w524787 z ρ int w001209).H : ℝ) = 3 := by simp [w524787]
  have w072617 := fib (w524787 z ρ int w001209) (by rw [w724315]; push_cast; linarith)
    (by rw [H, w724315]; push_cast
        linarith [Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * 3 * (3 * ρ))])
    (show ∑ v, d.D (z v) ≤ s.J ^ 4 by
      rw [Fin.sum_univ_three]; nlinarith [w094225 0, w094225 1, w094225 2, pow_le_pow_left₀ (by norm_num) w513829 3])
  refine ⟨F.w219048, (IsRat.w219048 hA (v746865.w893040 _ w001209 _) w370625).mono (by rw [← hF]; push_cast; linarith)
    (by rw [Fin.sum_univ_three] at w657335; linarith [w094225 0, w094225 1, w094225 2]), ?_,
    w072617.mono (anti (Nat.le_succ c)) fun p hp yb => ?_⟩
  · rw [Fin.sum_univ_three] at w117493 ⊢
    linarith [w846338 0, w846338 1, w846338 2, w560912.w257955 (w280452 A) F]
  have : Fact p.1.1.Prime := ⟨p.1.2⟩
  obtain ⟨E', red, off, eq⟩ := w921144 p.1 (w023496 p) int w001209
  have w305471 : dist (A.w420401 p.1 F) (E'.v892529 ((6 : ℤ), (1 : ℤ))) ≤ s.w109547 (c + 1) := hp E' red (6, 1) off
  have w994276 := w511303 p.1 (w022842 p.1 (w023496 p)) (fun v => A.w420401 p.1 (z v)) yb 6
  have w684624 := w979750 (show v296260 ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
    (A.w420401 p.1 F)
  rw [(w194888 p.1 F).1] at w684624
  rw [eq] at w305471
  have w881442 : ∀ v, dist (A.w420401 p.1 (z v)) (yb v) ≤ dist (A.w420401 p.1 (y v)) (yb v) + 2 := fun v => by
    linarith [dist_triangle (A.w420401 p.1 (z v)) (A.w420401 p.1 (y v)) (yb v), w586893 p.1 (z v) (y v),
      nz v]
  have ti1 : s.w109547 (c + 1) ≤ 1 := (anti (Nat.zero_le _)).trans (by simp [Sc.w109547])
  rw [w767305, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at w994276
  linarith [dist_triangle4 (A.w420401 p.1 F).w219048 (A.w420401 p.1 F) (w512847 (K := AlgebraicClosure (ZMod p.1))
    p.1 (fun v => (w074350 v : ℤ)) (fun v => A.w420401 p.1 (z v)) 6)
    (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (w074350 v : ℤ)) yb 6), w881442 0, w881442 1, w881442 2]
end w357961.w534253.w357961.w080701.Lift
