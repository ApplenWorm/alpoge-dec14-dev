module

public import P.M53389
import P.M38030
public import P.M42384
public import P.M26220
import P.M67128
public import P.M10057
public import P.M30227
import P.M51302
import P.M03228
import P.M05780
import P.M88122

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

private theorem w968767 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 4) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have w966046 : 0 < X := by linarith
  have h5 : (300 : ℝ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have w888333 : 0 ≤ X ^ 5 := by positivity
  have key : 1280000 * X ^ 5 ≤ Λ := by
    have e : X ^ 10 = X ^ 5 * X ^ 5 := by ring
    nlinarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 4 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 4 * (64 * X) = 1280000 * X ^ 5 := by ring
  linarith

private theorem w131850 {X k r b L : ℝ} (hX : 1 ≤ X) (hk : 0 ≤ k) (hr : 0 ≤ r) (w370123 : k * r ≤ X) (hb : b ≤ X)
    (hL : L ≤ X) : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) ≤ 20000 * X ^ 4 := by
  have ha0 : 0 ≤ k * r := mul_nonneg hk hr
  have hsq : (k * r) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ ha0 w370123 2
  have h1 : (k * r) ^ 2 * L ≤ X ^ 2 * X := by
    calc (k * r) ^ 2 * L ≤ (k * r) ^ 2 * X := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
      _ ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hsq (by linarith)
  have h2 : b + 2000 * (k * r) ^ 2 * L ≤ X + 2000 * X ^ 3 := by nlinarith
  have hY : 0 ≤ X + 2000 * X ^ 3 := by positivity
  have h3 : 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * X * (X + 2000 * X ^ 3) := by
    calc 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * (k * r) * (X + 2000 * X ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * X * (X + 2000 * X ^ 3) := mul_le_mul_of_nonneg_right (by linarith) hY
  have h4 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have e : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) = 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) := by ring
  rw [e]
  nlinarith

private theorem w415417 {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

private theorem w336364 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

set_option maxHeartbeats 800000 in
theorem w449256 (w : w178017) {ω : v052466} {n : ℕ} {T w139207 w838590 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (hb : ∀ α, w849085 n (b α)) (w015969 : 1 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590) (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    {k : ℕ} (hk : 3 ≤ k) (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      μ ≤ w139207 ∧ 2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (hV : ∀ α, Loc (V α))
    (w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (c : Fin k → ℤ) (hc : Function.Injective c) (u : ℤ) (hu : ∀ v, c v ≠ u)
    (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) (w225177 : Real.log (1 + |(u : ℝ)|) ≤ T)
    (w968356 : ω.w953472 ε fun P => Function.Injective (fun v => (c v : ZMod P)) ∧ ∀ v, (c v : ZMod P) ≠ u)
    (D : w904492.v999155 w.A.M k) (hg : ∀ v, D.g v = w320320 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.A.w152852 (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : w131897 → ℤ} {τ₀ τ' w535294 : ℝ} (w846249 : Loc V₀)
    (w036344 : v780494 (fun ω => V₀ ω ≠ V none ω + u * V (some (.inr j)) ω) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.A.M.F} (hx₀ : x.v463997 = 0) (hxA : w.v090508 x R B e)
    (hx : ω.w953472 w535294 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n),
      w098394 τ' E' (fun α => Option.elim α V₀ fun β => V (some β)) → dist (w.A.w420401 P x) (w.v896483 P n b E') ≤ e)
    (hε : w535294 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ) (w242877 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048) x ≤ 3 * (e₁ + e) + 2 * w139207 * T / k + 10 := by
  classical
  have w532320 : 0 < k := by omega
  have w942730 : (0 : ℝ) < k := by exact_mod_cast w532320
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.d.w285291 (hfin ⟨0, w532320⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have w221876 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, w532320⟩)
  have w404670 : 0 ≤ T := by linarith only [hT]
  set w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -(c v); 0, 1] with w101753
  set w283858 : ℕ := Finset.univ.sup D.R with w201026
  have w766457 : ∀ v, D.R v ≤ w283858 := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint ℚ := fun v => ((c v : ℚ) : OnePoint ℚ) with hnd
  have w462963 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set w277309 : OnePoint ℚ → w.A.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with w851684
  have w904699 : ∀ v, w277309 (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [w851684, dif_pos hex]
    rw [w462963 hex.choose_spec]
  have w620752 : D.v565840.v892529 ((u : ℚ), 1) = w029595 nd w277309 w283858 ((u : ℚ) : OnePoint ℚ) := by
    unfold w029595
    rw [w009761 D (Finset.univ.image nd) w277309 w283858 nd (by simp) (fun v => by simp [w904492.v999155.v957874, hg, w320320, hnd, w904492.v749107])
      (fun v => (w904699 v).symm) w766457]
    rfl
  have w557112 : ∀ v, (w858857 v).det = 1 := by
    intro v
    simp [w101753, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0 := by
    intro v v' w920957
    simp only [w101753, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact w920957 (hc (by linarith))
  set Hn : ℕ := Finset.univ.sup (fun v => (c v).natAbs) + 1 with w691000
  have hH : ∀ v, v232916 (w858857 v) ≤ Hn := by
    intro v
    unfold v232916
    apply Finset.sup_le
    rintro ⟨i, i'⟩ -
    have hle : (c v).natAbs ≤ Finset.univ.sup (fun v => (c v).natAbs) :=
      Finset.le_sup (f := fun v => (c v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases i' <;> simp [w101753, w691000] <;> omega
  have hoff : ∀ v, w858857 v 0 0 * u + w858857 v 0 1 * 1 ≠ 0 := by
    intro v
    simp only [w101753, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact hu v (by linarith)
  have w349156 : ∀ v, w377981 (w858857 v) (w904492.v749107 (nd v)) = 0 := by
    intro v
    simp [w377981, w101753, hnd, w904492.v749107]
  have w471141 : ∀ v, w.A.w152852 (w277309 (nd v)) := fun v => by rw [w904699]; exact hfin v
  have w264578 : ∀ v, w904492.w327685 (w277309 (nd v)) w283858 := fun v => by rw [w904699]; exact (D.int v).mono (w766457 v)
  obtain ⟨hFf, w617340, w115941, w336717, w182489, w338034, w602152⟩ := w372811 w.w727006 w858857 w557112 hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd w349156 w277309 w471141 w264578 ((u : ℚ) : OnePoint ℚ) (by simp [w904492.v749107])
  have w184031 := w987424 w.w727006 w858857 w557112 hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd w349156 w277309 w471141 w264578 ((u : ℚ) : OnePoint ℚ) (by simp [w904492.v749107])
  set F := w029595 nd w277309 w283858 ((u : ℚ) : OnePoint ℚ) with w517647
  rw [w620752]
  have w223526 : (w283858 : ℝ) ≤ R := by
    obtain ⟨v, -, w573381⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, w532320⟩, Finset.mem_univ _⟩ D.R
    have e : (w283858 : ℝ) = D.R v := by rw [w201026, w573381]
    rw [e]
    exact hR v
  have w834194 : Real.log Hn ≤ T := by
    obtain ⟨v, -, w573381⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, w532320⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
    have e : (Hn : ℝ) = 1 + |(c v : ℝ)| := by
      rw [w691000, w573381]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact w463900 v
  have w220145 : (1 : ℝ) ≤ Hn := by
    rw [w691000]
    push_cast
    linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.univ.sup fun v => (c v).natAbs : ℕ) : ℝ))]
  set w421579 : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with w935674
  have w827815 : w421579 ^ 10 ≤ ω.Λ := hΛ
  have w355498 : (0 : ℝ) ≤ w283858 := Nat.cast_nonneg _
  obtain ⟨w215012, w745081, hBS, w079252, w132534⟩ : 300 ≤ w421579 ∧ (k : ℝ) + T + R + B + 1 ≤ w421579 ∧ (k : ℝ) * B ≤ w421579 ∧
      (k : ℝ) * w283858 ≤ w421579 ∧ 2 * R + 1 ≤ w421579 := w415417 (by exact_mod_cast hk) w221876 hB0 hT w223526
  have w871604 : 0 < w421579 := lt_of_lt_of_le (by norm_num) w215012
  have w881833 : ∑ v, w.d.D (w277309 (nd v)) ≤ k * B := by
    calc ∑ v, w.d.D (w277309 (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [w904699]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : Real.log (2 * Hn * k * w283858) ≤ w421579 := by
    rcases Nat.eq_zero_or_pos w283858 with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact w871604.le
    · have w631676 : (1 : ℝ) ≤ w283858 := by exact_mod_cast hpos
      have w740734 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos w220145
      rw [Real.log_mul (mul_pos (mul_pos      two_pos w740734) w942730).ne' (lt_of_lt_of_le one_pos w631676).ne',
        Real.log_mul (mul_pos two_pos         w740734).ne' w942730.ne', Real.log_mul two_ne_zero w740734.ne']
      have w079641 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos    (show (0 : ℝ) < 2 by norm_num)
        linarith only [this]
      have w265582 := Real.log_le_sub_one_of_pos w942730
      have w797567 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos w631676)
      linarith only [w079641, w265582, w797567, w834194, w223526, w745081, hB0]
  have w774704 : ht ((u, 1) : ℤ × ℤ) ≤ T := by
    unfold ht
    show Real.log ((max u.natAbs (1 : ℤ).natAbs : ℕ) : ℝ) ≤ T
    rw [Int.natAbs_one]
    have hm1 : (1 : ℝ) ≤ ((max u.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have w542088 : ((max u.natAbs 1 : ℕ) : ℝ) ≤ 1 + |(u : ℝ)| := by
      rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
      exact max_le (by linarith only [abs_nonneg (u : ℝ)]) (by linarith only [abs_nonneg (u : ℝ)])
    exact (Real.log_le_log (lt_of_lt_of_le one_pos hm1) w542088).trans w225177
  have hsq : ((k : ℝ) * w283858) ^ 2 ≤ w421579 ^ 2 := pow_le_pow_left₀ (mul_nonneg w942730.le w355498) w079252 2
  have hDF : w.d.D F ≤ 2002 * w421579 ^ 3 := by
    have h1 : ((k : ℝ) * w283858) ^ 2 * ht ((u, 1) : ℤ × ℤ) ≤ w421579 ^ 2 * w421579 :=
      (mul_le_mul_of_nonneg_left w774704 (sq_nonneg _)).trans (mul_le_mul hsq (by linarith only [w745081, w578897, w221876, hB0]) w404670 (sq_nonneg _))
    have h2 : ((k : ℝ) * w283858) ^ 2 * Real.log (2 * Hn * k * w283858) ≤ w421579 ^ 2 * w421579 :=
      (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hsq w871604.le)
    have h3 : w421579 ≤ w421579 ^ 3 := le_self_pow₀ (by linarith only [w215012]) (by norm_num)
    have e : w421579 ^ 2 * w421579 = w421579 ^ 3 := by ring
    linarith only [w184031, w881833, hBS, h1, h2, h3, e]
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w192890 : |F.v463997| ≤ k * w283858 := (w617340.w847700 hm).2
  have hIR := IsRat.w219048 w.w727006 hFf w617340
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have w495827 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have w202044 : IsRat w.d (κ • F.w219048) (2 * w283858) (2002 * w421579 ^ 3) := by
    have h : IsRat w.d (κ • F.w219048) (κ * (k * w283858 + |F.v463997|)) (κ * w.d.D F) := by
      refine ⟨hIR.fin.smul κ, by rw [w560912.w064075, hIR.mean, mul_zero], hIR.range.smul κ, ?_⟩
      have h := w.d.w179796 κ 0 F.w219048
      rw [w560912.w352774] at h
      rw [h]
      exact mul_le_mul_of_nonneg_left hIR.ht κ.2
    refine h.mono ?_ ?_
    · rw [w495827, inv_mul_le_iff₀ w942730]
      linarith only [w192890]
    · rw [w495827]
      have w827351 : 0 ≤ w.d.D F := w.d.w285291 hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ w578897) w827351
      linarith only [this, hDF]
  have w664245 : w.v090508 (κ • F.w219048) (2 * w283858) (2002 * w421579 ^ 3) 0 := ⟨_, w202044, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * w421579) with hK
  have w541066 : 0 < K := by positivity
  have w062960 : ω.w953472 (1 / 8) fun P => w336717 P < K := by
    refine v052466.w953472.mono (ω := ω) (v052466.w965994 (ω := ω) w336717 w182489 w541066 (w338034 ω.S)) ?_
      (fun P _ h => h)
    exact w968767 w215012 w827815 (w131850 (by linarith only [w215012]) w942730.le w355498 w079252 (w881833.trans hBS) hL)
  have w356233 := v052466.w600634 (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => w833458 v)
  have w264725 := v052466.w953472.v873474 (ω := ω) (v052466.w953472.v873474 (ω := ω) (v052466.w953472.v873474 (ω := ω) hx w356233) w968356) w062960
  have w418967 : ω.w953472 (w535294 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.A.w420401 P x) (w.A.w420401 P (κ • F.w219048)) ≤ e₁ + e + 2 * w139207 * T / k + 1 := by
    refine v052466.w953472.mono (ω := ω) w264725 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, w580464⟩, w860387⟩, w780938⟩
    have h7 := ω.w899016 P hP
    obtain ⟨E, hE⟩ := w058702 P hP
    have w845739 := w162206 hE (i := none) (j := some (.inr j)) (by simp) u
      (V' := fun α => Option.elim α V₀ fun β => V (some β)) w036344
      (fun α hα => by cases α with
        | none => exact absurd rfl hα
        | some β => rfl) hτ' hτ
    have hpr := w175530 w P h7 hT (hn P hP) j hcard b hb w015969 w536209
      (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (w884369 P hP)⟩) hint hk w328243
      E hE.1 c w860387.1 (fun v => D.z v) (fun v => w580464 v (Finset.mem_univ v) E hE) u x (hxP _ w845739)
    have w645393 : Function.Injective fun v => (c v : w637941 P) := by
      intro a a' h
      apply w860387.1
      apply (algebraMap (ZMod P) (w637941 P)).injective
      simpa [map_intCast] using h
    set w258507 : Fin k → OnePoint (w637941 P) := fun v => ((c v : w637941 P) : OnePoint (w637941 P)) with w005494
    have w897370 : Function.Injective w258507 := fun a a' h => w645393 (OnePoint.coe_injective h)
    set z' : OnePoint (w637941 P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, w258507 v = s then w.A.w420401 P (D.z h.choose) else 0 with w619208
    have hz' : ∀ v, z' (w258507 v) = w.A.w420401 P (w277309 (nd v)) := by
      intro v
      have hex : ∃ v', w258507 v' = w258507 v := ⟨v, rfl⟩
      simp only [w619208, dif_pos hex]
      rw [w897370 hex.choose_spec, w904699]
    have w912106 : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 := by
      intro v v' w920957 hdvd
      have e : w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 = c v - c v' := by
        simp only [w101753, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply w920957
      apply w860387.1
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c v - c v') P).2 hdvd
      push_cast at h0
      exact sub_eq_zero.1 h0
    have w389090 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 0 * ((u, 1) : ℤ × ℤ).1 + w858857 v 0 1 * ((u, 1) : ℤ × ℤ).2 := by
      intro v hdvd
      have e : w858857 v 0 0 * ((u, 1) : ℤ × ℤ).1 + w858857 v 0 1 * ((u, 1) : ℤ × ℤ).2 = u - c v := by
        simp only [w101753, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply w860387.2 v
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - c v) P).2 hdvd
      push_cast at h0
      exact (sub_eq_zero.1 h0).symm
    have w446329 : ∀ v, w377981 (w858857 v) (w904492.v749107 (w258507 v)) = 0 := by
      intro v
      simp [w377981, w101753, w005494, w904492.v749107]
    have w287200 := w602152 P w912106 w389090 w258507 w446329 z' hz' ((u : w637941 P) : OnePoint (w637941 P)) (by simp [w904492.v749107])
    have hint' : ∀ s ∈ Finset.univ.image w258507, w904492.w327685 (z' s) w283858 := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hz']
      exact v746865.w267651 P (w264578 v)
    have hfz : w029595 w258507 z' w283858 ((u : w637941 P) : OnePoint (w637941 P)) =
        w512847 (P : ℕ) c (fun v => w.A.w420401 P (D.z v)) u := by
      unfold w029595
      rw [← w248261 (P : ℕ) _ z' _ hint']
      unfold w512847
      rfl
    rw [hfz] at w287200
    have w110546 : dist (w.A.w420401 P F) (w512847 (P : ℕ) c (fun v => w.A.w420401 P (D.z v)) u) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * w283858 * w336717 P ≤ 1 / 2 := by
        have h1 := mul_le_mul w079252 w780938.le (w182489 P) w871604.le
        have e : w421579 * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * w283858 * w336717 P = 4 * ((k : ℝ) * w283858 * w336717 P) := by ring
        linarith only [h1, e, e2]
      exact w336364 w287200 h4 dist_nonneg
    have w641730 : dist (w.A.w420401 P F) (w.A.w420401 P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * w139207 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add w110546 hpr)
    have w584416 : v296260 ((w.A.res P).M.Sub Unit) = 1 := by simpa using w414012 (ρ := Unit) (w.A.res P).mass
    have w055123 : ((k : ℝ≥0) • x).w219048 = (k : ℝ≥0) • x := by
      unfold w560912.w219048
      rw [w560912.w064075, hx₀, mul_zero, neg_zero, w560912.w352774]
    have hc1 : dist (w.A.w420401 P ((k : ℝ≥0) • x)) (w.A.w420401 P F).w219048 ≤ 1 + (k * e₁ + 2 * w139207 * T + k * e) := by
      rw [← w055123, Lift.w767305]
      exact (w560912.w473092 w584416 _ _).trans (by rw [dist_comm]; exact w641730)
    have hxk : w.A.w420401 P x = κ • w.A.w420401 P ((k : ℝ≥0) • x) := by
      rw [v746865.w817772, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast w532320.ne'), one_smul]
    rw [v746865.w817772, Lift.w767305, hxk, w903466.v039638, w495827]
    have w629873 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w578897
    calc (k : ℝ)⁻¹ * dist (w.A.w420401 P ((k : ℝ≥0) • x)) (w.A.w420401 P F).w219048
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * w139207 * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * w139207 * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * w139207 * T / k + 1 := by linarith only [w629873]
  have w333776 : 0 ≤ w535294 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) w968356
  have w951981 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, w333776, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [w951981, hε0, w942730]
    obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists (ω := ω) (w833458 ⟨0, w532320⟩) hlt
    obtain ⟨E, hE⟩ := w058702 P hP
    exact dist_nonneg.trans (hQ E hE)
  have w395875 : (B + 2002 * w421579 ^ 3 + 2000 * w421579 * (2 * w421579 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    refine w968767 w215012 w827815 ?_
    have w509130 : B ≤ w421579 := by linarith only [w745081, w578897, hT, w221876]
    have h1 : w421579 ≤ w421579 ^ 4 := le_self_pow₀ (by linarith only [w215012]) (by norm_num)
    have h2 : w421579 ^ 2 ≤ w421579 ^ 4 := pow_le_pow_right₀ (by linarith only [w215012]) (by norm_num)
    have h3 : w421579 ^ 3 ≤ w421579 ^ 4 := pow_le_pow_right₀ (by linarith only [w215012]) (by norm_num)
    have e : 2000 * w421579 * (2 * w421579 / (1 / 4)) = 16000 * w421579 ^ 2 := by field_simp; ring
    have h4 : 0 ≤ w421579 ^ 4 := by positivity
    rw [e]
    linarith only [w509130, h1, h2, h3, h4]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : w535294 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (B + 2002 * w421579 ^ 3 + 2000 * w421579 * (2 * w421579 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [w395875, w951981, hε]
  have hfin := w.w761885 (S := w421579) (K := K) (δ := 1 / 4) hxA w664245 (by norm_num)
    (by linarith only [w745081, w578897, hT, hB0]) (by linarith only [w132534, w223526]) w541066 ω w418967 hε'
  have w896916 : Real.sqrt (8 * w421579 * K) = 1 := by
    have e : 8 * w421579 * K = 1 := by rw [hK]; field_simp
    rw [e, Real.sqrt_one]
  rw [w896916] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end w883580
