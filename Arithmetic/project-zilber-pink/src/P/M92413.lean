module
public import P.M49943
public import P.M44762
import P.M44968
import P.M37267
import P.M10057
import P.M01645
import P.M80661
import P.M74183
import P.M17797
import P.M01722
import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem w178017.w076911 (w : w178017) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) :
    w.v896483 P n a E = (w.core P).v133105 (Cone.v896483 (w.sys P h7) n a fun o α => E α o) := by
  unfold w178017.v896483 Cone.v896483
  rw [w544622]
  simp only [w178017.v439092, dif_pos h7]

theorem w985965 {m : ℕ} [NeZero m] {E : σ → w131897 → ZMod m} {E' : σ' → w131897 → ZMod m}
    (h : w369767 fun o α => Sum.elim E E' α o) :
    w369767 (fun o α => E α o) ∧ w369767 (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  w250976.1 (w063112.w523873 h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w357961.w560388.w911996 D) {n : ℕ}

theorem w882530 {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α))
    (hA' : ∀ α, w849085 n (A' α)) {E : σ → w131897 → ZMod (p ^ n)} {E' : σ' → w131897 → ZMod (p ^ n)}
    (hU : w369767 fun o α => Sum.elim E E' α o) {Γ : Type} {V : w131897 → Γ}
    (hi : Indep (fun o α => E' α o) (v908891 V fun o α => E α o)) :
    w831599 V (Cone.v896483 w886607 n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      w831599 V (Cone.v896483 w886607 n A fun o α => E α o) := by
  obtain ⟨hE, w745764, -⟩ := w985965 hU
  have w732227 : ∀ α, w849085 n (Sum.elim A A' α) := by
    rintro (α | α)
    · exact hA α
    · exact hA' α
  rw [Cone.w333059 w886607 w732227 hU, w903466.w661912]
  exact w106827 hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.w339247 w886607 hA').w252960 _ w745764)
    (Cone.w320221 w886607 hA' w745764) ((Cone.w320221 w886607 hA hE).mono fun ω ω' h => congrArg Prod.snd h)

theorem w627890 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α)) {ϱ : ℝ≥0}
    (w041845 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → w131897 → ZMod (p ^ n)} {V : σ → w131897 → ℤ} (hV : ∀ α, Loc (V α)) {τ' : ℝ}
    (w242663 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : w098394 τ' E V) :
    dist (Cone.v896483 w886607 n A fun o α => E α o) (w831599 (fun o α => V α o) (Cone.v896483 w886607 n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * w001460 (2 * τ') (n * Real.log p) :=
  w560535 w886607 hA w041845 hE.1 (Loc.v361912 hV) (f := fun α z => (z α : ZMod (p ^ n))) w242663 hτ₁ fun α => hE.2 α

end Core

theorem w012983 {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have w036682 : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    have h3 : (4 * S ^ 5) ^ 2 ≤ S ^ 10 * S / 2 := by
      have w754179 : 0 < S ^ 10 := by positivity
      nlinarith
    linarith
  have hsq : 0 < Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := lt_of_lt_of_le (by positivity) w036682
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ hsq]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by field_simp; ring
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have w846707 : 0 < S⁻¹ := inv_pos.2 hS0
  have w038255 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one w846707.le (by linarith) (by norm_num)) w038255
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := le_trans (pow_le_of_le_one w846707.le (by linarith) (by norm_num)) w038255
    have w089285 : S⁻¹ ^ 9 = S⁻¹ ^ 2 * S⁻¹ ^ 7 := by ring
    have w033666 : S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 := by ring
    have hp : 0 ≤ S⁻¹ ^ 2 := by positivity
    have a1 : S⁻¹ ^ 2 * S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h7 hp
    have a2 : S⁻¹ ^ 2 * S⁻¹ ^ 2 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h2 hp
    rw [w089285, w033666]
    linarith
  linarith

theorem w844923 {S G : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (w463900 : Real.log G ≤ S) {N : ℕ}
    (hN : (N : ℝ) ≤ 2 * S ^ 20) : 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have w308160 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have w667311 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  calc 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      ≤ 4 * 10 ^ 5 * (2 * S ^ 20) * (2 * S ^ 3) * (2 * S) := by gcongr
    _ = 3200000 * S ^ 24 := by ring
    _ ≤ S ^ 6 * S ^ 24 := by
        gcongr
        calc (3200000 : ℝ) ≤ 100 ^ 6 := by norm_num
          _ ≤ S ^ 6 := by gcongr
    _ = S ^ 30 := by ring

theorem w582419 {ω : v052466} {S G : ℝ} (h : w913560 ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, w903318, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w502008 : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ hS1 hk) w903318
  have w920595 : S ≤ G := by simpa using w502008 1 (by norm_num)
  have w417284 : 1 ≤ G := by linarith
  have w633919 : G ≤ G ^ 2 := by nlinarith
  have w109726 : 2 * S ^ 20 ≤ S ^ 21 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 20]
  have w759839 : 2 * S ^ 9 ≤ S ^ 10 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 9]
  refine ⟨hS0, w417284, by nlinarith, ?_, le_trans (w502008 3 (by norm_num)) w633919, by nlinarith,
    le_trans w109726 (le_trans (w502008 21 (by norm_num)) w633919), ?_⟩
  · have w004267 : 2 * S ^ 9 ≤ G ^ 2 := le_trans w759839 (le_trans (w502008 10 (by norm_num)) w633919)
    have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp w004267
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ w417284 (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem w646850 {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have w036682 : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hN)
  have hsq : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) w036682
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have w911673 : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    calc 2 * S ^ 3 * (2 * S) = 4 * S ^ 4 := by ring
      _ ≤ S ^ 6 * S ^ 4 := by gcongr
      _ = 1 * S ^ 10 := by ring
      _ ≤ 1 * Real.sqrt N := by gcongr
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have w846707 : 0 < S⁻¹ := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one w846707.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    rw [e]; linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by field_simp; ring
  linarith

theorem w060777 (ω : v052466) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.w953472 ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hQ' : ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) ≤ ε := by
    unfold v052466.w953472 at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have w373821 : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp [hq]
          · simp [hq, mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hQ' hC
  rw [hsum, ω.w654244, mul_one]
  linarith

theorem w572606 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → w131897 → Γ α}
    {Q : (α : σ) → w131897 → Δ α} (h : w369767 fun o α => (E α o, Q α o)) : w369767 fun o α => E α o :=
  w063112.w812984 (E := fun o α => E α o) (E' := fun o α => Q α o)
    (w063112.w523873 h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem w695882 {m : ℕ} [NeZero m] {E : σ → w131897 → ZMod m} {E' : σ' → w131897 → ZMod m}
    (h : w369767 fun o α => E α o) (h' : w369767 fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : w369767 fun o α => Sum.elim E E' α o := by
  have := w063112.w523873 (w250976.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm
  convert this using 1
  funext o β
  cases β <;> rfl

theorem w836355 {m q : ℕ} [NeZero m] {X : w131897 → ZMod q} {E : w131897 → ZMod m} {Q : w131897 → ℕ} {t : ℝ}
    (h : v780494 (fun o => w136914 X o ≠ w136914 E o + (m : ℤ) * (Q o : ℤ)) ≤ t) : v780494 (fun o => E o ≠ w398963 m (w136914 X) o) ≤ t := by
  refine le_trans (v724198.w344807 (B := fun o => w136914 X o ≠ w136914 E o + (m : ℤ) * (Q o : ℤ)) fun o ho heq => ho ?_) h
  show E o = ((w136914 X o : ℤ) : ZMod m)
  rw [heq]
  simp [w136914, ZMod.natCast_self, ZMod.natCast_zmod_val]

theorem w808357 {S : ℝ} (hS : 100 ≤ S) {m q : ℕ} (hq : 4 * (m : ℝ) * S ^ 20 ≤ q) :
    (m : ℝ) / q ≤ v918804 S := by
  unfold v918804
  have hS0 : 0 < S := by linarith
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp only [Nat.cast_zero, zero_div]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have w190203 : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  rw [div_le_iff₀ w190203, inv_pow]
  have h1 : (m : ℝ) * S ^ 20 ≤ q := by nlinarith [pow_pos hS0 20]
  calc (m : ℝ) = (S ^ 20)⁻¹ * (m * S ^ 20) := by field_simp
    _ ≤ (S ^ 20)⁻¹ * q := by gcongr

end w883580
