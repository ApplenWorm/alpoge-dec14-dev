module

public import P.M70871
public import P.M44762
public import P.M34051
public import P.M42796
public import P.M14995
public import P.M47719
public import P.M00286
public import P.M19182
public import P.M51302

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w996518.exit {w : w178017 L} {sc : w816080} {S G : ℝ} (hreg : w.w913560 sc.ω S G) (hc : w.w809109 ≤ sc.T)
    (hST : S ≤ sc.T) (w110354 : sc.e ≤ S⁻¹ ^ 14) (w568438 : sc.τ ≤ v918804 S) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.w323743 sc.ω S sc.n q) {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w464112 sc (q α) (a α))
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (w357697 : c₀ ≤ 1) (w457510 : (c₀ : ℝ)⁻¹ ≤ S)
    (w413779 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : w263960 sc.ω S sc.n s) {B e ρ : ℝ} (hB : B ≤ G) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), w883580.Cone.w521941 (P : ℕ) sc.n (s P i) (a i.1 i.2) ≤ ρ ^ 2)
    (h : w996518 w sc.ω S sc.n (fun P i => c₀ • s P i) q B e) :
    ∀ X : ∀ α, w131897 → w778835 w.D (q α), w369767 (fun o α => X α o) →
      w.v090508 (w.w551967 J X) (S ^ 3 / c₀) (B / c₀) (3 * e / c₀ + ρ + 1) := by
  classical
  intro X hX
  have w088852 : (100 : ℝ) ≤ S := hreg.1.1
  have w903318 : S ^ 50 ≤ G := hreg.1.2.1
  have w528228 : G ^ 1000 ≤ sc.ω.Λ := hreg.1.2.2.2
  have hIn : w.w231743 sc.ω := hreg.2.1
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w503470 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have w417284 : 1 ≤ G := by linarith
  have w633919 : G ≤ G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w729437 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) w088852
  have w634559 : 0 ≤ S⁻¹ := inv_nonneg.2 hS0.le
  have w291521 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have he0 : 0 < sc.e := sc.w126749
  have w551961 : 0 < sc.τ := sc.w282656
  have w074126 : v918804 S ≤ 1 := by
    show S⁻¹ ^ 20 ≤ 1
    exact pow_le_one₀ w634559 (by linarith)
  have hτ1 : sc.τ ≤ 1 := w568438.trans w074126
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  obtain ⟨y, f, hy, w029106, hfm, hfy⟩ := h X (by convert hX)
  have hy' : w.IsRat (c₀⁻¹ • y) (S ^ 3 / c₀) (B / c₀) := by
    have h1 := hy.smul c₀⁻¹
    rw [NNReal.coe_inv] at h1
    rwa [div_eq_inv_mul, div_eq_inv_mul]
  obtain ⟨x', hx', w252118, w006910⟩ := w180160.w875519 hreg hc hST w110354 w568438 J w413779 X hX
  set w508236 : ℝ := max (sc.G ^ 2 * S ^ 20) (G ^ 2) with w773264
  have w287218 : G ^ 2 ≤ w508236 := le_max_right _ _
  have w715732 : (100 : ℝ) ≤ w508236 := by linarith
  have w272504 : sc.G ≤ sc.G ^ 2 * S ^ 20 := by
    have h1 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have h2 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith [sc.w487912, sc.w935568]) (by norm_num)
    nlinarith [sc.w487912, sc.w935568]
  have w022196 : w.w809109 ≤ w508236 := by
    have := le_max_left (sc.G ^ 2 * S ^ 20) (G ^ 2)
    linarith [sc.w935568]
  have w049481 : 1 / w508236 ≤ S⁻¹ ^ 6 := by
    have w911673 : S ^ 6 ≤ w508236 := by
      have : S ^ 6 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) w911673
  have w649866 : S⁻¹ ^ 6 ≤ S⁻¹ := pow_le_of_le_one w634559 (by linarith) (by norm_num)
  have w522544 : 0 ≤ S⁻¹ ^ 6 := by positivity
  have w163894 : S ^ 3 / c₀ ≤ w508236 := by
    have h1 : S ^ 3 / c₀ ≤ S ^ 4 := by
      rw [div_eq_mul_inv]
      calc S ^ 3 * (c₀ : ℝ)⁻¹ ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left w457510 (by positivity)
        _ = S ^ 4 := by ring
    have h2 : S ^ 4 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have w349350 : B / c₀ ≤ w508236 := by
    rcases le_total 0 B with hB0 | hB0
    · have h1 : B / c₀ ≤ G * S := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hB w457510 (by positivity) (by linarith)
      have h2 : G * S ≤ G ^ 2 := by nlinarith
      linarith
    · have : B / c₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 w291521.le
      linarith
  have w593010 : sc.G ^ 2 * S ^ 20 ≤ w508236 := le_max_left _ _
  have hΛ : w508236 ^ 10 ≤ sc.ω.Λ := by
    have w099661 : (G ^ 2) ^ 10 ≤ sc.ω.Λ := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ w417284 (by norm_num)) w528228
    have hinv : S ^ 14 ≤ 1 / sc.e := by
      rw [le_div_iff₀ he0]
      calc S ^ 14 * sc.e ≤ S ^ 14 * S⁻¹ ^ 14 := mul_le_mul_of_nonneg_left w110354 (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hS0.ne', one_pow]
    have w453616 : (sc.G ^ 2 * S ^ 20) ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ sc.w659948
      have w736210 : 0 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
      rw [div_eq_mul_one_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      refine mul_le_mul (le_of_eq (by norm_num)) ?_ (by positivity) (by positivity)
      calc S ^ (20 * 10) ≤ S ^ 280 := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 14) ^ 20 := by rw [← pow_mul]
        _ ≤ (1 / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) hinv 20
    rcases max_choice (sc.G ^ 2 * S ^ 20) (G ^ 2) with hm | hm <;> rw [w773264, hm] <;> assumption
  obtain ⟨v, -, -, hMb⟩ := w429240 w sc.ω hIn w715732 w022196 w049481 (by linarith) w163894 w593010 w349350 w593010 hΛ hy' hx'
  have hK : 0 < 3 * e + c₀ / 8 := by linarith
  have hMf := v052466.w943466 sc.ω w029106 (K := 3 * e + c₀ / 8) hK hfm
  have w789554 : e / (3 * e + c₀ / 8) ≤ 1 / 3 := by rw [div_le_iff₀ hK]; linarith
  obtain ⟨P, hP, ⟨hfP, w523364⟩, hxP⟩ :=
    v052466.w953472.exists sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω hMf hMb) w006910) (by linarith)
  have hSp : P ∈ w.w467740 := hIn (Finset.mem_coe.mpr hP)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have w597482 : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) w768970
  set Q : ℕ := (P : ℕ) ^ sc.n * ⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ with hQ
  have w224024 : 0 < (Fintype.card w.D : ℝ) / sc.τ := div_pos (by linarith) w551961
  have hPQ : (P : ℕ) ^ sc.n ≤ Q := by
    rw [hQ]; exact Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 w224024)
  have w312784 : ∀ α, Q ≤ q α := fun α => by
    have h1 := (J α 1).hat
    have hceil : (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ (Fintype.card w.D : ℝ) / sc.τ + 1 :=
      (Nat.ceil_lt_add_one w224024.le).le
    have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
    have w004267 : 1 ≤ 9 * (Fintype.card w.D : ℝ) / sc.τ := by rw [le_div_iff₀ w551961]; linarith
    have w754179 : (Fintype.card w.D : ℝ) / sc.τ + 1 ≤ 10 * (Fintype.card w.D : ℝ) / sc.τ := by
      have : 10 * (Fintype.card w.D : ℝ) / sc.τ = (Fintype.card w.D : ℝ) / sc.τ + 9 * (Fintype.card w.D : ℝ) / sc.τ := by
        ring
      linarith
    have w206190 : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) ≤ q α := by
      rw [← mul_div_assoc, div_le_iff₀ w551961]
      have : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ)) = 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by ring
      linarith
    have key : ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ q α :=
      calc ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ)
          ≤ sc.Y ^ sc.n * ((Fintype.card w.D : ℝ) / sc.τ + 1) :=
            mul_le_mul w773064 hceil (by positivity) (pow_nonneg w597482 _)
        _ ≤ sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) :=
            mul_le_mul_of_nonneg_left w754179 (pow_nonneg w597482 _)
        _ ≤ q α := w206190
    rw [hQ]
    exact_mod_cast key
  obtain ⟨E, w974015⟩ := w.w715382 hSp sc.n Q hPQ w312784 X hX
  have w032394 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ := by
    rw [hQ]
    push_cast
    have w912229 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.prop.pos) _
    have hc : (Fintype.card w.D : ℝ) / sc.τ ≤ (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := Nat.le_ceil _
    have hc0 : (0 : ℝ) < (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := lt_of_lt_of_le w224024 hc
    rw [div_le_iff₀ (by positivity)]
    have hdc : (Fintype.card w.D : ℝ) ≤ sc.τ * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := by
      rw [div_le_iff₀ w551961] at hc; linarith
    nlinarith
  have w430404 : w.w356504 P sc.n sc.τ E (fun α => w.w623945 1 (X α)) :=
    ⟨w974015.1, fun α τ' => (w974015.2 α τ').trans w032394⟩
  have w271495 : w.w098394 P sc.n (v918804 S) E (w620349 w X) := ⟨by convert w974015.1, fun i => (w430404.2 i.1 i.2).trans w568438⟩
  have h1 : dist (w.v040221 P y) (w.v886128.v896483 P sc.n (fun i => c₀ • s P i) E) ≤ f P := hfy P hP E (by convert w271495)
  have w387345 : w.v886128.v896483 P sc.n (fun i => c₀ • s P i) E = c₀ • w.v886128.v896483 P sc.n (s P) E :=
    w883580.w178017.w273869 w.v886128 P h7 (hs.1 P hP).1 c₀ (by convert w974015.1)
  have h5 : dist (w.v040221 P (c₀⁻¹ • y)) (w.v886128.v896483 P sc.n (s P) E) ≤ (3 * e + c₀ / 8) / c₀ := by
    have e1 : w.v886128.v896483 P sc.n (s P) E = c₀⁻¹ • (c₀ • w.v886128.v896483 P sc.n (s P) E) :=
      (inv_smul_smul₀ hc₀.ne' _).symm
    have e2 : @dist ((w.A.res P).M.F) _ (w.v040221 P (c₀⁻¹ • y)) (w.v886128.v896483 P sc.n (s P) E) =
        ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.v040221 P y) (w.v886128.v896483 P sc.n (fun i => c₀ • s P i) E) := by
      rw [w.w048352, e1, ← w387345]
      exact w903466.v039638 _ _ _
    rw [e2]
    calc ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.v040221 P y) (w.v886128.v896483 P sc.n (fun i => c₀ • s P i) E)
        ≤ ((c₀⁻¹ : ℝ≥0) : ℝ) * (3 * e + c₀ / 8) :=
          mul_le_mul_of_nonneg_left (h1.trans hfP) (by positivity)
      _ = (3 * e + c₀ / 8) / c₀ := by rw [NNReal.coe_inv]; ring
  have h2 : dist (w.v886128.v896483 P sc.n (s P) E) (w.v886128.v896483 P sc.n (fun i => a i.1 i.2) E) ≤ ρ := by
    have hsq := w.w210545 h7 (hs.1 P hP).1 (fun i => (J i.1 i.2).w321324) (by convert w974015.1)
    exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 (by rw [hsq]; exact hd P hP)
  have h3 : @dist ((w.A.res P).M.F) _ (w.v886128.v896483 P sc.n (fun i => a i.1 i.2) E) (w.v040221 P (w.w551967 J X)) ≤
      S⁻¹ :=
    (dist_comm _ _).le.trans (hxP E w430404)
  have h4 : dist (w.v040221 P (w.w551967 J X)) (w.v040221 P x') ≤ S⁻¹ :=
    (w.w608838 P _ _).trans (by rw [dist_comm]; exact w252118)
  have w095809 : @dist ((w.A.res P).M.F) _ (w.v040221 P (c₀⁻¹ • y)) (w.v886128.v896483 P sc.n (s P) E) ≤
      (3 * e + c₀ / 8) / c₀ := h5
  have h2' : @dist ((w.A.res P).M.F) _ (w.v886128.v896483 P sc.n (s P) E)
      (w.v886128.v896483 P sc.n (fun i => a i.1 i.2) E) ≤ ρ := h2
  have w977972 : @dist ((w.A.res P).M.F) _ (w.v886128.v896483 P sc.n (fun i => a i.1 i.2) E) (w.v040221 P (w.w551967 J X)) ≤
      S⁻¹ := h3
  have ht := dist_triangle4 (w.v040221 P (c₀⁻¹ • y)) (w.v886128.v896483 P sc.n (s P) E)
    (w.v886128.v896483 P sc.n (fun i => a i.1 i.2) E) (w.v040221 P (w.w551967 J X))
  have w342257 := dist_triangle (w.v040221 P (c₀⁻¹ • y)) (w.v040221 P (w.w551967 J X)) (w.v040221 P x')
  have w418967 : dist (w.v040221 P (c₀⁻¹ • y)) (w.v040221 P x') ≤ (3 * e + c₀ / 8) / c₀ + ρ + 2 * S⁻¹ := by linarith
  have hKc : (3 * e + c₀ / 8) / c₀ = 3 * e / c₀ + 1 / 8 := by field_simp
  refine ⟨c₀⁻¹ • y, hy', ?_⟩
  have w000344 := dist_triangle (c₀⁻¹ • y) x' (w.w551967 J X)
  linarith [w523364.2]

end w920300.v493898
