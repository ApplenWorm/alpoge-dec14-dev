module

public import P.M78494

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w550942
open w903466 w080701 Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : w080701.w090445 W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω δ => E δ ω)
include hE

theorem w461052 {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    w903466.w530770 h (𝒥.comb E b) + ∑ x ∈ S, w903466.w530770 h (𝒥.comb E (P x)) ≤
      w903466.w530770 h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction generalizing b with
  | empty => simp
  | cons i S hi ih =>
    have step := w903466.w828581 h (𝒥.comb E b) (𝒥.comb E (P i))
    rw [← 𝒥.w952185 E _ _ hE] at step
    have := ih (b + P i)
    rw [Finset.sum_cons, Finset.sum_cons, ← add_assoc b]
    linarith

theorem w825715 (w713276 : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, w938749 α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * v489398 η b w ≤ w903466.w530770 (v539520 T (fun v => 𝒥.comb (v532100 E α γ v) w) s) (𝒥.comb (v532100 E α γ s) b) := by
  have hle : ∀ l m, w499190 (fun j => b (α, l, j)) m ≤ w499190 (fun j => b (γ, l, j)) m := fun l m => by
    have e := hb l m
    rw [w938749, sub_eq_zero] at e
    exact NNReal.coe_le_coe.1 e.le
  have key : ∀ t, w903466.w530770 (𝒥.comb (v532100 E α γ t) w) (𝒥.comb (v532100 E α γ s) b) = v489398 η b w :=
    fun t => by
      rw [w260895 hE w713276 𝒥 s hle, ← w260895 hE w713276 𝒥 t hle,
        w538123 𝒥 (w418397 hE w713276 t), w499464]
  refine le_trans (le_of_eq ?_) (w072376 T _ s _)
  simp only [key, Finset.sum_const, nsmul_eq_mul]

theorem w871798 (w713276 : α ≠ γ) (hK : 𝒥.w576916) (hη : 0 < η) (w018422 : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, w938749 α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • v054334 α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := v539520 T (fun v => 𝒥.comb (v532100 E α γ v) w) s
    T.card * v489398 η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * v489123 η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 h * L) / p) ≤
      w903466.w530770 h (𝒥.comb (v532100 E α γ s) w) := by
  dsimp only
  obtain ⟨P, hP⟩ : ∃ P : Λ × Fin n → σ × Λ × Fin n → ℝ≥0,
      P = fun x => c x.2 • (lo η x.1).toNNReal • v054334 α γ x.1 x.2 := ⟨_, rfl⟩
  have hw' : w = b + ∑ x, P x := by rw [hw, hP]
  have part : ∀ x : Λ × Fin n,
      (T.card : ℝ) * v489398 η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * v489123 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 +
        w903466.w225675 (v539520 T (fun v => 𝒥.comb (v532100 E α γ v) w) s) * L) / p ≤
      w903466.w530770 (v539520 T (fun v => 𝒥.comb (v532100 E α γ v) w) s) (𝒥.comb (v532100 E α γ s) (P x)) := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R, R = b + ∑ y ∈ Finset.univ.erase x, P y := ⟨_, rfl⟩
    have split : c x.2 • (lo η x.1).toNNReal • v054334 α γ x.1 x.2 + R = w := by
      rw [hw', hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hP]
      abel
    have w011638 : ∀ l m, w938749 α γ R l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [hR, hP, w567787, w114414, w792361, w088354 w713276, hb, zero_add]
    have pb := w280393 𝒥 hE w713276 hK hη w018422 x.1 x.2 (hl x.1 x.1.2) (hc x.2) (R := R)
      (fun l m => by rw [w011638]; exact Finset.sum_nonneg fun y _ => by positivity)
      (by
        rw [w011638]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        have hc0 : ¬ (x.1 = y.1 ∧ (x.2 : ℕ) = y.2) := fun e =>
          hyx (Prod.ext e.1.symm (Fin.ext e.2.symm))
        simp only [hc0, ↓reduceIte, mul_zero]) hT s
    dsimp only at pb
    rw [split] at pb
    have hPx : P x = c x.2 • (lo η x.1).toNNReal • v054334 α γ x.1 x.2 := by rw [hP]
    rw [hPx, w802858, w802858]
    rw [w802858, w802858] at pb
    linarith
  have parts := w461052 𝒥 (w418397 hE w713276 s) Finset.univ b P
    (v539520 T (fun v => 𝒥.comb (v532100 E α γ v) w) s)
  rw [← hw'] at parts
  have w220534 := w825715 𝒥 hE w713276 hb w T s
  have tot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => part x
  have w665339 : v489398 η (b + ∑ x, P x) w = v489398 η b w + ∑ x, v489398 η (P x) w := by
    rw [w436946, w912108]
  rw [← hw'] at w665339
  have cs : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * v489123 η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * v489123 η) := by
    rw [← Finset.sum_coe_sort Λ, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cs, Finset.sum_const,
    Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul] at tot
  rw [w665339, mul_add]
  push_cast at tot ⊢
  linarith

theorem w252958 (hη : 0 < η) (w018422 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : w903466.w225675 (𝒥.comb E (w946033 η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (w319049 𝒥 hE (w837667 hη w018422) (w935849 hη w018422) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hlo : ∀ l : Λ, ((lo η l).toNNReal : ℝ) ≤ L := fun l => by
    rw [w104780 w018422 (fun x hx => (hl x hx).1)]
    exact (w761320 hη (hl l l.2).1).trans (hl l l.2).2
  calc ∑ q, (w946033 η Λ a q : ℝ) ≤ ∑ q : σ × Λ × Fin n, (a (q.1, q.2.2) : ℝ) * L :=
        Finset.sum_le_sum fun q _ => by
          simp only [w946033, NNReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (hlo q.2.1) (a _).2
    _ = (∑ q, (a q : ℝ)) * (Λ.card * L) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

omit hE

theorem w281221 (hη : 0 < η) (w018422 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ L) :
    0 ≤ Λ.card * L := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      ((w970058 w018422 (hl x hx).1).le.trans ((w761320 hη (hl x hx).1).trans (hl x hx).2))

theorem w266498 {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (w874352 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL : 0 ≤ L := by
    by_contra hL
    nlinarith
  have h1 : H * L ≤ k * (n * (S * (m * L))) * L := mul_le_mul_of_nonneg_right hH hL
  rw [← mul_div_assoc]
  gcongr ?_ / _
  have key : 0 ≤ (2 * n * k * L ^ 2 : ℝ) * ((2 + 2 * n) * (m ^ 2 + m + 1) + n * S * (2 * m + 1)) :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hS) (by positivity)))
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hmn]

end w357961.w075803.w550942
