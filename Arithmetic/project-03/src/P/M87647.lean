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
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, 𝒥.w952185 E (P x) _ hE]
    linarith [w828581 h (𝒥.comb E (P x)) (𝒥.comb E (b + ∑ x ∈ S, P x))]

theorem w825715 (w713276 : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, w938749 α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * v489398 η b w ≤ w903466.w530770 (v539520 T (fun v => 𝒥.comb (v532100 E α γ v) w) s) (𝒥.comb (v532100 E α γ s) b) := by
  have const : ∀ t, 𝒥.comb (v532100 E α γ t) b = 𝒥.comb E b := fun t =>
    w260895 hE w713276 𝒥 t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (w072376 T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, w538123 𝒥 (w418397 hE w713276 v), w499464]

theorem w871798 (w713276 : α ≠ γ) (hK : 𝒥.w576916) (hη : 0 < η) (w018422 : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, w938749 α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • v054334 α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := v539520 T (fun v => 𝒥.comb (v532100 E α γ v) w) s
    T.card * v489398 η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * v489123 η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 h * L) / p) ≤
      w903466.w530770 h (𝒥.comb (v532100 E α γ s) w) := by
  intro h
  set P := fun x : Λ × Fin n => c x.2 • (lo η x.1).toNNReal • v054334 α γ x.1 x.2
  have parts : ∀ x, T.card * v489398 η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * v489123 η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + w903466.w225675 h * L) / p ≤ w903466.w530770 h (𝒥.comb (v532100 E α γ s) (P x)) := by
    intro x
    have split : P x + (b + ∑ y ∈ Finset.univ.erase x, P y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have w433116 : ∀ l m, w938749 α γ (b + ∑ y ∈ Finset.univ.erase x, P y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [w567787, hb, w114414, P, w792361, w088354 w713276, zero_add]
    have := w280393 𝒥 hE w713276 hK hη w018422 x.1 x.2 (hl _ x.1.2) (hc x.2) (fun l m => by rw [w433116]; positivity)
      (by
        rw [w433116]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => parts x
  have norm : v489398 η w w = v489398 η b w + ∑ x, v489398 η (P x) w := by
    nth_rw 1 [hw]
    rw [w436946, w912108]
  have deg : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * v489123 η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * v489123 η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have w459039 := w461052 𝒥 (w418397 hE w713276 s) Finset.univ b P h
  rw [← hw] at w459039
  have := w825715 𝒥 hE w713276 hb w T s
  rw [norm, mul_add]
  linarith

theorem w252958 (hη : 0 < η) (w018422 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : w903466.w225675 (𝒥.comb E (w946033 η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (w319049 𝒥 hE (w837667 hη w018422) (w935849 hη w018422) _).trans ?_
  gcongr
  have w757148 : ∑ l : Λ, lo η l ≤ Λ.card * L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (w761320 hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left w757148 (by positivity))
  simp only [Fintype.sum_prod_type, w946033, NNReal.coe_mul, w104780 w018422 fun x hx => (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit hE

theorem w281221 (hη : 0 < η) (w018422 : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ v579514 η x ≤ L) :
    0 ≤ Λ.card * L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (w970058 w018422 (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (w761320 hη (hl x hx).1).trans (hl x hx).2

theorem w266498 {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (w874352 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + H * (m * L)) := by ring
    _ ≤ 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + k * (n * (S * (m * L))) * (m * L)) := by gcongr
    _ = 2 * n * k * ((2 + 2 * n) * m + n * S * m ^ 2) * L ^ 2 := by ring
    _ ≤ 2 * n * k * ((2 + 2 * n) * (m + 1) ^ 2 + n * S * (m + 1) ^ 2) * L ^ 2 := by
      gcongr <;> nlinarith
    _ = _ := by ring

end w357961.w075803.w550942
