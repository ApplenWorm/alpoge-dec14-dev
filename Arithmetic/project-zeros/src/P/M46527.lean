module

public import P.M04396
public import P.M08298
import P.M67785
import P.M18009
import P.M50375
import P.M63307
import P.M74597
import P.M31377
import P.M65315
import P.M25089

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w857424

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080}

theorem w766600 (hT : w841544 sc) : 4 * v670591 sc 1 + 2 * v670591 sc 3 ≤ v670591 sc 4 := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w404670
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  set u : ℝ := sc.T ^ (1 / 81 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow w857782 (by norm_num)
  have w462571 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 81) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]
    congr 1
    ring
  have e1 : v670591 sc 1 = (u ^ 27)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold v670591
    norm_num
  have w694113 : v670591 sc 3 = (u ^ 3)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold v670591
    norm_num
  have w033666 : v670591 sc 4 = (u ^ 1)⁻¹ := by
    rw [← w462571, ← Real.rpow_neg w735590.le]
    unfold v670591
    norm_num
  have w000959 : sc.T = u ^ 81 := by
    rw [← w462571]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 81 ≤ 3 ^ 81 := pow_le_pow_left₀ (by linarith) hlt.le 81
    have h3 : (3 : ℝ) ^ 81 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have w414016 : sc.T < sc.T :=
      calc sc.T = u ^ 81 := w000959
        _ ≤ 3 ^ 81 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := w404670
    exact lt_irrefl _ w414016
  rw [e1, w694113, w033666, ← inv_pow, ← inv_pow, ← inv_pow]
  set v : ℝ := u⁻¹ with w573381
  have w961853 : 0 ≤ v := by positivity
  have w677075 : v ≤ 1 / 3 := by
    rw [w573381]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hv1 : v ≤ 1 := by linarith
  have w353514 : v ^ 27 ≤ v ^ 3 := pow_le_pow_of_le_one w961853 hv1 (by norm_num)
  have w291978 : v ^ 2 ≤ 1 / 9 := by nlinarith
  have w784574 : v ^ 3 ≤ v / 9 := by
    have := mul_le_mul_of_nonneg_right w291978 w961853
    rw [pow_succ]
    linarith
  rw [pow_one]
  linarith

theorem w157361 (hT : w841544 sc) {δ : ℝ}
    (h0 : 0 ≤ (δ + (v670591 sc 1 + 2 * v670591 sc 3)) / √2 + 2 * v670591 sc 1) :
    (δ + (v670591 sc 1 + 2 * v670591 sc 3)) / √2 + 2 * v670591 sc 1 ≤ δ + v670591 sc 4 := by
  have hk := w766600 hT
  have w344415 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : 1 ≤ √2 := by nlinarith
  have w151058 : √2 ≤ 3 / 2 := by nlinarith
  set x : ℝ := δ + (v670591 sc 1 + 2 * v670591 sc 3) with hx
  set z : ℝ := x / √2 with hz
  have hxz : x = z * √2 := by rw [hz]; field_simp
  have w147078 : -(2 * v670591 sc 1) ≤ z := by linarith
  have hm : -(2 * v670591 sc 1) * (√2 - 1) ≤ z * (√2 - 1) := mul_le_mul_of_nonneg_right w147078 (by linarith)
  have he1 : 0 ≤ v670591 sc 1 := by
    unfold v670591
    exact Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hm' : -(v670591 sc 1) ≤ -(2 * v670591 sc 1) * (√2 - 1) := by nlinarith
  have hδ : δ = z * √2 - (v670591 sc 1 + 2 * v670591 sc 3) := by linarith
  rw [hδ]
  nlinarith

instance w424414 {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem w923481 {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : w841544 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (w965683 : (sc.T)⁻¹ ≤ θ) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (w908310 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : w889322 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) ∧
        Nonempty (w.w514595 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.w514595 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (h : w974681 sc p y lo U δ) :
    w974681 sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ)
      (v663963 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (w080701.w546029 _)
        (w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w607383 θ q' y))))) lo
      (U - 10 * Real.log sc.T) (δ + v670591 sc 4) := by
  intro w297251 _ w717004 w996859 J
  classical
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w842866 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
  have w166399 : 0 ≤ v670591 sc 3 := Real.rpow_nonneg (le_trans (by positivity) w404670) _
  obtain ⟨K, hK0, w040200, w938125⟩ := w933446.w819454 hT
  obtain ⟨Q₀, Q', w640784, w970897, hM⟩ := w933446.w059625 hT hq w908310 w297251 w717004 w996859
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨(w640784 α).ne'⟩
  haveI : ∀ α, NeZero (Q' α) := fun α => ⟨(w970897 α).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K) := fun α => ⟨(Nat.mul_pos (w640784 α) hK0).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K * K) := fun α => ⟨(Nat.mul_pos (Nat.mul_pos (w640784 α) hK0) hK0).ne'⟩
  have hlm : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun a b ha hb => by
      push_cast
      exact Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne'
  have hK1 : (1 : ℝ) ≤ K := le_trans w957931 w040200
  have w194647 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.1.trans hUT
  have w348862 : ∀ α, Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.2.2.2.1.trans hUT
  have hlc : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K := fun α => hlm _ _ (w640784 α) hK0
  have w601622 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K + Real.log K := fun α => by
    rw [hlm _ _ (Nat.mul_pos (w640784 α) hK0) hK0, hlc]
  have w551676 : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [hlc]
    linarith [(hM α).2.2.1]
  have w435889 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [w601622]
    linarith [(hM α).2.2.1]
  have w824408 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left w040200 (Nat.cast_nonneg _)
  have w493355 : ∀ α, ((Q₀ α * K : ℕ) : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left w040200 (by positivity)
  have w597378 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α =>
    (hM α).1.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) (w824408 α))
  have w845751 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α =>
    (w597378 α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) (w493355 α))
  have w756739 := hex Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, by linarith [(hM α).2.2.1]⟩)
  have w836753 := hex Q' (fun α => (hM α).2.2.2.1) (fun α => ⟨(hM α).2.2.2.2.1, by linarith [(hM α).2.2.2.2.2.1]⟩)
  have w711582 := hex (fun α => Q₀ α * K) w597378 (fun α => ⟨by rw [hlc]; linarith [(hM α).2.1],
    by rw [hlc]; linarith [(hM α).2.2.1]⟩)
  have w167637 := hex (fun α => Q₀ α * K * K) w845751 (fun α => ⟨by rw [w601622]; linarith [(hM α).2.1],
    by rw [w601622]; linarith [(hM α).2.2.1]⟩)
  choose ζ w664954 hζ using fun α => w985539 hT (w002768 α) (w756739 α).1.some
  choose w872185 w314003 w124710 using fun α => w985539 hT (w002768 α) (w756739 α).2.1.some
  choose w791017 w582485 w446229 using fun α => w985539 hT (w348862 α) (w836753 α).2.2.1.some
  choose w595952 _ w681382 using fun α => w985539 hT (w002768 α) (w756739 α).2.2.1.some
  choose w704485 _ w400598 using fun α => w985539 hT (w002768 α) (w756739 α).2.2.2.1.some
  choose w262807 _ w765011 using fun α => w985539 hT (w002768 α) (w756739 α).2.2.2.2.1.some
  choose w772550 _ w809160 using fun α => w985539 hT (w002768 α) (w756739 α).2.2.2.2.2.some
  have h1 := h Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, (hM α).2.2.1⟩) fun α => (w756739 α).1.some
  have w772288 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α =>
    (hq α).trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) w957931).trans (hM α).2.2.2.1)
  have h2 := w450190.w871883 hT hσ w002768 hq w772288 θ (fun α => (w756739 α).1.some) y h1
  have h3 : w623087 (w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd
      (w607383 θ Q' (w889322.v361912 fun α => (ζ α).tow889322)))))
      (w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w791017 α).tow889322)) (√(∑ _α : σ, v670591 sc 3 ^ 2)) :=
    w450190.w626645 θ (e := fun _ => v670591 sc 3) (fun _ => w166399) fun α Z X' w437781 =>
      w450190.w875487 w965683 hθ hT (w824408 α) (w551676 α) (hM α).2.2.2.2.2.2.1 (w711582 α).1.some
        (w711582 α).2.1.some (w711582 α).2.2.1.some (w711582 α).2.2.2.1.some (w711582 α).2.2.2.2.1.some
        (w711582 α).2.2.2.2.2.some (w493355 α) (w435889 α) (w167637 α).2.1.some (hζ α) (w124710 α) (w446229 α) (w681382 α)
        (w400598 α) (w765011 α) (w809160 α) w437781
  simp only [w664954, w314003, w582485] at h3
  have h4 := w257263 h2 h3
  let w632181 : ∀ s : σ ⊕ σ, w.w514595 sc (Sum.elim Q₀ Q' s)
      (Sum.elim (fun α m μ => min (p α m μ) θ) (fun α m μ => p α m μ - θ) s) := fun s =>
    match s with
    | .inl α => (w756739 α).2.1.some
    | .inr α => (w836753 α).2.2.1.some
  have h5 := w450190.w226529 (Q := Sum.elim Q₀ Q') (fun s => (w632181 s).tow223076.tow889322)
    (w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w607383 θ q' y)))) h4
  have hsum : √(∑ _α : σ, v670591 sc 3 ^ 2) = v670591 sc 3 * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq w166399, mul_comm]
  have hcard : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  set w168685 : ℝ := (δ + (v670591 sc 1 + 2 * v670591 sc 3)) / √2 with w683490
  have hB : δ * √(Fintype.card σ) + v670591 sc 1 * √(Fintype.card σ) + 2 * √(∑ _α : σ, v670591 sc 3 ^ 2) =
      w168685 * √(Fintype.card (σ ⊕ σ)) := by
    rw [hsum, hcard, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), w683490]
    have : √2 ≠ 0 := by positivity
    field_simp
    ring
  have w911673 := w879698 h5 (le_of_eq hB)
  have hσ2 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have w040216 : ∀ s, Real.log ((Sum.elim Q₀ Q' s : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun s => by
    cases s with
    | inl α => exact w002768 α
    | inr α => exact w348862 α
  have w372133 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 4 ≤ w297251 s := fun s =>
    (mul_le_mul_of_nonneg_left w842866 (Nat.cast_nonneg _)).trans (w717004 s)
  have w387969 : ∀ s, (w297251 s : ℝ) * sc.T ^ 4 ≤ ((Sum.elim Q₀ Q' s : ℕ) : ℝ) := fun s => by
    cases s with
    | inl α => exact (hM α).2.2.2.2.2.2.2.1
    | inr α => exact (hM α).2.2.2.2.2.2.2.2
  have h7 := w991946.w358042 hT hσ2 _ w040216 w632181 w911673 w372133 w387969 J
  refine ⟨h7.1, fun A X w611673 => ?_⟩
  have d := h7.2 A X w611673
  have d0 := dist_nonneg.trans d
  rcases (Real.sqrt_nonneg (Fintype.card (σ ⊕ σ) : ℝ)).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero] at d ⊢
    exact d
  · have hnn : 0 ≤ w168685 + 2 * v670591 sc 1 := (mul_nonneg_iff_of_pos_right hpos).mp d0
    exact d.trans (mul_le_mul_of_nonneg_right (w157361 hT hnn) hpos.le)

end w920300.w648824.w857424
