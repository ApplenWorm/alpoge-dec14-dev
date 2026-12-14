module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M67785
public import P.M27595
public import P.M18009
public import P.M33401
public import P.M63919
public import P.M38105
public import P.M39468

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem w538312 {T : ℝ} (hT : 1 ≤ T) (Q : σ → ℕ) [∀ α, NeZero (Q α)] (k : ℕ) :
    ∃ Q' : σ → ℕ, (∀ α, NeZero (Q' α)) ∧ (∀ α, (Q α : ℝ) * T ^ k ≤ Q' α) ∧
      ∀ α, Real.log (Q' α) ≤ Real.log (Q α) + k * Real.log T + 1 := by
  have h1 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine ⟨fun α => ⌈(Q α : ℝ) * T ^ k⌉₊, fun α => ⟨?_⟩, fun α =>
    (w920300.w640104.w074436 (h1 α) hT k).1, fun α =>
    (w920300.w640104.w074436 (h1 α) hT k).2⟩
  have := (w920300.w640104.w074436 (h1 α) hT k).1
  have hp : (0 : ℝ) < ⌈(Q α : ℝ) * T ^ k⌉₊ :=
    lt_of_lt_of_le (mul_pos (by linarith [h1 α]) (by positivity)) this
  exact_mod_cast hp.ne'

private theorem w290528 (hT : w841544 sc) : 3 * v670591 sc 1 + 2 * v670591 sc 3 ≤ v670591 sc 4 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  unfold v670591
  have w499652 : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have h5 : (5 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have w754179 : (5 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ (2 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (5 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
        _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * (2 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact w754179.trans (Real.rpow_le_rpow (by positivity) hT.1 (by norm_num))
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (2 / 81 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := by
    rw [← Real.rpow_add w404670]
    norm_num
  rw [hsplit]
  have hp : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := Real.rpow_nonneg w404670.le _
  nlinarith

theorem w987399 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {θ : ℝ≥0} (hθ : θ ≤ 1) (w965683 : (sc.T)⁻¹ ≤ θ)
    (hp : ∀ α m μ, p α m μ ≤ 1) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (w908310 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : w889322 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) ∧
        Nonempty (w.w514595 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.w514595 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : w551197 w sc (q' α) (fun m μ => p α m μ - θ), w464626 ζ)
    (h : w974681 sc p y lo U δ) :
    w974681 sc (fun α m μ => min (p α m μ) θ) (w792382 θ q' y) lo (U - 10 * Real.log sc.T)
      (δ + v670591 sc 4) := by
  intro Q _ hQq w669174 w473444
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w154330 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w404670]
    have := Real.exp_one_lt_d9
    linarith [sc.w487912]
  have w850987 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpos : ∀ (X : σ → ℕ) [∀ α, NeZero (X α)] (α : σ), (0 : ℝ) < X α := fun X _ α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have w974735 : ∀ (X X' : σ → ℕ) (k : ℕ), (∀ α, (X α : ℝ) * sc.T ^ k ≤ X' α) → ∀ α, (X α : ℝ) ≤ X' α :=
    fun X X' k h α => le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)) (h α)
  obtain ⟨Q₀, w853124, w826300, w361301⟩ := w538312 w857782 Q 4
  obtain ⟨Q₁, w257903, w030934, w938977⟩ := w538312 w857782 Q₀ 10
  obtain ⟨Q₂, w443710, w959672, w629865⟩ := w538312 w857782 Q₁ 10
  have w051052 := w974735 _ _ _ w826300
  have w466189 := w974735 _ _ _ w030934
  have w246025 := w974735 _ _ _ w959672
  have w497336 : ∀ α, Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => (w669174 α).2
  have w324322 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    push_cast at w361301; linarith [w361301 α, w497336 α]
  have w787778 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    push_cast at w361301 w938977 w629865; linarith [w361301 α, w938977 α, w629865 α, w497336 α]
  have w629193 : ∀ α, Real.log (Q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₁ α) (w246025 α)).trans (w787778 α)
  have w848088 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₀ α) (w466189 α)).trans (w629193 α)
  have w787671 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (w669174 α).1.trans (Real.log_le_log (hpos Q α) (w051052 α))
  have w563945 : ∀ α, lo ≤ Real.log (Q₁ α) := fun α =>
    (w787671 α).trans (Real.log_le_log (hpos Q₀ α) (w466189 α))
  have w879622 : ∀ α, lo ≤ Real.log (Q₂ α) := fun α =>
    (w563945 α).trans (Real.log_le_log (hpos Q₁ α) (w246025 α))
  have w711714 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (w051052 α)
  have w571554 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₁ α := fun α => (w711714 α).trans (w466189 α)
  have w845751 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => (w571554 α).trans (w246025 α)
  have w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [w497336 α]
  have w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [w848088 α]
  have w406542 : ∀ α, Real.log (Q₁ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [w629193 α]
  have w435889 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [w787778 α]
  have w992674 := hex Q hQq (fun α => ⟨(w669174 α).1, by linarith [w497336 α]⟩)
  have E₀ := hex Q₀ w711714 (fun α => ⟨w787671 α, w848088 α⟩)
  have E₁ := hex Q₁ w571554 (fun α => ⟨w563945 α, w629193 α⟩)
  have E₂ := hex Q₂ w845751 (fun α => ⟨w879622 α, w787778 α⟩)
  let w585613 : ∀ α, w.w514595 sc (Q₀ α) (p α) := fun α => Classical.choice (E₀ α).1
  let w645445 : ∀ α, w.w514595 sc (Q₀ α) (fun m μ => min (p α m μ) θ) := fun α => Classical.choice (E₀ α).2.1
  choose ζ hζ using fun α => w985539 hT (w002768 α) (w585613 α)
  choose w872185 w124710 using fun α => w985539 hT (w002768 α) (w645445 α)
  choose w595952 w681382 using fun α => w985539 hT (w002768 α) (Classical.choice (E₀ α).2.2.1)
  choose w791017 w446229 using fun α => w985539 hT (w869645 α) (Classical.choice (w992674 α).2.2.1)
  choose w704485 w400598 using fun α => w985539 hT (w002768 α) (Classical.choice (E₀ α).2.2.2.1)
  choose w262807 w765011 using fun α => w985539 hT (w002768 α) (Classical.choice (E₀ α).2.2.2.2.1)
  choose w772550 w809160 using fun α => w985539 hT (w002768 α) (Classical.choice (E₀ α).2.2.2.2.2)
  have w752278 := w453285 w965683 hθ hT hσ ζ w872185 w791017 w595952 (fun α => (hζ α).2) (fun α => (w124710 α).2)
    (fun α => (w446229 α).2) (fun α => (w681382 α).2) w704485 w262807 w772550 (fun α => (w400598 α).2) (fun α => (w765011 α).2)
    (fun α => (w809160 α).2) w826300 w030934 w406542 (fun α => ⟨(E₁ α).1, (E₁ α).2.1, (E₁ α).2.2.1⟩)
    (fun α => ⟨(E₁ α).2.2.2.1, (E₁ α).2.2.2.2.1, (E₁ α).2.2.2.2.2⟩) Q₂ w959672 w435889 (fun α => (E₂ α).2.1)
  have w058010 : (w889322.v361912 fun α => (ζ α).tow889322) = w889322.v361912 fun α => (w585613 α).tow223076.tow889322 := by
    congr 1; funext α; exact (hζ α).1
  have em : (w889322.v361912 fun α => (w872185 α).tow889322) = w889322.v361912 fun α => (w645445 α).tow223076.tow889322 := by
    congr 1; funext α; exact (w124710 α).1
  rw [w058010, em] at w752278
  have hST : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => w002768 α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg w404670.le _)
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have w463283 : (Fintype.card σ : ℝ) ≤ sc.T := hσ.trans w850987
    have w828013 : sc.T ≤ sc.T ^ 3 := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 3 := pow_le_pow_right₀ w857782 (by norm_num)
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
      rw [this]; nlinarith [sc.w487912]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have w826017 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    (hq α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)) (hQq α))
  have w998391 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _)) (hQq α)
  have hJ₀ := h Q₀ w711714 (fun α => ⟨w787671 α, w324322 α⟩) w585613
  have hle := w920300.w065464.w360894 hT hσ w002768 w585613 y hST hτ1 hq w826017 θ hJ₀
  have w400025 := w257263 hle w752278
  have hb := w920300.w949905.w319290 hT (M := (Fintype.card σ : ℝ)) (by positivity) hσ (by positivity) le_rfl
    w404670.le le_rfl
  have hA : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * w176568 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.w126749])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hB : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.w126749])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have h₀ : Le w961946 (w889322.v361912 fun α => (w645445 α).tow223076.tow889322) (w792382 θ q' y)
      ((δ + v670591 sc 1 + 2 * v670591 sc 3) * √(Fintype.card σ)) := w879698 w400025 (by nlinarith)
  have hd := w920300.w648824.w975252 hT hσ (w792382 θ q' y) w002768 w645445 h₀ w998391 w826300 w473444
  refine w879698 hd ?_
  have := w290528 hT
  have w630804 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  nlinarith

end w920300.w648824
