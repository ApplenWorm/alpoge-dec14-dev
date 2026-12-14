module
public import P.M25680
import P.M51206
import P.M74056
import P.M18102
import P.M33164
import P.M42796
import P.M76719
import P.M04957
import P.M63189
import P.M74183
import P.M62551

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w180219

theorem w405654 {x a b : ℝ} (hx : 100 ≤ x) (ha : a ≤ 4 * x ^ 5) (hb : b ≤ x ^ 2) :
    a + b ≤ x ^ 9 - x ^ 8 := by
  have hx0 : 0 ≤ x := by linarith
  have step : ∀ m : ℕ, 100 * x ^ m ≤ x ^ (m + 1) := fun m => by
    rw [pow_succ]
    nlinarith [pow_nonneg hx0 m]
  have h2 : 100 * x ^ 2 ≤ x ^ 3 := step 2
  have h3 : 100 * x ^ 3 ≤ x ^ 4 := step 3
  have h4 : 100 * x ^ 4 ≤ x ^ 5 := step 4
  have h5 : 100 * x ^ 5 ≤ x ^ 6 := step 5
  have w911673 : 100 * x ^ 6 ≤ x ^ 7 := step 6
  have h7 : 100 * x ^ 7 ≤ x ^ 8 := step 7
  have w376869 : 100 * x ^ 8 ≤ x ^ 9 := step 8
  have hp : 0 ≤ x ^ 2 := pow_nonneg hx0 2
  linarith

theorem v708517 {T A : ℝ} {c₁ k : ℕ} (hT : 2 ≤ T) (hA : A ≤ T * (T ^ (20 * c₁) + 1)) (hk : 20 * c₁ + 2 ≤ k) :
    A ≤ T ^ k := by
  have w857782 : 1 ≤ T := by linarith
  have h1 : 1 ≤ T ^ (20 * c₁) := one_le_pow₀ w857782
  have h2 : T * (T ^ (20 * c₁) + 1) ≤ T ^ (20 * c₁ + 2) := by
    rw [pow_add, pow_two]
    have h3 : T ^ (20 * c₁) * 2 ≤ T ^ (20 * c₁) * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h4 : 0 ≤ T * (T ^ (20 * c₁) * T - T ^ (20 * c₁) - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact hA.trans (h2.trans (pow_le_pow_right₀ w857782 hk))

end w180219

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w600696

theorem w145944 [NeZero w.m0] (D : w656129 w c c₁ k κ w255117 w875734) (hc₁ : 1 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) {s : w816080}
    (hT : s.T = D.w454187.T) (J : ∀ α, w.w464112 s (D.M α) (fun τ' => (w148808 D.σ (D.g.w368565 (D.iA α) (D.w563421 α)) ((D.w785716 α).w924992 (D.iA α)) τ').w321324))
    (X : κ × Fin D.N → w131897 → w778835 w.D w875734) (hX : w369767 (fun o i => X i o)) :
    w521195 (w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X) ⊞₂ w851296 w.W (fun o i => D.w170613 X i o)) ∧ (w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X) ⊞₂ w851296 w.W (fun o i => D.w170613 X i o)).v463997 = 0 ∧
      v050344 (fun o i => X i o) (w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X) ⊞₂ w851296 w.W (fun o i => D.w170613 X i o)) ∧
      w225675 (w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X)) ^ 2 + H (fun o i => D.w170613 X i o) ≤ D.w454187.T ^ 9 - D.w454187.T ^ 8 := by
  classical
  have w598021 : ∀ i, w369767 (X i) := (w834876.mp hX).1
  have w004919 : ∀ α, w255117 α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.w387922 α]
    simp only [w656129.M, w656129.N₀]
    ring
  have hmid : ∀ i : κ × Fin D.N, w369767 (w998654 D X i) := fun i =>
    w063112.w812984 (w966404 (w004919 i.1) (D.w228705 i.1) (w598021 i))
  have w906528 : ∀ i : κ × Fin D.N, w704569 (w998654 D X i) (fun o i => X i o) := fun i o o' h => by
    show w645413 w.m0 (D.M i.1) (X i o) = w645413 w.m0 (D.M i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have w027474 : w704569 (fun o i => D.w170613 X i o) (fun o i => X i o) := fun o o' h => by
    funext i
    show w521362 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o) = w521362 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o')
    rw [show X i o = X i o' from congrFun h i]
  have w817921 : Loc (fun o i => D.w170613 X i o) := hX.1.w966344 w027474
  have hk' : ∀ i : κ × Fin D.N, v050344 (w998654 D X i) (w.w713064 (J i.1) (w998654 D X i)) ∧ w521195 (w.w713064 (J i.1) (w998654 D X i)) :=
    fun i => (w471628 w.tov166225 (w998654 D X i)).w381257 fun τ' _ =>
      ⟨(w178017.w223076.w228972 w (J i.1 τ').tow223076).eqv.v062926 (hmid i),
        (w178017.w223076.w228972 w (J i.1 τ').tow223076).w252960 _ (hmid i)⟩
  have hY : w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X) ∈ w816920 w.tov166225 (fun o i => X i o) :=
    (w471628 w.tov166225 (fun o i => X i o)).w381257 fun i _ => ⟨(hk' i).1.mono (w906528 i), (hk' i).2⟩
  have hR : w851296 w.W (fun o i => D.w170613 X i o) ∈ w816920 w.tov166225 (fun o i => X i o) :=
    ⟨(w866599 w817921).mono w027474, w386961 w817921⟩
  have hS := (w471628 w.tov166225 (fun o i => X i o)).box _ hY _ hR
  refine ⟨hS.2, hS.2.v463997, hS.1, ?_⟩
  set T : ℝ := D.sc.T with w954161
  have w879478 : (100 : ℝ) ≤ T := D.sc.w487912
  have w630199 : D.w454187.T = T ^ k := D.w717015.2.2.2.2.1
  have hT' : D.sc'.T = T ^ 20 := D.inner'.2.2.2.2.1
  set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hd
  have w811978 : d = (Fintype.card w.D : ℝ) := by
    rw [hd]
    norm_cast
    rw [w.v462080]
    convert IsGalois.card_aut_eq_finrank ℚ L
    exact Nat.card_eq_fintype_card.symm
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have : 0 < Fintype.card w.D := by rw [w.v462080]; exact Module.finrank_pos
    exact_mod_cast this
  have w336675 : 1 ≤ w.w809109 := hD1.trans w.w284840
  have w958299 : d ≤ T := by
    rw [w811978]
    exact w.w284840.trans ((le_self_pow₀ w336675 (by norm_num)).trans D.w654594.2.2.2)
  have w579870 : 0 ≤ d := by rw [w811978]; linarith
  set A : ℝ := (Fintype.card (κ × Fin D.N) : ℝ) with hA
  have w671926 : 0 ≤ A := Nat.cast_nonneg _
  have w010422 : A ≤ T ^ k := by
    refine w180219.v708517 (by linarith) ?_ hk
    rw [hA, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hN : (D.N : ℝ) ≤ T ^ (20 * c₁) + 1 := by
      have := D.w880545
      rw [hT', ← pow_mul] at this
      exact this
    exact mul_le_mul D.card_le hN (Nat.cast_nonneg _) (by linarith)
  have w117546 : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  set x : ℝ := D.w454187.T with hx
  have w117650 : (100 : ℝ) ≤ x := D.w454187.w487912
  have w941848 : s.T = x := hT
  have w981415 : w225675 (w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X)) ≤ A * (d * (2 * √x)) := by
    unfold w178017.w551967
    refine (w959298.w954858 w _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => w231883.w148319 w (J i.1) (hmid i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w941848]
  have hsq : w225675 (w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X)) ^ 2 ≤ 4 * x ^ 5 := by
    have h0 := w603083 (w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X))
    have h1 : w225675 (w.w551967 (fun i : κ × Fin D.N => J i.1) (w998654 D X)) ^ 2 ≤ (A * (d * (2 * √x))) ^ 2 :=
      pow_le_pow_left₀ h0 w981415 2
    have hsx : (√x) ^ 2 = x := Real.sq_sqrt (by linarith)
    have hAx : A ≤ x := by rw [w630199]; exact w010422
    have hdx : d ≤ x := by rw [w630199]; exact w958299.trans w117546
    have h2 : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * x := by
      have e : (A * (d * (2 * √x))) ^ 2 = 4 * (A ^ 2 * d ^ 2) * (√x) ^ 2 := by ring
      rw [e, hsx]
    have h3 : A ^ 2 * d ^ 2 ≤ x ^ 2 * x ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ w671926 hAx 2) (pow_le_pow_left₀ w579870 hdx 2) (by positivity) (by positivity)
    have h4 : 4 * (A ^ 2 * d ^ 2) * x ≤ 4 * (x ^ 2 * x ^ 2) * x := by
      have : 0 ≤ x := by linarith
      nlinarith
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 4 * (x ^ 2 * x ^ 2) * x := h4
      _ = 4 * x ^ 5 := by ring
  have hcard : ∀ α : κ, Real.log (Fintype.card (D.w130799 α)) ≤ D.z := by
    intro α
    have hc : Fintype.card (D.w130799 α) ≤ w875734 ^ Fintype.card w.D := by
      have e1 : Fintype.card (D.w130799 α) = (D.v₁ * D.v' α * w.m0) ^ Fintype.card w.D := by
        simp only [w656129.w130799, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      rw [e1]
      apply Nat.pow_le_pow_left
      have w713750 : w875734 = w.m0 * D.M α * D.v₁ * D.v' α := (D.w228705 α).trans (by rw [w004919 α])
      have hM : 1 ≤ D.M α := NeZero.one_le
      calc D.v₁ * D.v' α * w.m0 = D.v₁ * D.v' α * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' α * w.m0 * D.M α := Nat.mul_le_mul_left _ hM
        _ = w.m0 * D.M α * D.v₁ * D.v' α := by ring
        _ = w875734 := w713750.symm
    have hpos : (0 : ℝ) < Fintype.card (D.w130799 α) := by exact_mod_cast Fintype.card_pos
    calc Real.log (Fintype.card (D.w130799 α)) ≤ Real.log ((w875734 : ℝ) ^ Fintype.card w.D) :=
          Real.log_le_log hpos (by exact_mod_cast hc)
      _ = (Fintype.card w.D : ℝ) * Real.log w875734 := by rw [Real.log_pow]
      _ ≤ D.z := D.w664846
  have hH : H (fun o i => D.w170613 X i o) ≤ A * T := by
    refine (w883580.w340130 w817921).trans ?_
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun i _ => by positivity)]
    calc ∑ i : κ × Fin D.N, Real.log (Fintype.card (D.w130799 i.1)) ≤ ∑ _i : κ × Fin D.N, T :=
          Finset.sum_le_sum fun i _ => (hcard i.1).trans D.w687568
      _ = A * T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w775326 : H (fun o i => D.w170613 X i o) ≤ x ^ 2 := by
    refine hH.trans ?_
    have hAx : A ≤ x := by rw [w630199]; exact w010422
    have w318454 : T ≤ x := by rw [w630199]; exact w117546
    rw [pow_two]
    exact mul_le_mul hAx w318454 (by linarith) (by linarith)
  exact w180219.w405654 w117650 hsq w775326

end w600696
end w883580.Field.v690086
