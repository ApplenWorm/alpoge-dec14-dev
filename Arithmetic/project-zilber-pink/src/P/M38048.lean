module
public import P.M64671
import P.M98421
import P.M78575
import P.M25131
import P.M87313
import P.M00286

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w947146

private theorem w741341 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, w025540 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [w025540], by omega⟩
  · exact ⟨-c, by simp [w025540], by simp⟩
  · exact ⟨0, by simp [w025540], by omega⟩
  · exact ⟨1, by simp [w025540], by omega⟩

private theorem w361188 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def w482683 (w : w178017 L) {k : ℕ} (cN : Fin k → ℤ) (D : w904492.v999155 w.W.M k)
    (hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.w152852 (D.z v)) (hk : 1 ≤ k) :
    w.w555175 k where
  tov999155 := D
  w858857 v := w025540 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [w025540, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := w741341 (L := L) (cN v) i l
    rw [hx, w361188]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

private theorem w099896 (w : w178017 L) {ω : v052466} {k : ℕ} (E : w.w555175 k) {T R B : ℝ} (hT : 100 ≤ T) (hk : 3 ≤ k)
    (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (E.R v : ℝ) ≤ R) (hD : ∀ v, w.v319926 (E.z v) ≤ B)
    (w916902 : w.w809109 ≤ T) (w643909 : (Fintype.card w.D : ℝ) ≤ T) (w014067 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2))
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * w250505 w E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have w532320 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have w110641 : 500 ≤ X := by rw [hX]; nlinarith only [w532320, hS]
  have w035229 : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have w018205 : T ≤ X := by
    have := w035229 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, w532320, hT]
  have w012985 : (k : ℝ) ≤ X := by
    have := w035229 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have w835017 : (0 : ℝ) ≤ (E.w492462 : ℝ) := Nat.cast_nonneg _
  have w181890 : (E.w492462 : ℝ) ≤ X := by
    have h1 : (E.w492462 : ℝ) ≤ k * R := by
      unfold w904492.v999155.w492462
      push_cast
      calc ∑ v, (E.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (w035229 R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have w886503 : ∑ v, w.v319926 (E.z v) ≤ X := by
    have h1 : ∑ v, w.v319926 (E.z v) ≤ k * B := by
      calc ∑ v, w.v319926 (E.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (w035229 B hB0 (by linarith only [hR1, hT]))
  have w119855 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have w700731 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [w119855]) w014067
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) w018205 2
    linarith only [h1, h2, h3, w012985]
  have w007632 : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) := by
    rcases eq_or_lt_of_le w835017 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.w492462 : ℝ) := by
        have : 0 < E.w492462 := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, w119855])
  have w859586 : Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le w835017 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [w119855])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, w700731, w181890, w110641]
  have w966046 : 0 ≤ X := by linarith only [w110641]
  have w671926 : 0 ≤ (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) := by positivity
  have hA : (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left w859586 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w835017 w181890 2) (by positivity))
  have w970366 : w.w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right w916902 w671926
    have h2 := mul_le_mul w018205 (show (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) w671926 w966046
    linarith only [h1, h2]
  have hI : ∑ v, w.v319926 (E.z v) + w.w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [w970366, w886503]
  have hE : w250505 w E = 2 * (E.w492462 : ℝ) * (∑ v, w.v319926 (E.z v) +
      w.w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.w492462 : ℝ))) := rfl
  have hB1 : w250505 w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.w492462 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.w492462 : ℝ) ≤ 2 * X by linarith only [w181890])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have w214987 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w347809 : (Fintype.card w.D : ℝ) * w250505 w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 w214987).trans
      (mul_le_mul_of_nonneg_right (w643909.trans w018205) (by positivity))
  have w120189 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have w128852 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [w110641]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, w128852, w110641]
  have w557485 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [w110641]) (by norm_num)
  rw [div_le_iff₀ ω.w077387]
  linarith only [w347809, w120189, w557485, hΛ]

end w947146

variable {w : w178017 L} {ω : v052466} {n : ℕ} {T w139207 w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {w501155 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L}
  {cN : Fin k → ℤ} {D : w904492.v999155 w.W.M k}

open Classical in
theorem w498027 (hI : w450954 w ω n T w139207 w838590 τ w453407 ε e₁ R B j w501155 b k V cN D) :
    (k : ℝ) ^ 2 * w808611 n b - 2 * k * w217650 n (b (none, w501155)) (b (some (.inr j), w501155)) -
        w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have w532320 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 ≤ B := le_trans (w.w488754 (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have w515693 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have w214987 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w643909 : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, w515693, w214987]
  have w869689 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have w906234 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [w869689, mul_comm]
    exact hI.hcard
  set E := w947146.w482683 w cN D hI.hg hI.hfin (by omega) with w730890
  have w014067 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (hI.w463900 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have w647923 : 2 * (Fintype.card w.D : ℝ) * w250505 w E / ω.Λ ≤ 1 / 4 :=
    w947146.w099896 w E hT hk (by nlinarith only [hI.w065041]) hB0 hI.hR hI.hD hI.w916902 w643909 w014067 hI.hΛ
  have w937145 := ω.w600634 (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.w833458 v
  have w531659 : ε + ∑ _v : Fin k, ε + 2 * (Fintype.card w.D : ℝ) * w250505 w E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, w647923, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, w647923, h0]
  obtain ⟨P, w572634, ⟨hinj, w580464⟩, w071020⟩ :=
    v052466.w953472.exists ω (v052466.w953472.v873474 ω (v052466.w953472.v873474 ω hI.w968356 w937145)
      (w883580.Field.v690086.w232938 w ω hI.hω E).2) w531659
  have w140879 : P ∈ w.w467740 := hI.hω (Finset.mem_coe.2 w572634)
  have w134757 : 7 ≤ (P : ℕ) := ω.w899016 P w572634
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨w730869, w515585⟩ := hI.w058702 P w572634
  have w446405 : 0 ≤ e₁ :=
    le_trans dist_nonneg (w580464 ⟨0, by omega⟩ (Finset.mem_univ _) w730869 w515585)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with w690713
  have w376249 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have w874566 : N'.card = k := by
    rw [w690713, Finset.card_image_of_injective _ w376249]
    simp
  have w045394 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.w884369 P w572634)⟩
  have w173605 := w970150 (w.sys P w134757) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), w501155))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)) w.w012600 (by linarith only [hT]) (hI.hn P w572634)
    (by simp) w906234 hI.hb hI.w536209 w045394 hI.hint (by simp [w690713]) (by rw [w874566]; exact hk)
    (by rw [w874566]; exact hI.w328243) (by linarith only [hI.w342570]) w730869 (by convert w515585.1)
  obtain ⟨hcong, hnorm, w459568, -⟩ := w173605
  set x := w839212 (w.sys P w134757) n b w730869 ((none : Option (σ₀ ⊕ σ₁)), w501155)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) with w099048
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (w637941 P) := w357961.w080701.v343061 (P : ℕ)
  let nd : Fin k → OnePoint (w637941 P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp w376249
  have w908846 : ∀ v, w546321 (w.ι P w140879) (E.w858857 v) (w904492.v749107 (nd v)) = 0 := by
    intro v
    simp [nd, ρ, w357961.w080701.v343061, w546321, w904492.v749107, w730890, w947146.w482683, w025540]
  let z : OnePoint (w637941 P) → (w.A.res P).M.F := Function.extend nd (fun v => w.v040221 P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.v040221 P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [w690713, Finset.map_eq_image, Finset.image_image]
    rfl
  have w627932 := w071020 w140879 nd hnd w908846 z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at w627932
  let zc : OnePoint (w637941 P) → (w.core P).W'.M.F := fun t => w072395 x (Function.invFun ρ t)
  let z' : OnePoint (w637941 P) → (w.A.res P).M.F := fun t => (w.core P).v133105 (zc t)
  have w101838 : ∀ v, z' (nd v) = (w.core P).v133105 (x (cN v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).v133105 (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have w980400 : ∀ v, z' (nd v) = w.v886128.v896483 P n b (w026286 w730869 ((none : Option (σ₀ ⊕ σ₁)), w501155)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [w101838, w883580.w178017.w220655 w.v886128 P w134757]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have w354103 : 0 ≤ w139207 := by linarith only [hI.w342570]
  have w404670 : 0 ≤ T := by linarith only [hT]
  have hx0 : w225675 (x 0) ≤ w139207 * T := by
    have hF : (fun o α => w026286 w730869 ((none : Option (σ₀ ⊕ σ₁)), w501155)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => w730869 α o := by
      funext o α
      simp [w026286]
    have h1 := Cone.w555798 (w.sys P w134757) hI.hb (ϱ := w139207.toNNReal) (F := fun o α => w730869 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le w354103).2 (hI.w536209 α 0 μ)) (by convert w515585.1)
    have w961844 : x 0 = Cone.v896483 (w.sys P w134757) n b fun o α => w730869 α o := by
      rw [w099048, w839212, hF]
    rw [w961844]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ w354103]
    refine mul_le_mul_of_nonneg_left ?_ w354103
    have w011886 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul w906234 (hI.hn P w572634) w011886 w404670
      _ = T := Real.sqrt_mul_self w404670
  have hxs : ∀ s, w225675 (x s) ≤ w139207 * T := by
    intro s
    have e : w225675 (x s) = w225675 (x 0) :=
      (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have w626808 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) ≤ k * (w139207 * T) := by
    have h1 := w228926 (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [w686456] at h1
    calc w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) = dist (w926984 (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, w139207 * T := Finset.sum_le_sum fun v _ => by
          rw [w101838]
          show w225675 _ ≤ _
          rw [((w.core P).w870966 (x (cN v)) 0).2]
          exact hxs _
      _ = k * (w139207 * T) := by simp
  have hdist : dist (w926984 (P : ℕ) (N'.map ρ) z s0) (w926984 (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := w228926 _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, w980400 v]
          exact w580464 v (Finset.mem_univ _) w730869 w515585
      _ = k * e₁ := by simp
  have w187101 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) =
      w225675 (w357961.w080701.v812354 (P : ℕ) N' (w072395 x) OnePoint.infty) := by
    have hhom : w926984 (P : ℕ) (N'.map ρ) z' s0 = (w.core P).v133105 (w926984 (P : ℕ) (N'.map ρ) zc s0) :=
      w761758 (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).w553964 Unit)
    rw [hhom, ((w.core P).w870966 _ 0).2]
    rfl
  have w790653 := (w823429 (p := (P : ℕ)) w.w012600 b hI.hb w045394).1
  have w707638 := w564821 (p := (P : ℕ)) w.w012600 (b ((none : Option (σ₀ ⊕ σ₁)), w501155))
    (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)) (hI.hb _) (hI.hb _) (w045394 _) (w045394 _)
  have w032394 : 0 ≤ w400455 w139207 T w453407 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold w400455 w176568
    positivity
  have hL : (k : ℝ) ^ 2 * w808611 n b - 2 * k * w217650 n (b ((none : Option (σ₀ ⊕ σ₁)), w501155))
      (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)) ≤ w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := w459568 OnePoint.infty
    rw [w874566, w790653, w707638, ← w187101] at h
    exact h
  have w177318 : w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ w225675 (D.v565840.v892529 (0, 1)) ^ 2 + 1 := w627932
  have ha0 : 0 ≤ w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) := w603083 _
  have w741467 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) ≤ w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (w926984 (P : ℕ) (N'.map ρ) z' s0) (w926984 (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) = dist (w926984 (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) = dist (w926984 (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (w926984 (P : ℕ) (N'.map ρ) z' s0) (w926984 (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have w759457 : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) w446405
  have hsq : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ w225675 (w926984 (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [w741467]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) * (w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (w225675 (w926984 (P : ℕ) (N'.map ρ) z s0))]
  have w818823 : w225675 (w926984 (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (w139207 * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right w626808 w759457
  have hpos : 0 ≤ (k : ℝ) ^ 2 * w139207 * T * (98 * e₁ + 300) := by positivity
  have w056908 : 0 ≤ w139207 ^ 2 * T := by positivity
  unfold w522369
  linarith only [hL, hsq, w818823, w177318, w032394, hpos, w056908]

end w883580.Field.v690086

