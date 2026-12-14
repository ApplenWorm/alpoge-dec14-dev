module
public import P.M74610
public import P.M10891
import P.M24890
import P.M98102
import P.M42796
import P.M87564
import P.M05796
import P.M25131
import P.M51302
import P.M12300
import P.M03228
import P.M88122
import P.M05780
public import P.M07769

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem w753072 (w : w178017 L) {ω : v052466} {n : ℕ} {T w139207 w838590 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (w501155 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, w849085 n (b i)) (w015969 : 1 ≤ w139207)
    (w536209 : ∀ i m μ, (b i m μ : ℝ) ≤ w139207) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < w838590)
    (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), w501155) m μ ≤ b (none, w501155) m μ ∧
      b (none, w501155) (m + 1) μ ≤ b (some (.inr j), w501155) m μ) {k : ℕ} (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≠ 0 → μ ≤ w139207 ∧
      2 * μ / k ≤ (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ∧
      (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ w501155 → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.w231743 ω) (w916902 : w.w809109 ≤ T)
    (w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n), w.w356504 P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (w463900 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (w968356 : ω.w953472 ε fun P => Function.Injective (fun v => (cN v : ZMod P)))
    (D : w904492.v999155 w.W.M k) (hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.w152852 (D.z v)) (hD : ∀ v, w.v319926 (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n τ E V → dist (w.v040221 P (D.z v)) (w.v886128.v896483 P n b
        (w026286 E (none, w501155) (some (.inr j), w501155) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {w535294 : ℝ} {x : w.W.M.F} (hx₀ : x.v463997 = 0) (hxA : w.v090508 x R B e)
    (hx : ω.w953472 w535294 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n τ E' V →
      dist (w.v040221 P x) (w.v886128.v896483 P n (b ∘ Equiv.swap (none, w501155) (some (.inr j), w501155)) E') ≤ e)
    (hε : w535294 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (w242877 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 (1, 0)).w219048) x ≤ 3 * (e₁ + e) + 2 * w139207 * T / k + 10 := by
  classical
  have w307974 : PLift ((((k : ℝ) + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) := ⟨hΛ⟩
  clear hΛ
  have w532320 : 0 < k := by omega
  have w942730 : (0 : ℝ) < k := by exact_mod_cast w532320
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.w488754 (hfin ⟨0, w532320⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have w221876 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, w532320⟩)
  have w404670 : 0 ≤ T := by linarith only [hT]
  have w970408 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    rw [Fintype.card_option]; push_cast; linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (σ₀ ⊕ σ₁))]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w623329 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hcard, w970408, hD1]
  have w336675 : 1 ≤ w.w809109 := hD1.trans w.w284840
  have w439582 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hG : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
      rw [w.v462080]
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod]
    push_cast
    rw [hG]
    linarith only [hcard]
  set w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => w025540 (((cN v : ℤ)) : 𝓞 L) with w101753
  set w283858 : ℕ := Finset.univ.sup D.R with w201026
  have w766457 : ∀ v, D.R v ≤ w283858 := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => (((cN v : ℤ) : L) : OnePoint L) with hnd
  have w462963 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set w277309 : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with w851684
  have w904699 : ∀ v, w277309 (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [w851684, dif_pos hex]
    rw [w462963 hex.choose_spec]
  have w557112 : ∀ v, (w858857 v).det = 1 := by
    intro v
    simp [w101753, w025540, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0 := by
    intro v v' w920957
    simp only [w101753]
    rw [w100199]
    intro h
    apply w920957
    apply hc
    have h' : ((cN v - cN v' : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by simpa using h
    have := Int.cast_injective h'
    omega
  set Hn : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with w691000
  have w220145 : 1 ≤ Hn := by omega
  have w420170 : ∀ v, |((cN v : ℤ) : ℝ)| + 1 ≤ Hn := by
    intro v
    have hle : (cN v).natAbs ≤ Finset.univ.sup (fun v => (cN v).natAbs) :=
      Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)
    rw [w691000]
    push_cast
    rw [← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
    have : ((cN v).natAbs : ℝ) ≤ (Finset.univ.sup (fun v => (cN v).natAbs) : ℕ) := by exact_mod_cast hle
    linarith
  have hH : ∀ v i i', NumberField.house ((w858857 v i i' : 𝓞 L) : L) ≤ Hn := fun v i i' =>
    (w924101 (cN v) i i').trans (w420170 v)
  have w009175 : (1 : ℝ) ≤ Hn := by exact_mod_cast w220145
  have hp₁ : NumberField.house (((1 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact w009175
  have hp₂ : NumberField.house (((0 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hoff : ∀ v, w858857 v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + w858857 v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2 ≠ 0 := by
    intro v
    simp [w101753, w025540]
  have w349156 : ∀ v, w546321 (algebraMap (𝓞 L) L) (w858857 v) (w904492.v749107 (nd v)) = 0 := by
    intro v
    simp [w546321, w101753, w025540, hnd, w904492.v749107]
  have w471141 : ∀ v, w.w152852 (w277309 (nd v)) := fun v => by rw [w904699]; exact hfin v
  have w264578 : ∀ v, w904492.w327685 (w277309 (nd v)) w283858 := fun v => by rw [w904699]; exact (D.int v).mono (w766457 v)
  obtain ⟨hFf, w617340, w115941, w336717, w182489, w338034, w602152⟩ := w372811 w w858857 w557112 hap w220145 hH (p := (1, 0))
    isCoprime_one_left hp₁ hp₂ hoff nd w349156 w277309 w471141 w264578 OnePoint.infty (by simp [w904492.v749107])
  have w184031 := w987424 w w858857 w557112 hap w220145 hH (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left
    (by simpa using hoff) nd w349156 w277309 w471141 w264578 OnePoint.infty (by simp [w904492.v749107])
  set F := w029595 nd w277309 w283858 OnePoint.infty with w517647
  have w620752 : D.v565840.v892529 (1, 0) = F := by
    rw [w517647]
    unfold w029595
    rw [w009761 D (Finset.univ.image nd) w277309 w283858 nd (by simp)
      (fun v => by rw [w387493 D (algebraMap (𝓞 L) L) (w858857 := w858857) (fun v => hg v) v]; exact w349156 v)
      (fun v => (w904699 v).symm) w766457]
    rfl
  rw [w620752]
  have w223526 : (w283858 : ℝ) ≤ R := by
    obtain ⟨v, -, w573381⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, w532320⟩, Finset.mem_univ _⟩ D.R
    have e : (w283858 : ℝ) = D.R v := by rw [w201026, w573381]
    rw [e]
    exact hR v
  have w834194 : Real.log Hn ≤ T := by
    obtain ⟨v, -, w573381⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, w532320⟩, Finset.mem_univ _⟩ (fun v => (cN v).natAbs)
    have e : (Hn : ℝ) = 1 + |(cN v : ℝ)| := by
      rw [w691000, w573381]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact w463900 v
  set w421579 : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with w935674
  have w827815 : PLift (w421579 ^ 10 ≤ ω.Λ) := w307974
  have w355498 : (0 : ℝ) ≤ w283858 := Nat.cast_nonneg _
  obtain ⟨w215012, w745081, hBS, w079252, w132534⟩ : 300 ≤ w421579 ∧ (k : ℝ) + T + R + B + 1 ≤ w421579 ∧ (k : ℝ) * B ≤ w421579 ∧
      (k : ℝ) * w283858 ≤ w421579 ∧ 2 * R + 1 ≤ w421579 := w969321 (by exact_mod_cast hk) w221876 hB0 hT w223526
  clear_value w421579
  clear w935674
  have w871604 : 0 < w421579 := lt_of_lt_of_le (by norm_num) w215012
  have hS1 : (1 : ℝ) ≤ w421579 := by linarith only [w215012]
  have hTS : T ≤ w421579 := by linarith only [w745081, w578897, w221876, hB0]
  have w596815 : w.w809109 ≤ w421579 := w916902.trans hTS
  have w154208 : (Fintype.card w.D : ℝ) ≤ w421579 := w623329.trans hTS
  have w881833 : ∑ v, w.v319926 (w277309 (nd v)) ≤ k * B := by
    calc ∑ v, w.v319926 (w277309 (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [w904699]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w740734 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos w009175
  obtain ⟨hL, hL2⟩ := w611336 w740734 w942730 w871604 w834194 w223526 w745081 hB0 w079252 w578897 w221876
  have w774704 : ht ((1, 0) : ℤ × ℤ) = 0 := by simp [ht]
  have hsq : ((k : ℝ) * w283858) ^ 2 ≤ w421579 ^ 2 := pow_le_pow_left₀ (mul_nonneg w942730.le w355498) w079252 2
  have w578794 : w421579 ≤ w421579 ^ 4 := le_self_pow₀ hS1 (by norm_num)
  have hDF : w.v319926 F ≤ 4 * w421579 ^ 4 := by
    have h1 : w.w809109 * ((k : ℝ) * w283858) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * w283858 + 1)) + ht ((1, 0) : ℤ × ℤ)) ≤
        w421579 * w421579 ^ 2 * (2 * w421579) := by
      rw [w774704, add_zero]
      have w823810 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * w283858 + 1)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [w009175])
          (by linarith only [mul_nonneg w942730.le w355498]))
      have ha : w.w809109 * ((k : ℝ) * w283858) ^ 2 ≤ w421579 * w421579 ^ 2 :=
        mul_le_mul w596815 hsq (sq_nonneg _) w871604.le
      exact mul_le_mul ha hL2 w823810 (by positivity)
    have e : w421579 * w421579 ^ 2 * (2 * w421579) = 2 * w421579 ^ 4 := by ring
    have h4 : 0 ≤ w421579 ^ 4 := by positivity
    have hF' := w184031
    linarith only [hF', w881833, hBS, h1, e, w578794, h4]
  have w209920 : v296260 (w.W.M.Sub Unit) = 1 := by
    rw [w322504.w948958]
    exact w.W.mass
  have w192890 : |F.v463997| ≤ k * w283858 := (w617340.w847700 w209920).2
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have w495827 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have w202044 : w.IsRat (κ • F.w219048) (2 * w283858) (4 * w421579 ^ 4) := by
    have h := (Ext.IsRat.w219048 hFf w617340).smul κ
    refine h.mono ?_ ?_
    · rw [w495827, inv_mul_le_iff₀ w942730]
      linarith only [w192890]
    · rw [w495827]
      have w827351 : 0 ≤ w.v319926 F := w.w488754 hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ w578897) w827351
      linarith only [this, hDF]
  have w664245 : w.v090508 (κ • F.w219048) (2 * w283858) (4 * w421579 ^ 4) 0 := ⟨_, w202044, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * w421579) with hK
  have w541066 : 0 < K := by positivity
  have w724919 := w.w597227 hω w336717 w182489 w338034 w541066
  have w062960 : ω.w953472 (1 / 8) fun P => ∀ hP : P ∈ w.w467740, w336717 (w.w526876 P hP) < K := by
    refine v052466.w953472.mono (ω := ω) w724919 ?_ (fun P _ h => h)
    refine w876526 w215012 w827815.down ?_
    have hs0 : 0 ≤ ∑ v, w.v319926 (w277309 (nd v)) := Finset.sum_nonneg fun v _ => w.w488754 (w471141 v)
    have w308160 : 0 ≤ w.w809109 * ((k : ℝ) * w283858) ^ 2 * Real.log (2 * Hn * k * w283858) := by
      rcases Nat.eq_zero_or_pos w283858 with h0 | hpos
      · rw [h0]; simp
      · have w631676 : (1 : ℝ) ≤ w283858 := by exact_mod_cast hpos
        refine mul_nonneg (mul_nonneg (by       linarith only [w336675]) (sq_nonneg _)) (Real.log_nonneg ?_)
        exact one_le_mul_of_one_le_of_one_le    (one_le_mul_of_one_le_of_one_le
          (by linarith only [w009175]) w578897) w631676
    have hX : 2 * (k : ℝ) * w283858 * (∑ v, w.v319926 (w277309 (nd v)) + w.w809109 * ((k : ℝ) * w283858) ^ 2 *
        Real.log (2 * Hn * k * w283858)) ≤ 2 * w421579 * (w421579 + w421579 ^ 4) :=
      w033351 w596815 hsq w871604 w336675 hL w881833 hBS w079252 hs0 w308160
    have w340708 : w421579 ^ 3 ≤ w421579 ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have w966046 : 0 ≤ 2 * (k : ℝ) * w283858 * (∑ v, w.v319926 (w277309 (nd v)) + w.w809109 * ((k : ℝ) * w283858) ^ 2 *
        Real.log (2 * Hn * k * w283858)) := by
      have := w338034 ∅
      rw [Finset.sum_empty] at this
      exact this
    calc (Fintype.card w.D : ℝ) * (2 * (k : ℝ) * w283858 * (∑ v, w.v319926 (w277309 (nd v)) + w.w809109 * ((k : ℝ) * w283858) ^ 2 *
          Real.log (2 * Hn * k * w283858))) ≤ w421579 * (2 * w421579 * (w421579 + w421579 ^ 4)) :=
          mul_le_mul w154208 hX w966046 w871604.le
      _ = 2 * w421579 ^ 3 + 2 * w421579 ^ 6 := by ring
      _ ≤ 20000 * w421579 ^ 6 := by linarith only [w340708, pow_nonneg w871604.le 6]
  have w356233 := v052466.w600634 (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n), w.w356504 P n τ E V →
      dist (w.v040221 P (D.z v)) (w.v886128.v896483 P n b
        (w026286 E (none, w501155) (some (.inr j), w501155) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => w833458 v)
  have w264725 := v052466.w953472.v873474 (ω := ω) (v052466.w953472.v873474 (ω := ω) (v052466.w953472.v873474 (ω := ω) hx w356233) w968356) w062960
  have w418967 : ω.w953472 (w535294 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.v040221 P x) (w.v040221 P (κ • F.w219048)) ≤ e₁ + e + 2 * w139207 * T / k + 1 := by
    refine v052466.w953472.mono (ω := ω) w264725 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, w580464⟩, w860387⟩, w780938⟩
    have w572634 : P ∈ w.w467740 := hω hP
    have h7 := ω.w899016 P hP
    obtain ⟨E, hE⟩ := w058702 P hP
    have w184070 : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun i m μ h =>
      ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (w884369 P hP)⟩
    have w577282 : ∀ v, dist (w.v040221 P (D.z v)) (w.v886128.v896483 P n b
        (w026286 E (none, w501155) (some (.inr j), w501155) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
      fun v => w580464 v (Finset.mem_univ v) E hE
    have w808739 : dist (w.v040221 P x) (w.v886128.v896483 P n (b ∘ Equiv.swap (none, w501155) (some (.inr j), w501155)) E) ≤ e :=
      hxP E hE
    have w904687 : w369767 fun o i => E i o := by convert hE.1
    have hpr := w094034.w116315 w P w572634 h7 hT (hn P hP) j w501155 w439582 b hb w015969 w536209
      w184070 hint hk w328243 E w904687 cN w860387 D.z w577282 x w808739
    have w436637 : ∀ a : ℤ, w.ι P w572634 (a : 𝓞 L) = (a : w637941 P) := fun a => map_intCast _ a
    have w645393 : Function.Injective fun v => ((cN v : ℤ) : w637941 P) := by
      intro a a' h
      apply w860387
      apply (algebraMap (ZMod P) (w637941 P)).injective
      simpa [map_intCast] using h
    set w258507 : Fin k → OnePoint (w637941 P) := fun v => (((cN v : ℤ) : w637941 P) : OnePoint (w637941 P)) with w005494
    have w897370 : Function.Injective w258507 := fun a a' h => w645393 (OnePoint.coe_injective h)
    set z' : OnePoint (w637941 P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, (((cN v : ℤ) : w637941 P) : OnePoint (w637941 P)) = s then w.v040221 P (D.z h.choose) else 0
      with w619208
    have w617029 : ∀ v, z' (w258507 v) = w.v040221 P (D.z v) := by
      intro v
      have hex : ∃ v', (((cN v' : ℤ) : w637941 P) : OnePoint (w637941 P)) = w258507 v := ⟨v, rfl⟩
      simp only [w619208, dif_pos hex]
      rw [w897370 hex.choose_spec]
    have hz' : ∀ v, z' (w258507 v) = w.w420401 (w.w526876 P w572634) (w277309 (nd v)) := by
      intro v
      rw [w617029, w904699, w.w374367 w572634]
    have w146387 : Pairwise fun v v' => (w.w526876 P w572634).1.ι (w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0) ≠ 0 := by
      intro v v' w920957
      show w.ι P w572634 (w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0) ≠ 0
      simp only [w101753]
      rw [w100199, w436637]
      intro h
      apply w920957
      apply w645393
      have h2 : ((cN v : ℤ) : w637941 P) - ((cN v' : ℤ) : w637941 P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h2
    have w376242 : ∀ v, (w.w526876 P w572634).1.ι (w858857 v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 +
        w858857 v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0 := by
      intro v
      show w.ι P w572634 (w858857 v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + w858857 v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0
      simp [w101753, w025540]
    have w446329 : ∀ v, w546321 (w.w526876 P w572634).1.ι (w858857 v) (w904492.v749107 (w258507 v)) = 0 := by
      intro v
      have e0 : w858857 v 0 0 = 1 := by simp [w101753, w025540]
      have e1 : w858857 v 0 1 = -((cN v : ℤ) : 𝓞 L) := by simp [w101753, w025540]
      show w.ι P w572634 (w858857 v 0 0) * ((cN v : ℤ) : w637941 P) + w.ι P w572634 (w858857 v 0 1) * 1 = 0
      rw [e0, e1, map_one, map_neg, w436637]
      ring
    have w287200 : dist (w.w420401 (w.w526876 P w572634) F) (w029595 w258507 z' w283858 OnePoint.infty) ^ 2 ≤
        4 * k * w283858 * w336717 (w.w526876 P w572634) :=
      w602152 (w.w526876 P w572634) w146387 w376242 w258507 w446329 z' hz' OnePoint.infty
        (by show (w904492.v749107 (OnePoint.infty : OnePoint (w637941 P))).1 * w.ι P w572634 0 =
          (w904492.v749107 (OnePoint.infty : OnePoint (w637941 P))).2 * w.ι P w572634 1; simp [w904492.v749107])
    have hint' : ∀ s ∈ Finset.univ.image w258507, w904492.w327685 (z' s) w283858 := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [w617029]
      exact w.w815911 w572634 ((D.int v).mono (w766457 v))
    have hfz : w029595 w258507 z' w283858 OnePoint.infty = w926984 (P : ℕ) (Finset.univ.image w258507) z' OnePoint.infty := by
      unfold w029595
      rw [← w248261 (P : ℕ) _ z' _ hint']
    have w110546 : dist (w.v040221 P F) (w926984 (P : ℕ) (Finset.univ.image w258507) z' OnePoint.infty) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * w283858 * w336717 (w.w526876 P w572634) ≤ 1 / 2 := by
        have h1 := mul_le_mul w079252 (w780938 w572634).le (w182489 (w.w526876 P w572634)) w871604.le
        have e : w421579 * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * w283858 * w336717 (w.w526876 P w572634) = 4 * ((k : ℝ) * w283858 * w336717 (w.w526876 P w572634)) := by ring
        linarith only [h1, e, e2]
      have w850461 := w793166 w287200 h4 dist_nonneg
      rw [w.w374367 w572634, ← hfz]
      exact w850461
    have w641730 : dist (w.v040221 P F) (w.v040221 P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * w139207 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add w110546 hpr)
    have w584416 : v296260 ((w.A.res P).M.Sub Unit) = 1 := by simpa using w414012 (ρ := Unit) (w.A.res P).mass
    have w055123 : ((k : ℝ≥0) • x).w219048 = (k : ℝ≥0) • x := by
      unfold w560912.w219048
      rw [w560912.w064075, hx₀, mul_zero, neg_zero, w560912.w352774]
    have hc1 : dist (w.v040221 P ((k : ℝ≥0) • x)) (w.v040221 P F).w219048 ≤ 1 + (k * e₁ + 2 * w139207 * T + k * e) := by
      rw [← w055123, w.w978571]
      exact (w560912.w473092 w584416 _ _).trans (by rw [dist_comm]; exact w641730)
    have hxk : w.v040221 P x = κ • w.v040221 P ((k : ℝ≥0) • x) := by
      rw [w.w048352, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast w532320.ne'), one_smul]
    rw [w.w048352, w.w978571, hxk, w903466.v039638, w495827]
    have w629873 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w578897
    calc (k : ℝ)⁻¹ * dist (w.v040221 P ((k : ℝ≥0) • x)) (w.v040221 P F).w219048
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * w139207 * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * w139207 * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * w139207 * T / k + 1 := by linarith only [w629873]
  have w333776 : 0 ≤ w535294 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) w968356
  have w359727 : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
  have w951981 : (k : ℝ) * ε + ε ≤ 1 / 2 := by linarith only [hε, w333776, w359727]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [w951981, hε0, w942730]
    obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists (ω := ω) (w833458 ⟨0, w532320⟩) hlt
    obtain ⟨E, hE⟩ := w058702 P hP
    exact dist_nonneg.trans (hQ E hE)
  have hSK : w421579 * K = 1 / 8 := by rw [hK]; field_simp
  have w214987 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w395875 : (Fintype.card w.D : ℝ) * (B + 4 * w421579 ^ 4 + w.w809109 * w421579 * (2 * w421579 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 :=
    w723137 hK w215012 w827815.down w596815 w745081 w578897 w221876 w404670 hS1 w578794 w214987 w154208 w871604
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : w535294 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 4 * w421579 ^ 4 + w.w809109 * w421579 * (2 * w421579 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [w395875, hε, w359727]
  have w337904 := w.w761885 (S := w421579) (K := K) (δ := 1 / 4) hxA w664245 (by norm_num)
    (by linarith only [w132534, w221876]) (by linarith only [w132534, w223526, w221876]) w541066 ω hω w418967 hε'
  have w896916 : Real.sqrt (8 * w421579 * K) = 1 := by
    have e : 8 * w421579 * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [w896916] at w337904
  rw [dist_comm]
  linarith only [w337904, he₁, he0]

end w883580.Field.v690086
