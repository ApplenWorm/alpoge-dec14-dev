module
public import P.M74610
public import P.M10891
import P.M97506
import P.M41732
public import P.M98102
import P.M58106
import P.M05796
import P.M42796
import P.M87564
import P.M25131
import P.M27479
import P.M34954
import P.M12300
import P.M30952
import P.M88122
import P.M51302
import P.M05780
import P.M03228

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem w596095 (w : w178017 L) {ω : v052466} {n : ℕ} {T w139207 w838590 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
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
    (u : 𝓞 L) (hu : ∀ v, w501155 • u ≠ ((cN v : ℤ) : 𝓞 L)) (w225177 : Real.log (1 + NumberField.house (u : L)) ≤ T)
    (w968356 : ω.w953472 ε fun P => Function.Injective (fun v => (cN v : ZMod P)) ∧
      ∀ v, w.w293067 P 1 (w501155 • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)))
    (D : w904492.v999155 w.W.M k) (hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.w152852 (D.z v)) (hD : ∀ v, w.v319926 (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n τ E V → dist (w.v040221 P (D.z v)) (w.v886128.v896483 P n b
        (w026286 E (none, w501155) (some (.inr j), w501155) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : w131897 → 𝓞 L} {τ₀ τ' w535294 : ℝ} (w846249 : Loc V₀)
    (w036344 : v780494 (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.W.M.F} (hx₀ : x.v463997 = 0) (hxA : w.v090508 x R B e)
    (hx : ω.w953472 w535294 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) →
      dist (w.v040221 P x) (w.v886128.v896483 P n b E') ≤ e)
    (hε : w535294 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (w242877 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 (((w501155 • u : 𝓞 L) : L), 1)).w219048) x ≤ 3 * (e₁ + e) + 2 * w139207 * T / k + 10 := by
  classical
  have w532320 : 0 < k := by omega
  have w942730 : (0 : ℝ) < k := by exact_mod_cast w532320
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.w488754 (hfin ⟨0, w532320⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have w221876 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, w532320⟩)
  have w404670 : 0 ≤ T := by linarith only [hT]
  set a : 𝓞 L := w501155 • u with ha
  set w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => w025540 ((cN v : ℤ) : 𝓞 L) with w101753
  have w023342 : ∀ v, w858857 v 0 0 = 1 ∧ w858857 v 0 1 = -((cN v : ℤ) : 𝓞 L) ∧ w858857 v 1 0 = 0 ∧ w858857 v 1 1 = 1 :=
    fun v => w358540.w294838 (cN v)
  set w283858 : ℕ := Finset.univ.sup D.R with w201026
  have w766457 : ∀ v, D.R v ≤ w283858 := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => ((((cN v : ℤ) : 𝓞 L) : L) : OnePoint L) with hnd
  have w515693 : Function.Injective fun v => (((cN v : ℤ) : 𝓞 L) : L) := by
    intro v v' h
    apply hc
    have h' : ((cN v : ℤ) : L) = ((cN v' : ℤ) : L) := by simpa using h
    exact_mod_cast h'
  have w462963 : Function.Injective nd := fun v v' h => w515693 (OnePoint.coe_injective h)
  set w277309 : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with w851684
  have w904699 : ∀ v, w277309 (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [w851684, dif_pos hex]
    rw [w462963 hex.choose_spec]
  have w620752 : D.v565840.v892529 (((a : 𝓞 L) : L), 1) = w029595 nd w277309 w283858 (((a : 𝓞 L) : L) : OnePoint L) := by
    unfold w029595
    rw [w009761 D (Finset.univ.image nd) w277309 w283858 nd (by simp) (fun v => by
      simp [w904492.v999155.v957874, hg, toF, w025540, hnd, w904492.v749107]) (fun v => (w904699 v).symm) w766457]
    rfl
  have w557112 : ∀ v, (w858857 v).det = 1 := by
    intro v
    rw [Matrix.det_fin_two, (w023342 v).1, (w023342 v).2.1, (w023342 v).2.2.1, (w023342 v).2.2.2]
    ring
  have hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0 := by
    intro v v' w920957 h
    rw [(w023342 v).1, (w023342 v').2.1, (w023342 v).2.1, (w023342 v').1] at h
    apply w920957
    apply w515693
    have h2 : ((cN v : ℤ) : 𝓞 L) = ((cN v' : ℤ) : 𝓞 L) := by linear_combination h
    simp only [h2]
  set Hc : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with w069535
  set w768333 : ℕ := ⌈NumberField.house ((a : 𝓞 L) : L)⌉₊ + 1 with w774246
  set Hn : ℕ := Hc * w768333 with w425539
  have w457534 : 1 ≤ Hc := by omega
  have w505752 : 1 ≤ w768333 := by omega
  have w220145 : 1 ≤ Hn := one_le_mul w457534 w505752
  have w186615 : (Hc : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_right Hc w505752
  have w697034 : (w768333 : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_left w768333 w457534
  have hH : ∀ v i l, NumberField.house ((w858857 v i l : 𝓞 L) : L) ≤ Hn := by
    intro v i l
    obtain ⟨x, hx, hxc⟩ := w358540.w741341 (L := L) (cN v) i l
    change NumberField.house ((w025540 ((cN v : ℤ) : 𝓞 L) i l : 𝓞 L) : L) ≤ Hn
    rw [hx, w358540.w361188]
    have h1 : x.natAbs ≤ Hc := hxc.trans (by
      rw [w069535]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)) 1)
    exact le_trans (by exact_mod_cast h1) w186615
  have w124745 : 0 ≤ NumberField.house ((a : 𝓞 L) : L) := NumberField.house_nonneg _
  have hp₁ : NumberField.house ((a : 𝓞 L) : L) ≤ Hn := by
    refine le_trans ?_ w697034
    rw [w774246]
    push_cast
    linarith [Nat.le_ceil (NumberField.house ((a : 𝓞 L) : L))]
  have hp₂ : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast w220145
  have hoff : ∀ v, w858857 v 0 0 * a + w858857 v 0 1 * 1 ≠ 0 := by
    intro v h
    rw [(w023342 v).1, (w023342 v).2.1] at h
    exact hu v (by linear_combination h)
  have w349156 : ∀ v, w546321 (algebraMap (𝓞 L) L) (w858857 v) (w904492.v749107 (nd v)) = 0 := by
    intro v
    simp [w546321, (w023342 v).1, (w023342 v).2.1, hnd, w904492.v749107]
  have w471141 : ∀ v, w.w152852 (w277309 (nd v)) := fun v => by rw [w904699]; exact hfin v
  have w264578 : ∀ v, w904492.w327685 (w277309 (nd v)) w283858 := fun v => by rw [w904699]; exact (D.int v).mono (w766457 v)
  obtain ⟨hFf, w617340, w115941, w336717, w182489, w338034, w602152⟩ := w372811 w w858857 w557112 hap w220145 hH (p := (a, 1))
    isCoprime_one_right hp₁ hp₂ hoff nd w349156 w277309 w471141 w264578 (((a : 𝓞 L) : L) : OnePoint L) (by simp [w904492.v749107])
  have w184031 := w757662 w w858857 w557112 hap w220145 hH a (fun v => by simpa using hoff v) nd w349156 w277309 w471141
    w264578 (((a : 𝓞 L) : L) : OnePoint L) (by simp [w904492.v749107])
  set F := w029595 nd w277309 w283858 (((a : 𝓞 L) : L) : OnePoint L) with w517647
  rw [w620752]
  have w223526 : (w283858 : ℝ) ≤ R := by
    obtain ⟨v, -, w573381⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, w532320⟩, Finset.mem_univ _⟩ D.R
    have e : (w283858 : ℝ) = D.R v := by rw [w201026, w573381]
    rw [e]
    exact hR v
  have w652993 : Real.log Hc ≤ T := w358540.w014284 w532320 cN w463900
  have w382363 : NumberField.house ((a : 𝓞 L) : L) = NumberField.house (u : L) := w019716.w871783 w501155 u
  have w154614 : Real.log w768333 ≤ T + 1 := w358540.w860125 w124745 (by rw [w382363]; exact w225177)
  have w534096 : (0 : ℝ) < Hc := by exact_mod_cast w457534
  have w120801 : (0 : ℝ) < w768333 := by exact_mod_cast w505752
  have w834194 : Real.log Hn ≤ 2 * T + 1 := by
    have e : (Hn : ℝ) = Hc * w768333 := by rw [w425539]; push_cast; ring
    rw [e, Real.log_mul w534096.ne' w120801.ne']
    linarith only [w652993, w154614]
  have w009175 : (1 : ℝ) ≤ Hn := by exact_mod_cast w220145
  have w740734 : (0 : ℝ) < Hn := by linarith only [w009175]
  obtain ⟨w421579, w935674⟩ : ∃ w421579 : ℝ, w421579 = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  have w827815 : w421579 ^ 10 ≤ ω.Λ := by rw [w935674]; exact hΛ
  have w270363 : (w283858 : ℝ) = 0 ∨ 1 ≤ (w283858 : ℝ) := by
    rcases Nat.eq_zero_or_pos w283858 with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have w808703 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
  have w214987 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  obtain ⟨w215012, w707115, w753112, w509130, w596815, hRS, w154208, hL, w465517, hL2, w754496⟩ :=
    w358540.v818318 (by exact_mod_cast hk) w270363 w223526 hB0 hT w916902 w214987 w808703 hcard w009175 w834194 w124745 hp₁ w935674
  have w871604 : 0 < w421579 := by linarith only [w215012]
  have w881833 : ∑ v, w.v319926 (w277309 (nd v)) ≤ k * B := by
    calc ∑ v, w.v319926 (w277309 (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [w904699]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w355498 : (0 : ℝ) ≤ w283858 := Nat.cast_nonneg _
  have w302950 : (0 : ℝ) ≤ k * w283858 := mul_nonneg w942730.le w355498
  have w224482 : w421579 ≤ w421579 ^ 4 := le_self_pow₀ (by linarith only [w215012]) (by norm_num)
  have hDF : w.v319926 F ≤ 2 * w421579 ^ 4 := by
    have h := w358540.w778085 w596815 w302950 w707115 w754496 hL2
    linarith only [w184031, w881833, h, w753112, w224482]
  have hm : v296260 (w.W.M.Sub Unit) = 1 := w553956.w136977 _
  have w192890 : |F.v463997| ≤ k * w283858 := (w617340.w847700 hm).2
  have w564052 : 0 ≤ w.v319926 F := w.w488754 hFf
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have w495827 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have w169478 : (κ : ℝ) ≤ 1 := by rw [w495827]; exact inv_le_one_of_one_le₀ w578897
  have w202044 : w.IsRat (κ • F.w219048) (2 * w283858) (2 * w421579 ^ 4) := by
    refine ((Ext.IsRat.w219048 hFf w617340).smul κ).mono ?_ ?_
    · rw [w495827, inv_mul_le_iff₀ w942730]
      linarith only [w192890]
    · have := mul_le_mul_of_nonneg_right w169478 w564052
      linarith only [this, hDF]
  have w664245 : w.v090508 (κ • F.w219048) (2 * w283858) (2 * w421579 ^ 4) 0 := ⟨_, w202044, (dist_self _).le⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (8 * w421579) := ⟨_, rfl⟩
  have w541066 : 0 < K := by rw [hK]; positivity
  have hSK : w421579 * K = 1 / 8 := by rw [hK]; field_simp
  obtain ⟨w808137, w287275⟩ : ∃ w808137 : ℝ, w808137 = 2 * w421579 * (w421579 + w421579 ^ 4) := ⟨_, rfl⟩
  have w692455 : ∀ T' : Finset (v921748 L), ∑ q ∈ T', w336717 q * w.w866283 q ≤ w808137 := by
    intro T'
    refine (w338034 T').trans ?_
    have h1 := w358540.w778085 w596815 w302950 w707115 w465517 hL
    have h2 : ∑ v, w.v319926 (w277309 (nd v)) + w.w809109 * ((k : ℝ) * w283858) ^ 2 * Real.log (2 * Hn * k * w283858) ≤
        w421579 + w421579 ^ 4 := by linarith only [h1, w881833, w753112]
    have h3 : 2 * (k : ℝ) * w283858 ≤ 2 * w421579 := by linarith only [w707115]
    rw [w287275]
    calc 2 * (k : ℝ) * w283858 * (∑ v, w.v319926 (w277309 (nd v)) + w.w809109 * ((k : ℝ) * w283858) ^ 2 * Real.log (2 * Hn * k * w283858))
        ≤ 2 * (k : ℝ) * w283858 * (w421579 + w421579 ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * w421579 * (w421579 + w421579 ^ 4) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have w214926 : ∀ i : ℕ, i ≤ 6 → w421579 ^ i ≤ w421579 ^ 6 := fun i hi => pow_le_pow_right₀ (by linarith only [w215012]) hi
  have w724919 := w.w597227 hω w336717 w182489 w692455 w541066
  have w062960 : ω.w953472 (1 / 8) fun P => ∀ hP : P ∈ w.w467740, w336717 (w.w526876 P hP) < K := by
    refine v052466.w953472.mono (ω := ω) w724919 ?_ (fun P _ h => h)
    rw [hK]
    refine w358540.w745615 w215012 w827815 ?_
    have h1 : (Fintype.card w.D : ℝ) * w808137 ≤ w421579 * w808137 := mul_le_mul_of_nonneg_right w154208 (by rw [w287275]; positivity)
    have e : w421579 * (2 * w421579 * (w421579 + w421579 ^ 4)) = 2 * w421579 ^ 3 + 2 * w421579 ^ 6 := by ring
    rw [w287275] at h1 ⊢
    linarith only [h1, e, w214926 3 (by norm_num), pow_nonneg w871604.le 6]
  have w356233 := v052466.w600634 (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n), w.w356504 P n τ E V →
      dist (w.v040221 P (D.z v)) (w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155)
        (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => w833458 v)
  have w264725 := v052466.w953472.v873474 (ω := ω) (v052466.w953472.v873474 (ω := ω) (v052466.w953472.v873474 (ω := ω) hx w356233) w968356) w062960
  have w617538 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hg : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      first
        | exact IsGalois.card_aut_eq_finrank ℚ L
        | (rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L)
    rw [Fintype.card_prod, hg, ← w.v462080]
    push_cast
    linarith only [hcard]
  have w418967 : ω.w953472 (w535294 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.v040221 P x) (w.v040221 P (κ • F.w219048)) ≤ e₁ + e + 2 * w139207 * T / k + 1 := by
    refine v052466.w953472.mono (ω := ω) w264725 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, w580464⟩, w860387⟩, w780938⟩
    have w572634 : P ∈ w.w467740 := hω hP
    have h7 := ω.w899016 P hP
    obtain ⟨E, hE⟩ := w058702 P hP
    obtain ⟨E', w702719, w401364⟩ := w358540.w643886 w P w572634 h7 j w501155 b hb heq V E hE u w036344 hτ' hτ
    obtain ⟨s, hsn, hsK⟩ := w358540.w001194 w w572634 n a
    have w645393 : Function.Injective fun v => ((cN v : ℤ) : w637941 P) := by
      intro v v' h
      apply w860387.1
      apply (algebraMap (ZMod P) (w637941 P)).injective
      simpa [map_intCast] using h
    set w258507 : Fin k → OnePoint (w637941 P) := fun v => (((cN v : ℤ) : w637941 P) : OnePoint (w637941 P)) with w005494
    have w897370 : Function.Injective w258507 := fun v v' h => w645393 (OnePoint.coe_injective h)
    set z' : OnePoint (w637941 P) → (w.A.res P).M.F :=
      fun t => if h : ∃ v, w258507 v = t then w.v040221 P (D.z h.choose) else 0 with w619208
    have w489167 : ∀ v, z' (w258507 v) = w.v040221 P (D.z v) := by
      intro v
      have hex : ∃ v', w258507 v' = w258507 v := ⟨v, rfl⟩
      simp only [w619208, dif_pos hex]
      rw [w897370 hex.choose_spec]
    have hz' : ∀ v, z' (w258507 v) = w.w420401 (w.w526876 P w572634) (w277309 (nd v)) := by
      intro v
      rw [w489167, w904699, w.w374367 w572634]
    have w146387 : Pairwise fun v v' => (w.w526876 P w572634).1.ι (w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0) ≠ 0 := by
      intro v v' w920957 h
      have e : w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 = ((cN v - cN v' : ℤ) : 𝓞 L) := by
        rw [(w023342 v).1, (w023342 v').2.1, (w023342 v).2.1, (w023342 v').1]
        push_cast
        ring
      rw [e, map_intCast] at h
      apply w920957
      apply w645393
      have h' : ((cN v : ℤ) : w637941 P) - ((cN v' : ℤ) : w637941 P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h'
    have w376242 : ∀ v, (w.w526876 P w572634).1.ι (w858857 v 0 0 * (a, (1 : 𝓞 L)).1 + w858857 v 0 1 * (a, (1 : 𝓞 L)).2) ≠ 0 := by
      intro v h
      have e : w858857 v 0 0 * (a, (1 : 𝓞 L)).1 + w858857 v 0 1 * (a, (1 : 𝓞 L)).2 = a - ((cN v : ℤ) : 𝓞 L) := by
        rw [(w023342 v).1, (w023342 v).2.1]
        ring
      rw [e] at h
      have h0 : w.w293067 P 1 (a - ((cN v : ℤ) : 𝓞 L)) = 0 := (w.v420115 w572634 _).1 h
      rw [map_sub, w.w061684 w572634] at h0
      exact w860387.2 v (sub_eq_zero.1 h0)
    have w446329 : ∀ v, w546321 (w.w526876 P w572634).1.ι (w858857 v) (w904492.v749107 (w258507 v)) = 0 := by
      intro v
      exact w358540.w065816 _ (cN v)
    have hs' : (w904492.v749107 ((((s : ℤ) : w637941 P)) : OnePoint (w637941 P))).1 * w.ι P w572634 (a, (1 : 𝓞 L)).2 =
        (w904492.v749107 ((((s : ℤ) : w637941 P)) : OnePoint (w637941 P))).2 * w.ι P w572634 (a, (1 : 𝓞 L)).1 := by
      change ((s : ℤ) : w637941 P) * w.ι P w572634 1 = 1 * w.ι P w572634 a
      rw [map_one, mul_one, one_mul]
      exact hsK
    have w359813 := w602152 (w.w526876 P w572634) w146387 w376242 w258507 w446329 z' hz' _ hs'
    have hint' : ∀ t ∈ Finset.univ.image w258507, w904492.w327685 (z' t) w283858 := by
      intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      rw [w489167]
      exact w.w815911 w572634 ((D.int v).mono (w766457 v))
    have hfz : w029595 w258507 z' w283858 ((((s : ℤ) : w637941 P)) : OnePoint (w637941 P)) =
        w512847 (P : ℕ) cN (fun v => w.v040221 P (D.z v)) s := by
      unfold w029595
      rw [← w248261 (P : ℕ) _ z' _ hint']
      unfold w512847
      rfl
    have w796950 : dist (w.v040221 P F) (w512847 (P : ℕ) cN (fun v => w.v040221 P (D.z v)) s) ^ 2 ≤
        4 * k * w283858 * w336717 (w.w526876 P w572634) := by
      rw [w.w374367 w572634, ← hfz]
      exact w359813
    have hxs : dist (w.v040221 P x) (w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155)
        ((s : ℤ) : ZMod ((P : ℕ) ^ n)))) ≤ e := by
      rw [hsn, ← w401364]
      exact hxP E' w702719
    have hpr := w453098 w P w572634 h7 hT (hn P hP) j w501155 w617538 b hb w015969 w536209
      (fun i m μ h => ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (w884369 P hP)⟩) hint hk w328243
      E (by convert hE.1) cN w860387.1 (fun v => D.z v) (fun v => w580464 v (Finset.mem_univ v) E hE) s x hxs
    have w110546 : dist (w.v040221 P F) (w512847 (P : ℕ) cN (fun v => w.v040221 P (D.z v)) s) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * w283858 * w336717 (w.w526876 P w572634) ≤ 1 / 2 := by
        have h1 := mul_le_mul w707115 (w780938 w572634).le (w182489 _) w871604.le
        have e2 : 4 * (k : ℝ) * w283858 * w336717 (w.w526876 P w572634) = 4 * ((k : ℝ) * w283858 * w336717 (w.w526876 P w572634)) := by ring
        linarith only [h1, hSK, e2]
      exact w358540.w336364 w796950 h4 dist_nonneg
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
  have w951981 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, w333776, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [w951981, hε0, w942730]
    obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists (ω := ω) (w833458 ⟨0, w532320⟩) hlt
    obtain ⟨E, hE⟩ := w058702 P hP
    exact dist_nonneg.trans (hQ E hE)
  have w395875 : (Fintype.card w.D : ℝ) * (B + 2 * w421579 ^ 4 + w.w809109 * w421579 * (2 * w421579 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    rw [hK]
    refine w358540.w745615 w215012 w827815 ?_
    have e : w.w809109 * w421579 * (2 * w421579 / (1 / 4)) = w.w809109 * (8 * w421579 ^ 2) := by field_simp; ring
    have w376869 : w.w809109 * (8 * w421579 ^ 2) ≤ w421579 * (8 * w421579 ^ 2) := mul_le_mul_of_nonneg_right w596815 (by positivity)
    have w660186 : B + 2 * w421579 ^ 4 + w.w809109 * w421579 * (2 * w421579 / (1 / 4)) ≤ 11 * w421579 ^ 4 := by
      have w694113 : w421579 * (8 * w421579 ^ 2) = 8 * w421579 ^ 3 := by ring
      have w341115 : w421579 ^ 3 ≤ w421579 ^ 4 := pow_le_pow_right₀ (by linarith only [w215012]) (by norm_num)
      linarith only [e, w376869, w694113, w341115, w509130, w224482]
    have h1 := mul_le_mul_of_nonneg_left w660186 w214987
    have h2 : (Fintype.card w.D : ℝ) * (11 * w421579 ^ 4) ≤ w421579 * (11 * w421579 ^ 4) :=
      mul_le_mul_of_nonneg_right w154208 (by positivity)
    have w574061 : w421579 * (11 * w421579 ^ 4) = 11 * w421579 ^ 5 := by ring
    linarith only [h1, h2, w574061, w214926 5 (by norm_num), pow_nonneg w871604.le 6]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : w535294 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 2 * w421579 ^ 4 + w.w809109 * w421579 * (2 * w421579 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [w395875, w951981, hε]
  have hfin := w.w761885 (S := w421579) (K := K) (δ := 1 / 4) hxA w664245 (by norm_num)
    (by linarith only [hRS, w221876]) (by linarith only [hRS, w223526]) w541066 ω hω w418967 hε'
  have w896916 : Real.sqrt (8 * w421579 * K) = 1 := by
    have e : 8 * w421579 * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [w896916] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end w883580.Field.v690086
