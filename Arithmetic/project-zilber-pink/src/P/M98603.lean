module
public import P.M95510
public import P.M90321
public import P.M19241
import P.M42796
import P.M46026
import P.M03058
import P.M62434
import P.M55214
import P.M73993
import P.M93623
import P.M10284

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.w043370

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w748357

theorem w110003 (w : w178017 L) {ω : v052466} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : w.w323743 ω S n (fun _ : Unit => q₀))
    (h₁ : w.w323743 ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    w.w323743 ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁))
    (by positivity)) (h₁ α).1, fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem w629359 (w : w178017 L) {ω : v052466} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n)
    (hq : w.w323743 ω S n (fun _ : Unit => q)) : w.w323743 ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨w463900, w800715⟩ := hq α
  refine ⟨w463900, fun P hP => le_trans ?_ (w800715 P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

end w748357

set_option maxHeartbeats 800000 in
theorem w178017.w632578 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n n' j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (w971654 : j ≤ n') {lo hi de e : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de)
    (w625360 : de ≤ 1 / 10) (w497236 : 20 / de * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) / 4 ≤ S) (he : 0 ≤ e)
    (w681963 : e ≤ de / (50 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ))) {w040587 w844682 w410407 w013148 w951282 lL : ℝ}
    (hH : 0 < w040587 ∧ w040587 ≤ lo ∧ 8 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) * hi ≤ w844682) (hU : 0 < w410407 ∧ w410407 ≤ lo ∧ w013148 = 2 * hi)
    (hL : 0 < w951282 ∧ w951282 < lL ∧ 2 * lo * (1 / w951282 - 1 / lL) = 1 ∧ 8 * hi ≤ lL)
    (hz : ∀ i, n' ≤ i → ∀ μ, v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ = 0 ∧ v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ = 0 ∧
      v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ = 0)
    {β : L ≃ₐ[ℚ] L} {q₁ q₀ q : ℕ} [NeZero q₁] [NeZero q₀] [NeZero q] (hq₁ : w.w323743 ω S n' (fun _ : Unit => q₁))
    (hq₀ : w.w323743 ω S n' (fun _ : Unit => q₀)) (hq : w.w323743 ω S n (fun _ : Unit => q)) (w582541 : (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 ≤ q₁)
    (w598480 : (q : ℝ) * S ^ 20 ≤ q₀) (w720522 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 20 ≤ q₀)
    {B e₀ : ℝ} (hB : 0 ≤ B) (w489823 : (4 + 40 / de) * B + 40 * S ^ 30 ≤ G) (he₀ : 0 ≤ e₀)
    (w856139 : (4 + 40 / de) * e₀ + 40 / S ≤ 1)
    (w091241 : w.v753664 ω S n' (fun _ (_ : Unit) => v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (w126757 : w.v753664 ω S n' (fun _ (_ : Unit) => v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (hLr : w.v753664 ω S n' (fun _ (_ : Unit) => v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀) :
    w.v753664 ω S n (fun _ (_ : Unit) => v108763 j (Set.Ioc lo hi)) β (fun _ : Unit => q)
      ((4 + 40 / de) * B + 40 * S ^ 30) ((4 + 40 / de) * e₀ + 40 / S + Real.sqrt (3 * j * de)) := by
  have w088852 : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w128625 : (0 : ℝ) < (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlH : w040587 ≤ w844682 := by nlinarith [hH.2.1, hH.2.2, hN1]
  have w898940 : w410407 ≤ w013148 := by linarith [hU.2.1, hU.2.2]
  have w721260 := fun μ => w648824.w138948 hH.1 hlH μ
  have w395157 := fun μ => w648824.w138948 hU.1 w898940 μ
  have w778375 := fun μ => w648824.w138948 hL.1 hL.2.1.le μ
  have w538456 := w558152 hS1 (w178017.w323743.v886128 w hq₁)
  have w032150 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 ≤ S := by
    have : (1 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    nlinarith
  have w352859 := w247941 (w648824.w590280 w040587 w844682) w721260 he (fun i hi μ => (hz i hi μ).1)
  have sU := w247941 (w648824.w590280 w410407 w013148) w395157 he (fun i hi μ => (hz i hi μ).2.1)
  have w041028 := w247941 (w648824.w590280 w951282 lL) w778375 he (fun i hi μ => (hz i hi μ).2.2)
  have w473749 : w263960 ω S n' (fun _ (_ : Unit) => v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3)) :=
    w253054 w352859 (fun i μ => (w948347 w721260 he _ i μ).trans w032150) hS1 w538456
  have hceil : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have w933922 : (1 : ℝ) ≤ (⌈S⌉₊ : ℝ) := hS1.trans hceil
  have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have w565925 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have w234599 : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 20 := pow_le_pow_left₀ hS0.le hceil 20
  have w264732 : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 ≤ q₁ := by
    push_cast
    calc (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * S ^ 20 ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * (⌈S⌉₊ : ℝ) ^ 20 := by gcongr
      _ = (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 := by ring
      _ ≤ q₁ := w582541
  have w189934 : (q₀ : ℝ) * S ^ 20 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by push_cast; gcongr
  have w413325 : 0 < q₀ * ⌈S⌉₊ ^ 20 := by
    have : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr hS0
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q₀)) (pow_pos this 20)
  haveI : NeZero (q₀ * ⌈S⌉₊ ^ 20) := ⟨w413325.ne'⟩
  have w256651 : w.w323743 ω S n' (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) := by
    refine w748357.w110003 w hq₀ hq₁ ?_ ?_ w413325
    · exact_mod_cast (le_mul_of_one_le_right w565925.le w264161).trans w189934
    · have := (le_mul_of_one_le_right (by positivity) w264161).trans w264732
      exact_mod_cast this
  have hB1 : B ≤ G := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [pow_pos hS0 30]
  have he1 : e₀ ≤ 1 := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [div_pos (by norm_num : (0:ℝ) < 40) hS0]
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have w192477 : ((w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ) ≤ S := by
    rw [Real.coe_toNNReal _ (w825613.w536109 _ _ _ _)]
    exact (w825613.w948347 le_rfl le_rfl _ _).trans w032150
  have h1 := w178017.v753664.v036057 hreg w473749 hσ hq₁ w256651 (fun _ => w264732) w192477 hB1 he1 w091241
  have w604682 : (400 : ℝ) ≤ 40 / de := by rw [le_div_iff₀ hde]; linarith
  have w790653 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) ≤ S := by
    have w739633 : (4 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    have h := mul_le_mul_of_nonneg_right w739633 (by positivity : (0 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have w654892 : (0 : ℝ) < 1 / S := by positivity
  have w938736 : (0 : ℝ) < S ^ 30 := by positivity
  have w332981 : w849085 n' (fun i μ => v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    w836673 (a := v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3)) (F := fun x => x - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal) w352859
      (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have w051587 : ∀ i μ, ((v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) ≤
      v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ := fun i μ => by exact_mod_cast tsub_le_self
  have w820562 : w263960 ω S n' (fun _ (_ : Unit) i μ => v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    w253054 w332981 (fun i μ => (w051587 i μ).trans ((w948347 w721260 he _ i μ).trans w032150)) hS1 w538456
  have w860464 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)
      β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) (B + 2 * S ^ 30) (e₀ + 2 / S) := h1
  have w133543 : 4 * B + 40 / de * B + 40 * S ^ 30 ≤ G := by
    have e1 : (4 + 40 / de) * B = 4 * B + 40 / de * B := by ring
    linarith
  have w355132 : 4 * e₀ + 40 / de * e₀ + 40 / S ≤ 1 := by
    have e1 : (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ := by ring
    linarith
  have w320486 : 0 ≤ 40 / de * B := by positivity
  have w075849 : 0 ≤ 40 / de * e₀ := by positivity
  have w997467 : 40 / S = 40 * (1 / S) := by ring
  have w109726 : 2 / S = 2 * (1 / S) := by ring
  have w574478 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by
    intro _ P hP
    push_cast
    have h := w720522 P hP
    calc 8 * (P : ℝ) ^ n' * S ^ 40 = 8 * (P : ℝ) ^ n' * S ^ 20 * S ^ 20 := by ring
      _ ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 := mul_le_mul h w234599 (by positivity) w565925.le
  have w218924 : w849085 n' (fun i μ => 4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    w836673 (a := fun i μ => v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal) (F := fun x => 4 * x) w332981
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero 4) (measurable_id.const_mul 4)
  have w260129 : w263960 ω S n' (fun _ (_ : Unit) i μ => 4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    w253054 w218924 (fun i μ => by
      have := (w051587 i μ).trans (w948347 w721260 he _ i μ)
      push_cast
      linarith) hS1 w538456
  have h2 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => 4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30)) (4 * (e₀ + 2 / S) + 1 / S) :=
    w178017.v753664.smul hreg w820562 (c := 4) (by norm_num; linarith) w260129 w256651 (by linarith) (by linarith)
      (by push_cast; linarith) w860464
  have w195716 : w849085 n' (fun i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    w836673 (a := fun i μ => 4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) (F := fun x => min x 1) w218924
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have w086384 : w263960 ω S n' (fun _ (_ : Unit) i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    w253054 w195716 (fun i μ => by
      have h : ((min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 w538456
  have h3 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30) + 2 * S ^ 30) (4 * (e₀ + 2 / S) + 1 / S + 2 / S) :=
    w178017.v753664.v551651 hreg w260129 hσ w256651 w574478 (θ := 1) (by norm_num; linarith) (by linarith) (by linarith) h2
  have hρ : ((((20 / de).toNNReal : ℝ≥0)) : ℝ) = 20 / de := Real.coe_toNNReal _ (by positivity)
  have w753317 : 20 / de ≤ S := by
    have w425033 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by
      have : (4 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by
        have : 4 ≤ (4 * j + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * j + 2) 3)
        exact_mod_cast this
      linarith
    have h := mul_le_mul_of_nonneg_left w425033 (by positivity : (0 : ℝ) ≤ 20 / de)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have w531252 : 20 / de * e₀ = 40 / de * e₀ / 2 := by ring
  have w775585 : 20 / de * B = 40 / de * B / 2 := by ring
  have w182619 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ (q₁ : ℝ) := by
    intro u P hP
    have h := w574478 u P hP
    have h' : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 :=
      le_mul_of_one_le_right (by positivity) w264161
    linarith
  have w712646 : w263960 ω S n' (fun _ (_ : Unit) => v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3)) :=
    w253054 sU (fun i μ => (w948347 w395157 he _ i μ).trans w032150) hS1 w538456
  have w069870 : w849085 n' (fun i μ => (20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) :=
    w836673 (a := v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) sU
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have w396176 : w263960 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) :=
    w253054 w069870 (fun i μ => by
      push_cast
      rw [hρ]
      have h := w948347 w395157 he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := w497236) hS1 w538456
  have w531711 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    w178017.v753664.smul hreg w712646 (c := (20 / de).toNNReal) (by rw [hρ]; exact w753317) w396176 hq₁ hB1 he1 (by rw [hρ]; linarith) w126757
  have w396609 : w849085 n' (fun i μ => min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1) :=
    w836673 (a := fun i μ => (20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) w069870
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have w290428 : w263960 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1) :=
    w253054 w396609 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 w538456
  have w072795 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    w178017.v753664.v551651 hreg w396176 hσ hq₁ w182619 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) w531711
  have w991792 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    w178017.v753664.v092244 hreg w290428 hσ hq₁ w256651 (fun _ => w264732) (by rw [hρ]; linarith) (by rw [hρ]; linarith) w072795
  have w648874 : w263960 ω S n' (fun _ (_ : Unit) => v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3)) :=
    w253054 w041028 (fun i μ => (w948347 w778375 he _ i μ).trans w032150) hS1 w538456
  have w316442 : w849085 n' (fun i μ => (20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) :=
    w836673 (a := v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) w041028
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have w841807 : w263960 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) :=
    w253054 w316442 (fun i μ => by
      push_cast
      rw [hρ]
      have h := w948347 w778375 he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := w497236) hS1 w538456
  have w229907 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    w178017.v753664.smul hreg w648874 (c := (20 / de).toNNReal) (by rw [hρ]; exact w753317) w841807 hq₁ hB1 he1 (by rw [hρ]; linarith) hLr
  have w773886 : w849085 n' (fun i μ => min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    w836673 (a := fun i μ => (20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) w316442
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have w522253 : w263960 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    w253054 w773886 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 w538456
  have w327293 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    w178017.v753664.v551651 hreg w841807 hσ hq₁ w182619 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) w229907
  have w362824 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    w178017.v753664.v092244 hreg w522253 hσ hq₁ w256651 (fun _ => w264732) (by rw [hρ]; linarith) (by rw [hρ]; linarith) w327293
  have w248682 : ∀ i μ, ((min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have w210886 : ∀ i μ, ((min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have w546703 : ∀ i μ, ((min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have w114379 : w849085 n' (fun i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1) := w390647 w195716 w396609
  have w681833 : w263960 ω S n' (fun _ (_ : Unit) i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1) :=
    w253054 w114379 (fun i μ => by rw [NNReal.coe_add]; linarith [w248682 i μ, w210886 i μ]) hS1 w538456
  have w107961 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    w178017.v753664.add hreg w086384 w290428 w681833 w256651 (by linarith) (by rw [hρ]; linarith) (by linarith)
      (by rw [hρ]; linarith) h3 w991792
  have w692881 : w849085 n' (fun i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1) := w390647 w114379 w773886
  have w246395 : w263960 ω S n' (fun _ (_ : Unit) i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    w253054 w692881 (fun i μ => by rw [NNReal.coe_add, NNReal.coe_add]; linarith [w248682 i μ, w210886 i μ, w546703 i μ])
      hS1 w538456
  have w065180 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    w178017.v753664.add hreg w681833 w522253 w246395 w256651 (by rw [hρ]; linarith) (by rw [hρ]; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) w107961 w362824
  have w469651 : w.v753664 ω S n' (fun _ (_ : Unit) i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) β (fun _ : Unit => q₀) _ _ :=
    w178017.v753664.v036057 hreg w246395 hσ w256651 hq₀ (fun _ => w189934) (θ := 2) (by norm_num; linarith)
      (by rw [hρ]; linarith) (by rw [hρ]; linarith) w065180
  have hr : ∀ (γ : ℝ → ℝ) (i : ℕ) (μ : ℝ), ((v872073 γ e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) = w825613.v872073 (γ μ) e ((4 * j + 2) ^ 3) i :=
    fun γ i μ => Real.coe_toNNReal _ (w825613.w536109 _ _ _ _)
  have hw : (((w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) = w825613.v872073 1 0 ((4 * j + 2) ^ 3) j := Real.coe_toNNReal _ (w825613.w536109 _ _ _ _)
  have hb_eq : ∀ i μ, (((min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) = w648824.w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ := by
    intro i μ
    rw [w648824.w318375 j hde he]
    simp only [NNReal.coe_sub_def, NNReal.coe_add, NNReal.coe_min, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat,
      hρ, hr, hw]
  obtain ⟨hp1, -, -, w488179⟩ := w648824.w077192 j hlo hlh hde w625360 he w681963 hH hU hL
  have hbz : ∀ i μ, ¬ (i < j ∧ μ ∈ Set.Ioo lo hi) → (min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) = 0 := by
    intro i μ h
    have h1 := (hp1 i μ).2
    rw [← hb_eq] at h1
    simp only [w648824.w683382, if_neg h] at h1
    exact NNReal.coe_eq_zero.mp (le_antisymm h1 (NNReal.coe_nonneg _))
  have w128421 : ∀ i μ, (((min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by
    rw [hb_eq]
    have h := (hp1 i μ).2
    simp only [w648824.w683382] at h
    split_ifs at h <;> linarith
  have w582664 := w836673 (a := fun i μ => min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1) (F := fun x => x - 2) w692881
    (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have w473750 : w849085 j (fun i μ => (min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) := by
    obtain ⟨hm, w700477, hd, -⟩ := w582664
    exact ⟨hm, w700477, hd, fun i hi => funext fun μ => hbz i μ (fun h => absurd h.1 (by omega))⟩
  have w044308 : ∀ P ∈ ω.S, (j : ℝ) * Real.log P ≤ S := fun P hP =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w971654) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
      (w538456 P hP)
  have w457624 : w263960 ω S n' (fun _ (_ : Unit) i μ => (min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    w253054 w582664 (fun i μ => (w128421 i μ).trans hS1) hS1 w538456
  have w409761 : w263960 ω S j (fun _ (_ : Unit) i μ => (min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    w253054 w473750 (fun i μ => (w128421 i μ).trans hS1) hS1 w044308
  have w800715 : w.v753664 ω S j (fun _ (_ : Unit) i μ => (min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q₀) _ _ := fun X hX =>
    w178017.w463243.v388482 hreg w971654 (w990789 w (β := β) hS1 hreg.2.1 w457624 hq₀ hX) w409761 (w469651 X hX)
  have w800729 : w.v753664 ω S j (fun _ (_ : Unit) i μ => (min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q) _ _ :=
    w178017.v753664.v092244 hreg w409761 hσ (w748357.w629359 w w971654 hq₀) (w748357.w629359 w hjn hq) (fun _ => w598480) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) w800715
  have w633968 : w849085 j (v108763 j (Set.Ioc lo hi)) := w897357 j lo hi
  have w603604 : ∀ i μ, ((v108763 j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro i μ
    unfold v108763
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  have w660218 : w263960 ω S j (fun _ (_ : Unit) => v108763 j (Set.Ioc lo hi)) :=
    w253054 w633968 (fun i μ => (w603604 i μ).trans hS1) hS1 w044308
  have w502324 : ∀ P ∈ ω.S, ∑ _α : Unit, Cone.w521941 (P : ℕ) j (fun i μ => (min (4 * (v872073 (w648824.w464261 w040587 w844682) e ((4 * j + 2) ^ 3) i μ - (w825613.v872073 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w410407 w013148) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * v872073 (w648824.w464261 w951282 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) (v108763 j (Set.Ioc lo hi)) ≤
      Real.sqrt (3 * j * de) ^ 2 := by
    intro P _
    rw [Real.sq_sqrt (by positivity), Fintype.sum_unique]
    refine (w455941 (P : ℕ) j hlo (hi := hi) (C := 1) (fun i => w473750.1 i) (fun i => w633968.1 i)
      (fun i μ => ⟨w128421 i μ, w603604 i μ⟩) (fun i μ h => ?_)).trans (le_trans (le_of_eq ?_) w488179)
    · rcases h with h | h
      · by_contra hμ
        exact h (hbz i μ (fun h' => hμ (Set.Ioo_subset_Icc_self h'.2)))
      · by_contra hμ
        apply h
        unfold v108763
        split_ifs
        · have : μ ∉ Set.Ioc lo hi := fun h' => hμ (Set.Ioc_subset_Icc_self h')
          simp [Set.indicator_apply, this]
        · rfl
    · refine Finset.sum_congr rfl fun i hi' => ?_
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(Set.countable_singleton hi).ae_notMem volume] with μ hμ _
      have hμ' : μ ≠ hi := hμ
      have hij : i < j := Finset.mem_range.mp hi'
      have w465220 : ((v108763 j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) = w648824.w683382 j lo hi i μ := by
        unfold v108763 w648824.w683382
        rw [if_pos hij]
        by_cases h : μ ∈ Set.Ioo lo hi
        · simp [Set.indicator_apply, Set.Ioo_subset_Ioc_self h, hij, h]
        · have : μ ∉ Set.Ioc lo hi := fun h2 => h ⟨h2.1, lt_of_le_of_ne h2.2 hμ'⟩
          simp [Set.indicator_apply, this, h]
      simp only [hb_eq, w465220]
  intro X hX
  have w004267 := w178017.w463243.w441007 w409761 w660218 (Real.sqrt_nonneg _) w502324 (w800729 X hX)
  have w754179 := w178017.w463243.v310850 hjn w660218 w004267
  refine w178017.w463243.mono w754179 ?_ ?_
  · rw [hρ]
    linarith [show (4 + 40 / de) * B = 4 * B + 40 / de * B by ring]
  · rw [hρ]
    linarith [show (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ by ring]

end w883580.Field.v690086
