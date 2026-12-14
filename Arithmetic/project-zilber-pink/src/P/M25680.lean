module
public import P.M51206
public import P.M71675
public import P.M02033

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w600696

variable (D : w656129 w c c₁ k κ w255117 w875734)

theorem w106523 (w925879 : w656129 w c c₁ k κ w255117 w875734) : NeZero w.m0 := ⟨Nat.pos_iff_ne_zero.mp w.w949725.w768198⟩

instance w437388 : NeZero D.N₀ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero⟩

instance w978705 (α : κ) : NeZero (D.M α) := by
  have h := NeZero.ne (w255117 α)
  rw [D.w387922 α] at h
  exact ⟨mul_ne_zero (NeZero.ne D.N₀) (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩

instance w890193 : NeZero D.v₁ := by
  refine ⟨fun h => ?_⟩
  have h1 := D.w534654
  rw [h, Nat.cast_zero] at h1
  have h2 : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.w487912]) c
  linarith

instance w092832 (α : κ) : NeZero (D.v' α) := by
  have h := NeZero.ne w875734
  rw [D.w228705 α] at h
  exact ⟨right_ne_zero_of_mul h⟩

def w998654 (X : κ × Fin D.N → w131897 → w778835 w.D w875734) (i : κ × Fin D.N) : w131897 → w778835 w.D (D.M i.1) :=
  fun o => w645413 w.m0 (D.M i.1) (X i o)

def w796301 (a : ℕ) (s : w816080) : Prop :=
  s.ω = D.w454187.ω ∧ s.n = D.w454187.n ∧ s.lo = D.w454187.lo ∧ s.Y = D.w454187.Y ∧ s.T = D.w454187.T ∧ s.τ = D.w454187.τ ∧
    s.G = D.w454187.G ∧ s.e = (D.w454187.T ^ a)⁻¹ ∧ w.w451918 a s D.g

def w440013 (s s₁ : w816080) : Prop :=
  s₁.n = 1 ∧ s₁.ω = s.ω ∧ s₁.T = s.T ∧ s₁.e = s.e ∧ s₁.τ = s.τ ∧ s₁.G = s.G ∧ s₁.lo = s.lo ∧ s₁.Y = s.Y

def w652830 (w : w178017 L) (s sU : w816080) : Prop :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (Fintype.card w.D : ℝ) * s.e ≤ sU.e ∧ (Fintype.card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

theorem w807932 (a : ℕ) (ha : 20 ≤ a) (hc₁ : 4 * a + 4 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) :
    ∃ s s₁ sU : w816080, w796301 D a s ∧ w440013 s s₁ ∧ w652830 w s sU := by
  obtain ⟨-, -, -, -, -, -, w665466, hτ, he, -, -, -, w080981⟩ := D.w717015
  set sc := D.w454187 with w890153
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hac : a ≤ c₁ := by omega
  have w553500 : 0 < sc.T ^ a := pow_pos w404670 a
  have hG : sc.T ≤ sc.G := sc.w935568
  have w736210 : 0 ≤ sc.G := by linarith
  have w916902 : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have hd : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w798550 : w.w809109 ^ 10 ≤ sc.T := w080981.2.2.2
  have w752705 : w.w819806 a sc D.g sc.T := w178017.w819806.w635123 w w080981.2 w857782 hac
  have hsplit : sc.T ^ a = sc.T ^ (a - 2) * sc.T ^ 2 := by rw [← pow_add]; congr 1; omega
  have w494636 : sc.T ^ 2 * (sc.T ^ a)⁻¹ = (sc.T ^ (a - 2))⁻¹ := by
    rw [hsplit]; field_simp
  have hUle : sc.T ^ 2 * (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [w494636, one_div]
    exact inv_anti₀ w404670 (le_self_pow₀ w857782 (by omega))
  have w284325 : (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr w553500.le) (one_le_pow₀ w857782)
  have w035608 : sc.τ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h1 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      field_simp; ring
    rw [h1]
    exact hτ.trans (inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 hc₁))
  have w682459 : sc.e ≤ (sc.T ^ a)⁻¹ := by
    rw [he]; exact inv_anti₀ w553500 (pow_le_pow_right₀ w857782 hac)
  have w350875 : (sc.G / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.w659948
    have h2 : sc.G / (sc.T ^ a)⁻¹ ≤ sc.G / sc.e := div_le_div_of_nonneg_left w736210 sc.w126749 w682459
    exact pow_le_pow_left₀ (div_nonneg w736210 (inv_nonneg.mpr w553500.le)) h2 20
  have hK1 : (1 : ℝ) ≤ 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have w040200 : 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h1 : ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.w809109) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ 200 * w.w809109 ^ 3 := by nlinarith
    have h3 : 200 * w.w809109 ^ 3 ≤ w.w809109 ^ 5 := by
      have : (200 : ℝ) ≤ w.w809109 ^ 2 := by nlinarith
      have h4 : 0 ≤ w.w809109 ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    have h5 : w.w809109 ^ 5 ≤ w.w809109 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  let s : w816080 :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ a)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo, Y := sc.Y
      w694196 := sc.w694196, w098468 := sc.w098468, w746105 := sc.w746105, w487912 := sc.w487912, w935568 := sc.w935568
      w126749 := inv_pos.mpr w553500, w174030 := w284325.trans hUle, w282656 := sc.w282656, w840497 := w035608, w659948 := w350875 }
  let s₁ : w816080 :=
    { s with n := 1, w098468 := le_rfl
             w746105 := by rw [Nat.cast_one, one_mul]; exact sc.w041072 }
  have hK0 : (0 : ℝ) ≤ 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by linarith
  have w313145 : 0 < sc.T ^ 2 * (sc.T ^ a)⁻¹ := mul_pos (pow_pos w404670 2) (inv_pos.mpr w553500)
  have w232560 : 0 ≤ sc.T * sc.G * (sc.T ^ a)⁻¹ := mul_nonneg (mul_nonneg w404670.le w736210) (inv_nonneg.mpr w553500.le)
  have w432405 : (50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G / (sc.T ^ 2 * (sc.T ^ a)⁻¹)) ^ 20
      ≤ sc.ω.Λ := by
    refine le_trans ?_ w350875
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hK0 w404670.le) w736210) w313145.le) ?_ 20
    rw [div_le_div_iff₀ w313145 (inv_pos.mpr w553500)]
    nlinarith [mul_le_mul_of_nonneg_left w040200 w232560]
  let sU : w816080 :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             w126749 := w313145, w174030 := hUle
             w935568 := by
               have : sc.T ≤ sc.T * sc.G := le_mul_of_one_le_right w404670.le (by linarith)
               nlinarith
             w840497 := by
               refine w035608.trans (pow_le_pow_left₀ (div_nonneg (inv_nonneg.mpr w553500.le) w404670.le) ?_ 4)
               exact div_le_div_of_nonneg_right w284325 w404670.le
             w659948 := w432405 }
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have : w.w809109 ≤ w.w809109 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have he0 : 0 ≤ (sc.T ^ a)⁻¹ := inv_nonneg.mpr w553500.le
  have w264636 : 60 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) w404670.le
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, w665466⟩, w752705.1⟩, w752705⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, s.w815338⟩⟩
  · show 60 * (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹
    have : 60 * (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this he0
  · show (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ + sc.T ^ 2 * (sc.T ^ a)⁻¹ / 2 ≤ 1 / 10
    have h1 : (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ := by
      have : (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this he0
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
    linarith

end w600696
end w883580.Field.v690086
