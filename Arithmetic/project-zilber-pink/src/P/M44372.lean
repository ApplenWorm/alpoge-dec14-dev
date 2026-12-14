module
public import P.M44901
public import P.M95510
public import P.M50202
public import P.M06398
public import P.M52649
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def w911064 (κ : ℕ) (ω : v052466) (g : w566519) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop :=
  w264242 κ ω g Lp m h k Y ℓ S G wd ∧ w.w183439 ω Y (S ^ κ)⁻¹ ∧ w.w809109 ≤ ℓ

variable {w} {κ : ℕ} {ω : v052466} {g : w566519} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}

private theorem w400744 (hR : w.w911064 κ ω g Lp m h k Y ℓ S G wd) :
    ℓ ≤ m ∧ (1 : ℝ) ≤ m ∧ (m : ℝ) ^ 10 ≤ S := by
  have hC := hR.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hC.m_ge
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hC.w378657]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [hC.w451418] : κ ≠ 0)
    linarith [hC.w182705, hC.w378657]
  have w754179 : (m : ℝ) ^ 10 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [hC.w451418])
  exact ⟨hℓ, hm1, w754179.trans hC.w414919⟩

private theorem w163791 (hR : w.w911064 κ ω g Lp m h k Y ℓ S G wd) : (1 : ℝ) ≤ w.w809109 := by
  obtain ⟨_, _, m₀, _, _, h0, hm, _⟩ := hR.2.1
  have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
  linarith

theorem w911064.w219248 (hR : w.w911064 κ ω g Lp m h k Y ℓ S G wd) : w.w913560 ω S G := by
  obtain ⟨hℓ, -, w754179⟩ := w400744 hR
  have hc := w163791 hR
  refine ⟨hR.1.w219248, hR.2.1.w131364, ?_⟩
  have : w.w809109 ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) (hR.2.2.trans hℓ) 10
  linarith

theorem w911064.mono {κ' : ℕ} (hR : w.w911064 κ' ω g Lp m h k Y ℓ S G wd) (hκ : 10 ≤ κ)
    (hκκ' : κ ≤ κ') : w.w911064 κ ω g Lp m h k Y ℓ S G wd := by
  have hS : (100 : ℝ) ≤ S := hR.1.w219248.1
  refine ⟨hR.1.mono hκ hκκ', w178017.w183439.mono w ?_ hR.2.1, hR.2.2⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hκκ')

theorem w911064.w949667 (hR : w.w911064 κ ω g Lp m h k Y ℓ S G wd) {n q : ℕ}
    (hq : w755899 κ ω m ℓ S wd n q) (hd : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    w.w323743 ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  obtain ⟨hF, w376869⟩ := w548397.w949667 hR.1 hq ι
  refine ⟨fun α => ⟨?_, (hF α).2⟩, w376869⟩
  exact (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg _)).trans hd

theorem w911064.v582706 (hR : w.w911064 κ ω g Lp m h k Y ℓ S G wd) :
    (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S := by
  obtain ⟨hℓ, hm1, w754179⟩ := w400744 hR
  have w122429 : 0 ≤ ℓ := by linarith [hR.1.w378657]
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.w284840.trans hR.2.2).trans hℓ
  have h2 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ w122429 hℓ 2
  have h4 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ (m : ℝ) * (m * (m : ℝ) ^ 2) :=
    mul_le_mul hd (mul_le_mul_of_nonneg_left h2 (by linarith)) (by positivity) (by linarith)
  have h5 : (m : ℝ) * (m * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ 10 := by
    calc (m : ℝ) * (m * (m : ℝ) ^ 2) = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ hm1 (by norm_num)
  linarith

end w178017

end w883580.Field.v690086
