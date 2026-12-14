module
public import P.M17391
public import P.M09715
public import P.M38359
public import P.M34558

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w883580.v088177

structure w264242 (κ : ℕ) (ω : v052466) (g : w566519) (L m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop where
  w219248 : w913560 ω S G
  m_ge : (10 : ℝ) ^ 6 ≤ m
  w378657 : 200 ≤ ℓ
  w182705 : (200 * ℓ) ^ κ ≤ m
  w451418 : 10 ≤ κ
  w414919 : (m : ℝ) ^ (40 * κ) ≤ S
  w769409 : Real.log S ≤ ℓ
  w911401 : Real.log G ≤ ℓ
  w278835 : ∀ P ∈ ω.S, Real.log P ≤ ℓ
  thin : ω.v820467 Y (S ^ κ)⁻¹
  w024252 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ Y
  w148463 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ ω.Λ
  w014980 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G
  w911430 : (S * g.w400052 L) ^ κ ≤ g.β
  w354613 : S ^ κ ≤ k
  w682410 : 2 * (m * wd) ≤ k * g.w274817 L
  w449399 : 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ g.w400052 L
  w384140 : 6 * ((m : ℝ) ^ 2 * wd) ≤ g.w400052 L * g.w274817 L
  w791892 : (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
  w622578 : g.w274817 L * (m : ℝ) ^ (40 * κ + 2) ≤ wd
  top_le : 4 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η)
  w551512 : g.η ≤ ((m : ℝ) ^ 40)⁻¹
  w904357 : (m : ℝ) ^ 6 ≤ 2 ^ h
  w349825 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6
  w848826 : 1 ≤ L

theorem w264242.mono {κ κ' : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w264242 κ' ω g L m h k Y ℓ S G wd) (hκ : 10 ≤ κ) (hκκ' : κ ≤ κ') :
    w264242 κ ω g L m h k Y ℓ S G wd := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm1) hR.w414919
  have hpr : (1 : ℝ) ≤ g.w400052 L := by
    unfold w566519.w400052
    exact Real.one_le_exp (by have := g.w890138; positivity)
  have w578897 : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hR.w354613
  have w195375 : (1 : ℝ) ≤ g.β :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hpr)) hR.w911430
  have hj1 : (1 : ℝ) ≤ g.w274817 L := by
    unfold w566519.w274817
    exact one_le_mul_of_one_le_of_one_le w195375 hpr
  have w655779 : (1 : ℝ) ≤ wd :=
    le_trans (one_le_mul_of_one_le_of_one_le hj1 (one_le_pow₀ hm1)) hR.w622578
  have hb1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) w655779
    nlinarith
  have hℓ : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.w378657]
  have hsk : S ^ κ ≤ S ^ κ' := pow_le_pow_right₀ hS1 hκκ'
  have w871604 : 0 < S ^ κ := by positivity
  have w223238 := hR.thin
  unfold v052466.v820467 at w223238
  refine
    { w219248 := hR.w219248
      m_ge := hR.m_ge
      w378657 := hR.w378657
      w182705 := (pow_le_pow_right₀ hℓ hκκ').trans hR.w182705
      w451418 := hκ
      w414919 := (pow_le_pow_right₀ hm1 (by omega)).trans hR.w414919
      w769409 := hR.w769409
      w911401 := hR.w911401
      w278835 := hR.w278835
      thin := ?_
      w024252 := (pow_le_pow_right₀ hb1 hκκ').trans hR.w024252
      w148463 := (pow_le_pow_right₀ hb1 hκκ').trans hR.w148463
      w014980 := hR.w014980
      w911430 := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hS1 hpr) hκκ').trans hR.w911430
      w354613 := hsk.trans hR.w354613
      w682410 := hR.w682410
      w449399 := hR.w449399
      w384140 := hR.w384140
      w791892 := (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le w578897 hS1) hκκ') (by positivity)).trans
        hR.w791892
      w622578 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by omega))
        (by linarith)).trans hR.w622578
      top_le := hR.top_le
      w551512 := hR.w551512
      w904357 := hR.w904357
      w349825 := hR.w349825
      w848826 := hR.w848826 }
  unfold v052466.v820467
  intro P hP
  obtain ⟨h1, h2⟩ := w223238 P hP
  refine ⟨h1, h2.trans ?_⟩
  gcongr

def w755899 (κ : ℕ) (ω : v052466) (m : ℕ) (ℓ S wd : ℝ) (n q : ℕ) : Prop :=
  (∀ P ∈ ω.S, (P : ℝ) ^ n * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ q) ∧ Real.log q ≤ m * ℓ ^ 2

def w615563 (m : ℕ) (wd r : ℝ) (B : ℕ) : ℝ :=
  w478834 B * w985889 (w592532 m) * r * wd / (2 * B)

def w698318 (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 (w592532 m), Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B *
    w825613.v872073 (w063852 k (w615563 m wd r B) μ) (1 / (2 * ((B : ℝ) + 5))) (w492865 B) i

end w883580
