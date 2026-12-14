module
public import P.M64671
import P.M34549
import P.M11483
import P.M42796
import P.M34081
import P.M25131
import P.M62594
import P.M87313
import P.M00286
import P.M08896
import P.M51302
import P.M59346
import P.M63367
import P.M50030
import P.M52114

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

private theorem w460657 (W : w883580.w178017) (P : Nat.Primes) (w760178 : w036615) :
    (W.core P).v133105 (w760178.v480196 (W.core P).W') = w760178.v480196 (W.A.res P) := by
  unfold w036615.v480196 w457746
  rw [Core.w436187]
  congr 1
  exact (W.core P).F _ (w497121 _)

private theorem w823384 (W : w883580.w178017) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν : Type} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, w849085 n (a i))
    {E : ν → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o i => E i o) (w760178 : w036615) :
    -(∑ i, Cone.v296260 P n (a i)) ≤ w530770 (W.v896483 P n a E) (w760178.v480196 (W.A.res P)) := by
  rw [W.w220655 P h7, ← w460657 W P w760178, ((W.core P).w870966 _ _).1]
  exact Cone.w135128 (W.sys P h7) ha hE w760178

private theorem w543470 {σ : Type} [Fintype σ] {_ : DecidableEq σ} {m : ℕ} [NeZero m]
    {E : σ → w131897 → ZMod m} (hE : w369767 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    w369767 fun o α => w026286 E i j' s α o := by
  have h := w357961.w075803.w550942.w440379 hE hij (isUnit_one (M := ZMod m)) s
  simpa only [w026286, one_mul] using h

private theorem w781741 {K : Type} [Field K] (W : w058570 K) (w760178 : w036615) :
    w225675 (w760178.v480196 W) = w225675 (w760178.top W) := by
  have hnt : w760178.v480196 W ⊞₂ w760178.top W = 0 := w352282.v431133 (W := W) w760178
  have hsq : w225675 (w760178.v480196 W) ^ 2 + w225675 (w760178.top W) ^ 2 + 2 * w530770 (w760178.v480196 W) (w760178.top W) = 0 := by
    rw [← w909958, hnt, w986523]; ring
  have hip := w248048 (w760178.v480196 W) (w760178.top W)
  have w112245 : -(w225675 (w760178.v480196 W) * w225675 (w760178.top W)) ≤ w530770 (w760178.v480196 W) (w760178.top W) := by
    linarith [neg_abs_le (w530770 (w760178.v480196 W) (w760178.top W))]
  have h1 : (w225675 (w760178.v480196 W) - w225675 (w760178.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : w225675 (w760178.v480196 W) - w225675 (w760178.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

private theorem w692753 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L}
    {y : w.W.M.F} {r : ℕ} (hy : w327685 y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS : (r : ℝ) ≤ S) :
    w510657 y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have w157548 : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [w157548]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have w870350 : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast w870350) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

private theorem w154995 {X S B T c w094225 w157196 m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : w094225 ≤ B) (w215061 : w157196 ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    w094225 + w157196 + c * S * Real.log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have w966046 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have he : 2 * S / (1 / m) = 2 * S * m := by field_simp
  have w463900 : Real.log (2 * S / (1 / m)) ≤ 2 * S * (17 * X) := by
    rw [he]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : 2 * S * m ≤ 2 * S * (17 * X) := mul_le_mul_of_nonneg_left hm (by positivity)
    linarith only [this]
  have w823810 : 0 ≤ Real.log (2 * S / (1 / m)) := by
    rw [he]; apply Real.log_nonneg
    have w555566 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hX])
    have h1 : (1 : ℝ) ≤ S := by rw [hS]; linarith only [w555566]
    nlinarith only [h1, hm1]
  have w562137 : c ≤ X := hc.trans hT
  have h1 : c * S * Real.log (2 * S / (1 / m)) ≤ X * S * (2 * S * (17 * X)) := by
    have := mul_le_mul_of_nonneg_right w562137 hS0.le
    exact mul_le_mul this w463900 w823810 (by positivity)
  have h2 : X * S * (2 * S * (17 * X)) = 1360000 * X ^ 8 := by rw [hS]; ring
  have w404670 : 0 ≤ T := hc0.trans hc
  have h3 : w157196 ≤ X * (X + 1) := w215061.trans (mul_le_mul w562137 (by linarith only [hT]) (by linarith only [w404670]) w966046)
  have hX2 : X * (X + 1) + X ≤ X ^ 8 := by
    have a1 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith only [hX]) (by norm_num)
    have w747348 : 100 * X ≤ X ^ 2 := by nlinarith only [hX]
    have w583709 : 100 * X ^ 2 ≤ X ^ 3 := by
      have := mul_le_mul_of_nonneg_left w747348 w966046
      nlinarith only [this]
    nlinarith only [a1, w747348, w583709, hX]
  linarith only [h1, h2, h3, hX2, hDz, hB, pow_nonneg w966046 8]

private theorem w929987 {X S w448691 T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (w857782 : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (w954584 : w448691 ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * w448691 / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have w966046 : 0 < X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have w404670 : 0 < T := by linarith only [w857782]
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 2 * (T / (4 * S) * Λ) = T * Λ / (8 * S) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : c * w448691 ≤ T * (2 * 10 ^ 6 * X ^ 8) := by
    calc c * w448691 ≤ c * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_left w954584 hc0
      _ ≤ T * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) = T * (32 * 10 ^ 8 * X ^ 11) := by rw [hS]; ring
  have h3 : (32 * 10 ^ 8 : ℝ) ≤ X ^ 79 := by
    have : (100 : ℝ) ^ 79 ≤ X ^ 79 := pow_le_pow_left₀ (by norm_num) hX 79
    linarith only [this, show (32 * 10 ^ 8 : ℝ) ≤ 100 ^ 79 by norm_num]
  have h4 : 32 * 10 ^ 8 * X ^ 11 ≤ Λ := by
    have : X ^ 90 = X ^ 79 * X ^ 11 := by ring
    nlinarith only [h3, this, hΛ, pow_pos w966046 11]
  have h5 : c * w448691 * (8 * S) ≤ T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith only [h5, h2, h4, w404670]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : w178017 L} {ω : v052466} {n : ℕ} {T w139207 w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {w501155 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L}
  {cN : Fin k → ℤ} {D : w904492.v999155 w.W.M k}

theorem w497680 (hI : w450954 w ω n T w139207 w838590 τ w453407 ε e₁ R B j w501155 b k V cN D) :
    ∀ w760178 : w036615, w225675 (w760178.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -w501510 n b - 10 * (e₁ + 3) * T ≤ w530770 (D.z v) (w760178.v480196 w.W) := by
  let _ : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  intro w760178 htop v
  have hT := hI.hT
  have w857782 : (1 : ℝ) ≤ T := by linarith only [hT]
  have w809222 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have w243605 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [w809222]) hε0.le
      linarith only [h5, hI.hε]
  have w015969 : 1 ≤ w139207 := by linarith only [hI.w342570]
  have hR1 : 1 ≤ R := by linarith only [hI.w065041, show 0 ≤ w139207 ^ 2 * T ^ 2 by positivity]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w594065 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  have w623329 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hI.hcard, hD1, w594065]
  have w900837 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.v462080, Fintype.card_eq_nat_card]
    exact IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
  have w349016 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, w900837]; push_cast; linarith only [hI.hcard]
  have hnN : w225675 (w760178.v480196 w.W) = w225675 (w760178.top w.W) := w781741 _ w760178
  have w679808 : 0 ≤ w225675 (w760178.v480196 w.W) := w603083 _
  have w985898 : w225675 (w760178.v480196 w.W) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have w176502 : w225675 (w760178.v480196 w.W) ≤ T := by
    have w369358 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ w679808 (by linarith only [hT]) two_ne_zero).1 (w985898.trans w369358)
  have w473301 : 1 ≤ w139207 * T := by nlinarith only [w015969, w857782]
  have w362905 : w139207 * T ≤ R := by
    have : w139207 * T ≤ (w139207 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [w473301]) w473301
    linarith only [this, hI.w065041, show (w139207 * T) ^ 2 = w139207 ^ 2 * T ^ 2 by ring]
  set X : ℝ := R + B + T + 100 with w836095
  have hB0 : 0 ≤ B := le_trans (w.w488754 (hI.hfin v)) (hI.hD v)
  have w599529 : 100 ≤ X := by linarith only [w836095, hR1, hB0, hT]
  have w966046 : 0 < X := by linarith only [w599529]
  have w018205 : T ≤ X := by linarith only [w836095, hR1, hB0]
  have hBX : B ≤ X := by linarith only [w836095, hR1, hT]
  set e' : ℝ := 1 / (16 * X) with w707836
  have he'0 : 0 < e' := by positivity
  have w083123 : e' ≤ 1 := by
    rw [w707836, div_le_one (by positivity)]; linarith only [w599529]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have w290392 : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have w964511 : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, w599529]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [w290392, w599529])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with w930953
  have w522544 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) w290392
  set S : ℝ := 200 * X ^ 3 with w677583
  have hS0 : 0 < S := by positivity
  have w555566 : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [w599529])
    nlinarith only [this, w966046]
  have w626069 := w504969 w w760178 w857782 he'0 w083123 w176502
  obtain ⟨y, w971534, w508645, w215061, hdy, -⟩ := w.w533790 w626069 w522544
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [w707836]; field_simp; ring
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) w018205 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [w599529])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [w599529])
    rw [h1, w677583]
    nlinarith only [h2, h3, h4, w966046]
  have w528645 : w510657 y δ S := w093547 w508645 hyS
  have w917482 : w510657 (D.z v) δ S := by
    rw [w930953]
    refine w692753 (D.int v) hm1 ?_
    linarith only [hI.hR v, w836095, hB0, hT, w555566, w677583]
  have w386953 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [w599529])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [w599529])
    linarith only [h3, h4, w677583]
  obtain ⟨-, w480227, -⟩ := w.w567268 w522544 w386953 (hI.hfin v) w971534 w917482 w528645
  have hK0 : 0 < T / (4 * S) := by positivity
  have w062960 := w.w597227 hI.hω (fun q => w.w046855 q (D.z v) y S)
    (fun q => (w514036.w694894 w q (hI.hfin v) w971534 hS0).1) w480227 hK0
  have w954584 : w.v319926 (D.z v) + w.v319926 y + w.w809109 * S * Real.log (2 * S / δ) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    have w628739 : 0 ≤ w.w809109 := le_trans (by linarith only [hD1]) w.w284840
    exact w154995 (m := (m : ℝ)) w599529 w677583 hBX w018205 hI.w916902 w628739 (hI.hD v)
      (w215061.trans (le_of_eq (by ring))) (by exact_mod_cast hm1) w964511
  have w757845 : X ^ 90 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ w966046.le ?_ 90) hI.hΛ
    nlinarith only [w966046, w809222]
  have w531659 := w929987 w599529 w677583 w857782 w623329 (by linarith only [hD1]) w757845 w954584
  obtain ⟨P, w572634, w468597, w398441⟩ :=
    v052466.w953472.exists ω (v052466.w953472.v873474 ω (hI.w833458 v) w062960) (by linarith only [w531659, w243605])
  have w476896 : P ∈ w.w467740 := hI.hω (Finset.mem_coe.2 w572634)
  obtain ⟨E, hE⟩ := hI.w058702 P w572634
  have h7 := ω.w899016 P w572634
  have hd := w468597 E hE
  have w446405 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have w713276 : ((none, w501155) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), w501155) := by simp
  have hU : w369767 fun o i =>
      w026286 E (none, w501155) (some (.inr j), w501155) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n)) i o := by
    convert w543470 hE.1 w713276 ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))
  obtain ⟨w859874, hLc⟩ : ∃ w859874 : (w.A.res P).M.F, w859874 = w.v886128.v896483 P n b
      (w026286 E (none, w501155) (some (.inr j), w501155) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))) := ⟨_, rfl⟩
  have w718289 : dist (w.v040221 P (D.z v)) w859874 ≤ e₁ := by rw [hLc]; exact hd
  have w749115 : ∑ i, Cone.v296260 P n (b i) = w501510 n b :=
    (w823429 w.w012600 b hI.hb (fun i m' μ h =>
      ⟨(hI.hsupp i m' μ h).1, lt_of_lt_of_le (hI.hsupp i m' μ h).2 (hI.w884369 P w572634)⟩)).2
  have w113169 : -w501510 n b ≤ w530770 w859874 (w760178.v480196 (w.A.res P)) := by
    rw [hLc, ← w749115]; exact w823384 w.v886128 P h7 hI.hb hU w760178
  have w607361 : w225675 w859874 ≤ w139207 * T := by
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * n * Real.log P) ≤ T := by
      have w308160 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have w728137 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log P ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul w349016 (hI.hn P w572634) w308160 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt w728137
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hnl := w.v886128.w555798 P h7 hI.hb (ϱ := w139207.toNNReal)
      (fun i μ _ => by simpa using Real.toNNReal_le_toNNReal (hI.w536209 i 0 μ)) hU
    have w197103 : ((w139207.toNNReal : ℝ≥0) : ℝ) = w139207 := Real.coe_toNNReal _ (by linarith only [w015969])
    rw [w197103] at hnl
    rw [hLc]
    exact hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [w015969]))
  have w407919 : w225675 (w.v040221 P (D.z v)) = w225675 (D.z v) := (w.w986725 w476896 (D.z v)).2
  have w663348 : w225675 (D.z v) ≤ 2 * X := by
    have h1 := dist_triangle (w.v040221 P (D.z v)) w859874 0
    have e1 : w225675 (w.v040221 P (D.z v)) = dist (w.v040221 P (D.z v)) 0 := rfl
    have e2 : w225675 w859874 = dist w859874 0 := rfl
    have w536209 : w139207 ≤ w139207 * T := le_mul_of_one_le_right (by linarith only [w015969]) w857782
    linarith only [h1, e1, e2, w718289, w607361, w407919, hI.he₁, w362905, w536209, w836095, hB0, hT]
  have w617129 : w.v040221 P (w760178.v480196 w.W) = w760178.v480196 (w.A.res P) := by
    unfold w036615.v480196
    rw [w.w437036 w476896, w.w772923 w476896]
  have w669958 : w225675 (w760178.v480196 (w.A.res P)) = w225675 (w760178.v480196 w.W) := by
    rw [← w617129]; exact (w.w986725 w476896 _).2
  have w700477 := w514036.w694894 w (w.w526876 P w476896) (hI.hfin v) w971534 hS0
  have w924906 : dist (D.z v) y ^ 2 ≤ dist (w.v040221 P (D.z v)) (w.v040221 P y) ^ 2 +
      8 * S * w.w046855 (w.w526876 P w476896) (D.z v) y S := by
    rw [w.w374367 w476896, w.w374367 w476896]; exact w700477.2.2
  have hcol : w.w046855 (w.w526876 P w476896) (D.z v) y S < T / (4 * S) := w398441 w476896
  have hC : 4 * S * w.w046855 (w.w526876 P w476896) (D.z v) y S < T := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).1 hcol
    linarith only [this]
  have w180622 := v758105 (D.z v) y
  have w651116 := v758105 (w.v040221 P (D.z v)) (w.v040221 P y)
  rw [w407919, (w.w986725 w476896 y).2] at w651116
  have w757238 : w530770 (w.v040221 P (D.z v)) (w.v040221 P y) ≤ w530770 (D.z v) y + T := by
    linarith only [w924906, w180622, w651116, hC]
  have hdist : dist y (w760178.v480196 w.W) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, w707836]
  have hdr : dist (w.v040221 P y) (w760178.v480196 (w.A.res P)) ≤ dist y (w760178.v480196 w.W) := by
    rw [← w617129]; exact w.w412318 P _ _
  have hA : w225675 (D.z v) * dist y (w760178.v480196 w.W) ≤ 3 / 8 := by
    have := mul_le_mul w663348 hdist dist_nonneg (by linarith only [w966046])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hA' : w225675 (w.v040221 P (D.z v)) * dist (w.v040221 P y) (w760178.v480196 (w.A.res P)) ≤ 3 / 8 := by
    rw [w407919]; exact (mul_le_mul_of_nonneg_left hdr (w603083 _)).trans hA
  have w872062 : w225675 (D.z v) * dist (w760178.v480196 w.W) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  have hB' : w225675 (w760178.v480196 (w.A.res P)) * dist (w.v040221 P (D.z v)) w859874 ≤ e₁ * T := by
    rw [w669958, mul_comm]; exact mul_le_mul w718289 w176502 w679808 w446405
  have h2 := w366186 (w760178.v480196 (w.A.res P)) (w.v040221 P (D.z v)) w859874
  rw [w044525 (w760178.v480196 (w.A.res P)) (w.v040221 P (D.z v)), w044525 (w760178.v480196 (w.A.res P)) w859874] at h2
  have h4 := w366186 (w.v040221 P (D.z v)) (w.v040221 P y) (w760178.v480196 (w.A.res P))
  have h5 := w366186 (D.z v) (w760178.v480196 w.W) y
  have h2' := (abs_le.1 h2).1
  have w110434 := (abs_le.1 h4).1
  have w095809 := (abs_le.1 h5).1
  have w706548 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [w446405, w857782]
  linarith only [w113169, h2', w110434, w095809, w757238, hA', w872062, hB', w706548]

end w883580.Field.v690086
