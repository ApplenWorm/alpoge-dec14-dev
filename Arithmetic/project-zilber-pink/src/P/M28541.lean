module

public import P.M53389
public import P.M69870
public import P.M42384
import P.M62594
import P.M59346
import P.M61922
import P.M87313
import P.M00286
import P.M08896
import P.M51302
import P.M30227
import P.M63367
import P.M52114
import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w691244
open w357961 w357961.w080701 w903466 w904492

private theorem w583338 (w : w178017) (P : Nat.Primes) (w760178 : w036615) :
    w.A.w420401 P (w760178.v480196 w.A.tow058570) = w760178.v480196 (w.A.res P) := by
  unfold w036615.v480196 w457746
  rw [w484024, v746865.w576876 _ _ (w497121 _)]

private theorem w087925 (w : w178017) (P : Nat.Primes) (w760178 : w036615) :
    (w.core P).v133105 (w760178.v480196 (w.core P).W') = w760178.v480196 (w.A.res P) := by
  unfold w036615.v480196 w457746
  rw [Core.w436187]
  congr 1
  exact (w.core P).F _ (w497121 _)

variable (w : w178017) {ω : v052466} {n : ℕ} {T w139207 lo hi w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)

private theorem w368511 {A : v746865} {y : A.M.F} {r : ℕ} (hy : w327685 y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ}
    (hS : (r : ℝ) ≤ S) : w510657 y (1 / (m : ℝ)) S := by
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

private theorem w259887 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m]
    {E : σ → w131897 → ZMod m} (hE : w369767 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    w369767 fun o α => w026286 E i j' s α o := by
  have h := w357961.w075803.w550942.w440379 hE hij (isUnit_one (M := ZMod m)) s
  simpa only [w026286, one_mul] using h

private theorem w490669 {K : Type} [Field K] (W : w058570 K) (w760178 : w036615) :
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

private theorem w725169 {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) :
    w501510 n b = w501510 n (fun b' : σ₁ => b (some (.inr b'))) + (w604244 n (b none) +
      w501510 n (fun a : σ₀ => b (some (.inl a)))) := by
  unfold w501510
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  ring

private theorem w980751 {X S w448691 T Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (w857782 : 1 ≤ T)
    (hΛ : X ^ 80 ≤ Λ) (w954584 : w448691 ≤ 3 * 10 ^ 9 * X ^ 7) : 8 * S * w448691 ≤ T * Λ := by
  have w966046 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h1 : 8 * S * w448691 ≤ 8 * S * (3 * 10 ^ 9 * X ^ 7) := mul_le_mul_of_nonneg_left w954584 (by positivity)
  have h2 : 8 * S * (3 * 10 ^ 9 * X ^ 7) = 48 * 10 ^ 11 * X ^ 10 := by rw [hS]; ring
  have h3 : (48 * 10 ^ 11 : ℝ) ≤ X ^ 70 := by
    have : (100 : ℝ) ^ 70 ≤ X ^ 70 := pow_le_pow_left₀ (by norm_num) hX 70
    linarith only [this, show (48 * 10 ^ 11 : ℝ) ≤ 100 ^ 70 by norm_num]
  have h4 : 48 * 10 ^ 11 * X ^ 10 ≤ X ^ 80 := by
    have : X ^ 80 = X ^ 70 * X ^ 10 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have w437587 : 0 ≤ Λ := le_trans (by positivity) hΛ
  have h5 : Λ ≤ T * Λ := le_mul_of_one_le_left w437587 w857782
  linarith only [h1, h2, h4, hΛ, h5]

private theorem w309050 {X S B T w094225 w157196 m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hDz : w094225 ≤ B) (w215061 : w157196 ≤ 2000 * (T + 1)) (hm1 : 1 ≤ m) (hm : m ≤ 17 * X) :
    w094225 + w157196 + 2000 * S * Real.log (2 * S / (1 / m)) ≤ 3 * 10 ^ 9 * X ^ 7 := by
  have w966046 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have w463900 : Real.log (2 * S / (1 / m)) ≤ 2 * S * m := by
    have : 2 * S / (1 / m) = 2 * S * m := by field_simp
    rw [this]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
  have h1 : 2000 * S * Real.log (2 * S / (1 / m)) ≤ 2000 * S * (2 * S * (17 * X)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact w463900.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h2 : 2000 * S * (2 * S * (17 * X)) = 2720 * 10 ^ 6 * X ^ 7 := by rw [hS]; ring
  have hX1 : X ≤ X ^ 7 := by
    have : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ (by linarith only [hX])
    calc X = X * 1 := by ring
      _ ≤ X * X ^ 6 := mul_le_mul_of_nonneg_left this w966046
      _ = X ^ 7 := by ring
  have w394813 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ (by linarith only [hX])
  linarith only [h1, h2, hX1, w394813, hDz, w215061, hB, hT]

theorem w313434 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, w849085 n (b α))
    (w342570 : 100 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (he₁ : e₁ ≤ w139207)
    (w065041 : w139207 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590)
    (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) (hV : ∀ α, Loc (V α))
    (w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (hτ : 0 ≤ τ) (w727537 : τ ≤ w453407) (w052836 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * w453407 ≤ 1 / 2)
    (hc : Function.Injective c) (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (w968356 : ω.w953472 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = w320320 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.w152852 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    ∀ w760178 : w036615, w225675 (w760178.top w.A.tow058570) ^ 2 ≤ 3 * T → ∀ v,
      -(w501510 n (fun b' : σ₁ => b (some (.inr b'))) + (w604244 n (b none) +
        w501510 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        w530770 (D.z v) (w760178.v480196 w.A.tow058570) := by
  intro w760178 htop v
  have w857782 : (1 : ℝ) ≤ T := by linarith only [hT]
  have w809222 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w243605 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [w809222]) hε0.le
      linarith only [h5, hε]
  have w015969 : 1 ≤ w139207 := by linarith only [w342570]
  have hR1 : 1 ≤ R := by linarith only [w065041, show 0 ≤ w139207 ^ 2 * T ^ 2 by positivity]
  have hnN : w225675 (w760178.v480196 w.A.tow058570) = w225675 (w760178.top w.A.tow058570) := w490669 _ w760178
  have w679808 : 0 ≤ w225675 (w760178.v480196 w.A.tow058570) := w603083 _
  have w985898 : w225675 (w760178.v480196 w.A.tow058570) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have w176502 : w225675 (w760178.v480196 w.A.tow058570) ≤ T := by
    have w369358 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ w679808 (by linarith only [hT]) two_ne_zero).1 (w985898.trans w369358)
  have w473301 : 1 ≤ w139207 * T := by nlinarith only [w015969, w857782]
  have w362905 : w139207 * T ≤ R := by
    have : w139207 * T ≤ (w139207 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [w473301]) w473301
    linarith only [this, w065041, show (w139207 * T) ^ 2 = w139207 ^ 2 * T ^ 2 by ring]
  have w484762 : w225675 (D.z v) ≤ 2 * R := by
    obtain ⟨P₀, w724075, hP₀⟩ := v052466.w953472.exists ω (w833458 v) (lt_of_le_of_lt w243605 (by norm_num))
    obtain ⟨E₀, w636585⟩ := w058702 P₀ w724075
    have h7 := ω.w899016 P₀ w724075
    have hd := hP₀ E₀ w636585
    have hU := w259887 w636585.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))
    have hnl := w.w555798 P₀ h7 hb (ϱ := w139207.toNNReal)
      (fun α μ _ => by simpa using Real.toNNReal_le_toNNReal (w536209 α 0 μ)) hU
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log P₀) ≤ T := by
      have w308160 : 0 ≤ (n : ℝ) * Real.log P₀ :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P₀.2.one_lt.le))
      have w728137 : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log P₀ ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hcard (hn P₀ w724075) w308160 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt w728137
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have w197103 : ((w139207.toNNReal : ℝ≥0) : ℝ) = w139207 := Real.coe_toNNReal _ (by linarith only [w015969])
    rw [w197103] at hnl
    have w702370 : w225675 (w.v896483 P₀ n b (w026286 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n)))) ≤ w139207 * T :=
      hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [w015969]))
    have w631905 : w225675 (w.A.w420401 P₀ (D.z v)) ≤ e₁ + w139207 * T := by
      generalize w.v896483 P₀ n b (w026286 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))) = L
        at hd w702370
      have h1 := dist_triangle (w.A.w420401 P₀ (D.z v)) L 0
      have e1 : w225675 (w.A.w420401 P₀ (D.z v)) = dist (w.A.w420401 P₀ (D.z v)) 0 := rfl
      have e2 : w225675 L = dist L 0 := rfl
      rw [e1]
      linarith only [h1, hd, w702370, e2]
    rw [v746865.w466093] at w631905
    linarith only [w631905, he₁, w015969, w857782, w362905, show w139207 ≤ w139207 * T from le_mul_of_one_le_right (by linarith only [w015969]) w857782]
  set X : ℝ := R + B + T + 100 with w836095
  have hB0 : 0 ≤ B := le_trans (w.d.w285291 (hfin v)) (hD v)
  have w599529 : 100 ≤ X := by linarith only [w836095, hR1, hB0, hT]
  have w966046 : 0 < X := by linarith only [w599529]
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
  have w555566 : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [w599529])
    nlinarith only [this, w966046]
  have w626069 := w504969 w w760178 w857782 he'0 w083123 w176502
  obtain ⟨y, w971534, w508645, w215061, hdy, -⟩ := w.w533790 w626069 w522544
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [w707836]; field_simp; ring
    have w018205 : T ≤ X := by linarith only [w836095, hR1, hB0]
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) w018205 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [w599529])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [w599529])
    rw [h1, w677583]
    nlinarith only [h2, h3, h4, w966046]
  have w528645 : w510657 y δ S := w093547 w508645 hyS
  have w917482 : w510657 (D.z v) δ S := by
    rw [w930953]
    refine w368511 (D.int v) hm1 ?_
    linarith only [hR v, w836095, hB0, hT, w555566, w677583]
  have w386953 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [w599529])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [w599529])
    linarith only [h3, h4, w677583]
  obtain ⟨-, w480227, -⟩ := w.w567268 w522544 w386953 (hfin v) w971534 w917482 w528645
  set w448691 : ℝ := w.d.D (D.z v) + w.d.D y + 2000 * S * Real.log (2 * S / δ) with w170025
  have hK0 : 0 < T / (4 * S) := by positivity
  have w062960 := ω.w965994 (fun P => w.A.v345744 P (D.z v) y) (fun P => v746865.w643934 P _ _) hK0 (w480227 ω.S)
  have w954584 : w448691 ≤ 3 * 10 ^ 9 * X ^ 7 := by
    have w018205 : T ≤ X := by linarith only [w836095, hR1, hB0]
    have hBX : B ≤ X := by linarith only [w836095, hR1, hT]
    have := w309050 (m := (m : ℝ)) w599529 w677583 hBX w018205 (hD v) w215061 (by exact_mod_cast hm1) w964511
    exact this
  have w757845 : X ^ 80 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ w966046.le ?_ 80) hΛ
    nlinarith only [w966046, w809222]
  have w376869 := w980751 w599529 w677583 w857782 w757845 w954584
  have w531659 : w448691 / (T / (4 * S) * ω.Λ) ≤ 1 / 2 := by
    have w437587 : 0 < ω.Λ := ω.w077387
    have w007448 : 0 < T / (4 * S) * ω.Λ := by positivity
    rw [div_le_iff₀ w007448]
    have e : 1 / 2 * (T / (4 * S) * ω.Λ) = T * ω.Λ / (8 * S) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith only [w376869, show w448691 * (8 * S) = 8 * S * w448691 by ring]
  obtain ⟨P, w572634, w468597, w398441⟩ := v052466.w953472.exists ω (v052466.w953472.v873474 ω (w833458 v) w062960) (by linarith only [w531659, w243605])
  obtain ⟨E, hE⟩ := w058702 P w572634
  have h7 := ω.w899016 P w572634
  have hd := w468597 E hE
  have w446405 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hU := w259887 hE.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P : ℕ) ^ n))
  have hneg := Cone.w135128 (w.sys P h7) hb hU w760178
  have w749115 : ∑ α, Cone.v296260 P n (b α) = w501510 n b := by
    have := (w823429 w.w012600 b hb (fun α m μ h =>
      ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (w884369 P w572634)⟩)).2
    exact this
  have w113169 : w530770 (w.v896483 P n b (w026286 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))))
      (w760178.v480196 (w.A.res P)) ≥ -w501510 n b := by
    rw [w.w220655 P h7, ← w087925 w P w760178, ((w.core P).w870966 _ _).1, ← w749115]
    exact hneg
  generalize w.v896483 P n b (w026286 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))) = L at hd w113169
  have w669958 : w225675 (w760178.v480196 (w.A.res P)) = w225675 (w760178.v480196 w.A.tow058570) := by
    rw [← w583338, v746865.w466093]
  have hnz : w225675 (w.A.w420401 P (D.z v)) = w225675 (D.z v) := v746865.w466093 _ _
  have h2 := w366186 (w760178.v480196 (w.A.res P)) (w.A.w420401 P (D.z v)) L
  have h3 := (v622112.w462413 w.d w522544 (hfin v) w971534 w917482 w528645 P).2
  have h4 := w366186 (w.A.w420401 P (D.z v)) (w.A.w420401 P y) (w760178.v480196 (w.A.res P))
  have h5 := w366186 (D.z v) (w760178.v480196 w.A.tow058570) y
  have hdr : dist (w.A.w420401 P y) (w760178.v480196 (w.A.res P)) ≤ dist y (w760178.v480196 w.A.tow058570) := by
    rw [← w583338]; exact w.w429674 P _ _
  have hdist : dist y (w760178.v480196 w.A.tow058570) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, w707836]
  have w663348 : w225675 (D.z v) ≤ 2 * X := by linarith only [w484762, w836095, hB0, hT]
  have hA : w225675 (D.z v) * dist y (w760178.v480196 w.A.tow058570) ≤ 3 / 8 := by
    have := mul_le_mul w663348 hdist dist_nonneg (by linarith only [w966046])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hB : e₁ * w225675 (w760178.v480196 w.A.tow058570) ≤ e₁ * T := mul_le_mul_of_nonneg_left w176502 w446405
  have hC : 4 * S * w.A.v345744 P (D.z v) y < T := by
    have hS0 : 0 < 4 * S := by positivity
    have := (lt_div_iff₀ hS0).1 (by simpa [mul_comm] using w398441)
    linarith only [this, show w.A.v345744 P (D.z v) y * (4 * S) = 4 * S * w.A.v345744 P (D.z v) y by ring]
  have hD1 : dist (w.A.w420401 P (D.z v)) L ≤ e₁ := hd
  have hB' : w225675 (w760178.v480196 (w.A.res P)) * dist (w.A.w420401 P (D.z v)) L ≤ e₁ * w225675 (w760178.v480196 w.A.tow058570) := by
    rw [w669958, mul_comm]; exact mul_le_mul_of_nonneg_right hD1 w679808
  have hA' : w225675 (w.A.w420401 P (D.z v)) * dist (w.A.w420401 P y) (w760178.v480196 (w.A.res P)) ≤ 3 / 8 := by
    rw [hnz]; exact (mul_le_mul_of_nonneg_left hdr (w603083 _)).trans hA
  have w872062 : w225675 (D.z v) * dist (w760178.v480196 w.A.tow058570) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  rw [w044525 (w760178.v480196 (w.A.res P)) (w.A.w420401 P (D.z v)), w044525 (w760178.v480196 (w.A.res P)) L] at h2
  rw [← w725169]
  have h2' := (abs_le.1 h2).1
  have w110434 := (abs_le.1 h4).1
  have w095809 := (abs_le.1 h5).1
  have w706548 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [w446405, w857782]
  linarith only [w113169, h2', h3, w110434, w095809, hA', w872062, hB, hB', hC, w706548]

end w883580.w691244
