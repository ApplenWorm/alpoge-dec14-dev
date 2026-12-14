module
public import P.M19981
public import P.M47358
public import P.M33898
public import P.M21425
public import P.M45489

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086.v893965
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {w886607 : w911996 D} {n : ℕ}
  {w651553 w479881 : w131897 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset v642603}
  {G : Subgroup w328301} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → w131897 → ℤ} {ε₁ δ' δ M η w009972 ζ ρ : ℝ}

private theorem w554883 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    v376252 p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold v376252
  calc ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (a i)) (w883580.v036057 p (a i))
      = ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (a i * a i)) (w883580.v036057 p (fun _ => 1)) :=
        Finset.sum_congr rfl fun i _ => w812913.w585520 fun μ _ => by simp
    _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => w812913.w922977 (by positivity)
          (fun μ _ => by
            have h1 := ha i μ
            have h2 := (a i μ).2
            simp only [Pi.mul_apply, NNReal.coe_mul]
            nlinarith) (fun μ _ => by simp)
    _ = n * (B ^ 2 * Real.log p) := by simp

private theorem w119752 {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (a b c : ι → ℝ) (B C X Z : ℝ) (hC : 0 ≤ C)
    (w167635 : ∀ x, P x → b x ≤ a x / 2 + (1 / 2) * (B + c x + C))
    (hR : (𝔼 x, if P x then a x else 0) ≤ (𝔼 x, if P x then b x else 0) + X)
    (hE : (𝔼 x, if P x then c x else 0) ≤ Z) :
    (𝔼 x, if P x then a x - B else 0) ≤ 2 * X + Z + C := by
  have h1 : ∀ x ∈ (Finset.univ : Finset ι), (if P x then a x - B else 0) ≤
      2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C := by
    intro x _
    split_ifs with h
    · have := w167635 x h
      linarith
    · linarith
  calc (𝔼 x, if P x then a x - B else 0)
      ≤ 𝔼 x, (2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C) :=
        Finset.expect_le_expect h1
    _ = 2 * (𝔼 x, if P x then a x else 0) - 2 * (𝔼 x, if P x then b x else 0) +
          (𝔼 x, if P x then c x else 0) + C := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_sub_distrib,
          ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    _ ≤ 2 * X + Z + C := by linarith

private theorem w977173 {k t lam M δ ζ ε₁ ρ L : ℝ} (hk : 3 ≤ k) (ht : 1 ≤ t) (w605702 : lam = k * t)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hε0 : 0 ≤ ε₁) (hε : ε₁ ≤ δ) (hL : L ≤ M) (hρ : 0 ≤ ρ) :
    2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 + 8 * t * M ^ 2 * (13 * t * M ^ 2))) +
        1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁ ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) := by
  subst w605702
  have w532320 : 0 < k := by linarith
  have w846707 : 0 < t := by linarith
  have w646646 : 0 < M := by linarith
  have w627551 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have w847205 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have w054813 : 0 ≤ M ^ 4 := by positivity
  have hA : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 := by positivity
  have w421561 : 0 ≤ k * t ^ 2 * M ^ 4 := by positivity
  have w039145 : 0 ≤ k ^ 2 * t * M ^ 4 := by positivity
  have hD : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by positivity
  have hR : 10 ^ 5 * (k * t) ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) =
      10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) + 10 ^ 5 * (k * t ^ 2 * M ^ 4) + 10 ^ 5 * (k ^ 2 * t * M ^ 4) +
        10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ) := by
    first | (field_simp; ring) | field_simp
  have w857782 : 2 * (k * (10 ^ 4 * t * (k * t) * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
      8 * t * M ^ 2 * (13 * t * M ^ 2))) = 2 * 10 ^ 4 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) +
        336 * (k * t ^ 2 * M ^ 4) := by ring
  have w966046 : 0 ≤ t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ := by positivity
  have h3a : L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤
      M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right hL w966046
  have hX : M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      M * t ^ 2 + M * k ^ 2 + M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) := by ring
  have w233372 : M * t ^ 2 ≤ k * t ^ 2 * M ^ 4 := by
    calc M * t ^ 2 ≤ M ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right w627551 (sq_nonneg t)
      _ = 1 * (t ^ 2 * M ^ 4) := by ring
      _ ≤ k * (t ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = k * t ^ 2 * M ^ 4 := by ring
  have w300559 : M * k ^ 2 ≤ k ^ 2 * t * M ^ 4 := by
    calc M * k ^ 2 ≤ M ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_right w627551 (sq_nonneg k)
      _ = 1 * (k ^ 2 * M ^ 4) := by ring
      _ ≤ t * (k ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = k ^ 2 * t * M ^ 4 := by ring
  have w658379 : M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by
    have w809222 : k ^ 2 + 2 ≤ k ^ 3 := by nlinarith
    have h1 : M * (k ^ 2 + 2) ≤ M ^ 4 * k ^ 3 :=
      mul_le_mul w627551 w809222 (by positivity) w054813
    calc M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) = M * (k ^ 2 + 2) * ((k * t) ^ 2 * ρ) := by ring
      _ ≤ M ^ 4 * k ^ 3 * ((k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by ring
  have w216720 : 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ ≤ 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by
    have h1 : M ^ 3 * ε₁ ≤ M ^ 4 * δ := mul_le_mul w847205 hε hε0 w054813
    calc 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ = 320 * ((k * t) ^ 2 * (M ^ 3 * ε₁)) := by ring
      _ ≤ 320 * ((k * t) ^ 2 * (M ^ 4 * δ)) := by gcongr
      _ = 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by ring
  rw [hR, w857782]
  have w582487 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * δ := by positivity
  have w695186 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ) := by positivity
  have w898405 : 1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      1 / 2 * (L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ)) := by ring
  rw [w898405]
  have w461626 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * ζ := by positivity
  linarith
open Classical in
theorem w772499 (F : w862803 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η w009972 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if w618067 (w102199 p (sl ∘ ν) G) (w739813 p N') x then
        w225675 (w504988 p (w102199 p (sl ∘ ν) G) (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om)) else 0) ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  haveI : Nonempty Θ := F.lifts.w825256
  have hy := F.hyps
  have w038255 : 1 ≤ t := F.ht
  have hM1 : 1 ≤ M := F.hM
  have w809222 : (3 : ℝ) ≤ k := by exact_mod_cast F.w809222
  have w460233 : 0 ≤ ε₁ := F.w604623.trans F.w472162
  have w644197 : ε₁ ≤ δ ^ 2 := by linarith [F.w553653, F.hη, F.w604525]
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.w522544]
  have w331152 : ε₁ ≤ 1 := w644197.trans F.hδ1
  have w141139 : ε₁ ≤ δ := w644197.trans (by nlinarith [F.w522544])
  have w740422 : 0 ≤ lam := by rw [hy.w193262]; positivity
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have w438011 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → ∀ i μ, (a i μ : ℝ) ≤ 4 * M := by
    intro a ha i μ
    have := ha i μ
    linarith [F.hSM, F.hn]
  have w156420 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → v376252 p n a a ≤ 16 * M ^ 3 := by
    intro a ha
    refine (w554883 (by linarith) (w438011 a ha)).trans ?_
    have := F.hnp
    nlinarith [sq_nonneg M]
  have w749884 : v376252 p n (pS t lam e om n) (pS t lam e om n) + v376252 p n (w571447 t lam e om n) (w571447 t lam e om n) ≤
      32 * M ^ 3 := by
    have h1 := w156420 _ fun i μ => (w162517 hy i μ).1
    have h2 := w156420 _ fun i μ => (w162517 hy i μ).2.1
    linarith
  have w886484 : 1 ≤ 32 * M ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hM1]
  have w167635 : ∀ x : Fin k → Θ × G, w618067 (w102199 p (sl ∘ ν) G) (w739813 p N') x →
      (∑ j, w064874 w886607 n w651553 w479881 t lam e om F.T.β.η (w102199 p (sl ∘ ν) G (x j))
          (w504988 p (w102199 p (sl ∘ ν) G) (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν)) x)) -
          (w504988 p (w102199 p (sl ∘ ν) G) (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν)) x).v201174 ≤
        w225675 (w504988 p (w102199 p (sl ∘ ν) G) (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν)) x) ^ 2 / 2 +
          (1 / 2) * (lam ^ 2 * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om)) +
            w469653 (w914753 p (sl ∘ ν) G x) t lam e om n + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁) := by
    intro x hx
    set w := w504988 p (w102199 p (sl ∘ ν) G) (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν)) x with hw
    let v : Fin k → OnePoint (ZMod p) := fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
    have w394419 : ∀ j, w102199 p (sl ∘ ν) G (x j) = v343061 (K := w702044 p) p (v j) := fun j => rfl
    have w422795 : Function.Injective v := fun i j hij => hx.1 (by simp only [Function.comp_apply, w394419, hij])
    have hsum : ∑ j, w064874 w886607 n w651553 w479881 t lam e om F.T.β.η (w102199 p (sl ∘ ν) G (x j)) w =
        ∑ u ∈ w914753 p (sl ∘ ν) G x, (w628217.v748064 (v343061 (K := w702044 p) p u)
          (t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881 u) w - t * w530770 F.T.β.η w) := by
      rw [w914753, Finset.sum_image (fun i _ j _ h => w422795 h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w064874, w394419, Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective (v j)]
    have hN : (w914753 p (sl ∘ ν) G x).card = k := by
      rw [w914753, Finset.card_image_of_injective _ w422795]
      simp
    have hNN : Disjoint (w914753 p (sl ∘ ν) G x) (w553284 N') := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨c, hc, hcb, -⟩ := hx.2 j
      have hvc : v j = (c : OnePoint (ZMod p)) := (v343061 (K := w702044 p) p).injective hc
      obtain ⟨c', hc', w964291⟩ := Finset.mem_image.1 hu'
      have : c' = c := OnePoint.coe_injective (w964291.trans hvc)
      exact hcb (this ▸ hc')
    have hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ w914753 p (sl ∘ ν) G x := by
      simp [w914753]
    have w795877 : w.w106031 := (w518792 p _ _).fin
    have hE := w060513 w886607 F.hw hy F.w405995 F.T hN hNN hinf w886484 w749884 w460233 w331152 w w795877
    rw [hsum]
    exact hE
  have hR := w085861 (w102199 p (sl ∘ ν) G) (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν)) (w739813 p N') k
    (w064874 w886607 n w651553 w479881 t lam e om F.T.β.η) (ℓ := 8 * t * M ^ 2) (w336998 := 13 * t * M ^ 2)
    (ε := 10 ^ 4 * t * lam * M ^ 4 * (δ + ζ)) (w411552 F) (w352084 F) (by positivity)
    (by have := F.w522544; have := F.w396909; positivity) (fun w hw A' hA' => w111893 F w hw A' hA')
  have hE := w099569 F
  have key := w119752 (fun x => w618067 (w102199 p (sl ∘ ν) G) (w739813 p N') x)
    (fun x => w225675 (w504988 p (w102199 p (sl ∘ ν) G) (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν)) x) ^ 2)
    (fun x => (∑ j, w064874 w886607 n w651553 w479881 t lam e om F.T.β.η (w102199 p (sl ∘ ν) G (x j))
          (w504988 p (w102199 p (sl ∘ ν) G) (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν)) x)) -
          (w504988 p (w102199 p (sl ∘ ν) G) (w733407 w886607 n om w651553 w479881 t e I₀ G (Lv ∘ ν)) x).v201174)
    (fun x => w469653 (w914753 p (sl ∘ ν) G x) t lam e om n)
    (lam ^ 2 * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om)))
    (10 * lam ^ 2 * (32 * M ^ 3) * ε₁) _ _ (by positivity) w167635 hR hE
  refine key.trans ?_
  have := w977173 w809222 w038255 hy.w193262 hM1 F.w522544 F.w396909 w460233 w141139 F.hnp hρ
  calc _ = 2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
        8 * t * M ^ 2 * (13 * t * M ^ 2))) + 1 / 2 * (n * Real.log p) * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) +
        10 * lam ^ 2 * (32 * M ^ 3) * ε₁ := by ring
    _ ≤ _ := this

end w883580.Field.v690086.v893965
