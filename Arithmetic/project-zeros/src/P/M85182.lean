module

public import P.M16091
public import P.M23067
public import P.M77798
public import P.M92064
public import P.M81327
public import P.M48199
public import P.M44795
public import P.M52599
public import P.M62551

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w450190

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w936802 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

theorem w643939 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

theorem w801520 {c z S₁ w480636 θ : ℝ} (hcz : 1 ≤ c * z) (w569872 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ w480636) (w965683 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / w480636)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / w480636)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) hδ
  have w643367 : 3 ≤ Real.log S₁ := w936802 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have w038255 : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have w846707 : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have w886000 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have w722182 : 0 < √2 := by positivity
  have w203211 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt w569872
  have w270896 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log w846707 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / w480636 ≤ S₁ := by
    rw [div_le_iff₀ w522544]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / w480636) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / w480636 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / w480636) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul w722182.ne' w846707.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) w886000 w722182.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have w137697 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / w480636)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg w846707.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have w161208 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have w225177 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := w643939
      linarith
    have w262360 : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu w262360
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [w161208]; have := mul_le_mul_of_nonneg_left w225177 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have w694113 : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have w033666 : S₁ = u ^ 2 := hu.symm
    nlinarith


variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w846163 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (θ : ℝ≥0) (w663229 : (θ : ℝ) ≤ 1) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : w889322 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * s * (1 + Real.log (s / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (w648824.w581646 θ q' y) (R + 200 * s * (1 + Real.log (s / δ)) + 10)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * δ) := by
  have hθ : (θ : ℝ) ≤ S₁ := by linarith [hr.w890057]
  have hro : w182047.w111917 S S₁ δ := ⟨hr.w890057, hr.w252365,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.w890057]) (by linarith [hr.w890057])) hr.w458423, hr.w922889, hr.w644784⟩
  intro V hV
  obtain ⟨h1, w017203, hS, w522544, hinv, w239942, -⟩ := hro.v487102
  have hδ := hr.w458423
  have hδ1 := hr.w922889
  have w463900 := hro.w115411
  have h4 := hro.w353342
  have hS₁ := hr.w890057
  have w800729 := w723595 (w182047.w028835 (q := q) q') V hV
  have hV1 : w369767 fun o => (V o).1 := w723595 w668252 V hV
  have hV2 : w369767 fun o => (V o).2 := w723595 w650351 V hV
  have w094685 := w182047.w349826 q
  have w651868 := w182047.w349826 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have w591485 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg w094685
  have w437485 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg w651868
  have w081952 : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have w674471 : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [w369767.H hV1, w182047.w614575]
    linarith
  have w107961 : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [w369767.H hV2, w182047.w614575]
    linarith
  have w760078 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, w182047.w614575, w182047.w614575]
    exact hH
  have w355694 : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  have w965683 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have w956896 : 0 ≤ (θ : ℝ) * s := mul_nonneg w965683 (by linarith)
  have w225841 : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg w956896 w355694
  have w644470 : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) w355694
  have w801081 : 0 ≤ (θ : ℝ) * δ := mul_nonneg w965683 w522544.le
  have w558232 : (θ : ℝ) * s ≤ s := by nlinarith
  have w774721 : (θ : ℝ) * s * Real.log (s / δ) ≤ s * Real.log (s / δ) := mul_le_mul_of_nonneg_right w558232 w355694
  have w340672 : (θ : ℝ) * δ ≤ δ := by nlinarith
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have w387727 : δ / 8 ≤ 1 := by linarith
  have w982261 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) w017203) hη
  have w911673 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have w109726 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := w182047.w478178 hro (h _ w800729) hR (by linarith) θ hθ hZ2 hs hs₁ w107961 w982261 w387727
  have hA2 := w182047.w478178 hro hA1 (by linarith) (by linarith) 2 w109726 w081952 hs hs₁ w674471 w982261 w387727
  rw [h2] at hA2
  have w427030 := w182047.w478178 hro hA2 (by linarith) (by linarith) 2 w109726 hZ2 hs hs₁ w107961 w982261 w387727
  rw [h2] at w427030
  have hfix := (w062687 2 Prod.snd (w062687 2 Prod.fst (w607383 θ q' y))).fix V hV
  have w848249 := w182047.w081097 hro hη w387727 hV hfix 2 w109726 hs hs₁ w760078 w427030 (by rw [h2]; linarith) (by linarith)
  rw [h2] at w848249
  have w133273 := w182047.w478178 hro w848249 (by linarith) (by linarith) θ hθ w081952 hs hs₁ w674471 w982261 w387727
  have w473955 := (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w607383 θ q' y))).fix V hV
  have w988088 := w182047.w081097 hro hη w387727 hV w473955 θ hθ hs hs₁ w760078 w133273 (by linarith) (by linarith)
  exact w178017.v090508.mono _ w988088 (by linarith) (by linarith) (by linarith)

theorem w445743 {κ : Type} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} [∀ k, NeZero (m k)]
    {X : w131897 → ∀ k, ZMod (m k)} (hX : w369767 X) : w380137 fun k o => X o k := by
  refine ⟨fun k => (w883580.w644756 (X := fun k o => X o k) hX k).1, fun c => ?_⟩
  have h1 : v780494 (fun ω => ∀ k, X ω k = c k) = 1 / Fintype.card (∀ k, ZMod (m k)) := by
    rw [← hX.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ k, v780494 (fun ω => X ω k = c k) = 1 / (m k : ℝ) := by
    intro k
    rw [(w883580.w644756 (X := fun k o => X o k) hX k).2 (c k), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun k _ => h2 k, Fintype.card_pi]
  simp [ZMod.card]

theorem w469667 (A : ∀ α, w889322 w (ZMod (q α))) (B : ∀ α, w889322 w (ZMod (q' α))) :
    w623087 (v663963 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (w080701.w546029 _)
        (w889322.box (w889322.v361912 A) (w889322.v361912 B)))
      (w889322.v361912 fun s => Sum.rec (motive := fun s => w889322 w (ZMod (Sum.elim q q' s))) A B s) 0 := by
  intro X hX
  have w123109 : ∀ s, w369767 fun o => X o s := fun s => w883580.w644756 (X := fun s o => X o s) hX s
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := w.A.tow058570) (w445743 hX)
    (x := fun s => (Sum.rec (motive := fun s => w889322 w (ZMod (Sum.elim q q' s))) A B s).Y fun o => X o s)
    (fun s => ⟨w518011 ((Sum.rec (motive := fun s => w889322 w (ZMod (Sum.elim q q' s))) A B s).mean _ (w123109 s)),
      (Sum.rec (motive := fun s => w889322 w (ZMod (Sum.elim q q' s))) A B s).fix _ (w123109 s)⟩)
  have huniv : (Finset.univ : Finset (σ ⊕ σ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have key : (w889322.v361912 fun s => Sum.rec (motive := fun s => w889322 w (ZMod (Sum.elim q q' s))) A B s).Y X =
      (v663963 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (w080701.w546029 _)
        (w889322.box (w889322.v361912 A) (w889322.v361912 B))).Y X := by
    change w381257 Finset.univ (fun s => (Sum.rec (motive := fun s => w889322 w (ZMod (Sum.elim q q' s))) A B s).Y
        fun o => X o s) =
      w381257 Finset.univ (fun α => (A α).Y fun o => X o (Sum.inl α)) ⊞₂
        w381257 Finset.univ (fun α => (B α).Y fun o => X o (Sum.inr α))
    rw [huniv, w903466.w062227.w300962 w209780 (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hmem i),
      w903466.w062227.w200271 w209780 _ (fun i _ => hmem (Function.Embedding.inl i)),
      w903466.w062227.w200271 w209780 _ (fun i _ => hmem (Function.Embedding.inr i))]
    rfl
  rw [← key, dist_self]

end w920300.w450190
