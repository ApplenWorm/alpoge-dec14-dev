module

public import P.M22577
public import P.M73630
public import P.M97588
public import P.M73617
import P.M30563

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w080086
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem w852461 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : v412880 P) (T : (V → A) → ℚ)
    (y y' : V → P) : F.val (w156992 T y') ≤ F.val (w156992 T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  rw [mul_sum]
  exact F.w201085 T y y' (fun _ => univ) fun _ _ _ => mem_univ _

private theorem w980192 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : v412880 P) (T : (V → A) → ℚ)
    (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (w156992 T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := w852461 F T (fun _ => z) y
  rw [F.w995867 T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem w004606 (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem w958149 {P : Type} (F : v412880 P) (L : Fin 3 → (w651222 → Q) → ℚ) {k : ℕ} (τ : Fin 3 → ℕ)
    (M : Finset (Fin k)) (z : P) (y : w651222 → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : w651222 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * w433116 L k τ M x) ≠ 0) :
    F.val (w156992 (fun x : w651222 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * w433116 L k τ M x) y) ≤
      #M * F.val (w156992 (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hL : ∀ _ : M, L 0 ≠ 0 := fun i h => prod_ne_zero_iff.1 (left_ne_zero_of_mul hx₀) i i.2 (by rw [h]; rfl)
  let R : (w651222 → {i // i ∉ M} → Q) → ℚ := fun u => w433116 L k τ M fun l i => if h : i ∈ M then x₀ l i else u l ⟨i, h⟩
  have hres : v949032 (fun x : w651222 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * w433116 L k τ M x)
      (w595371 (w127807 (X := fun (_ : M) (_ : w651222) => Q) fun _ => L 0) R) :=
    v949032.sub' (fun _ a => (fun i => a i, fun i => a i)) fun x => by
      rw [← prod_coe_sort M, w523517 L τ M (z' := fun l i => if i ∈ M then x₀ l i else x l i)
        fun l i hi => (ite_eq_right hi).symm]
      rfl
  refine (F.v163401 hres y).trans ((F.v904578 _ _ y).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [F.w127807 _ hL, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · refine (w980192 F R z y ht).trans_eq ?_
    have hk : #M ≤ k := by simpa using card_le_univ M
    rw [w004606, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub hk]
    simp only [w651222, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring

theorem w343084 {P : Type} (F : v412880 P) (L : Fin 3 → (w651222 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) {μ : ℕ}
    (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : w651222 → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (w156992 (w983708 L k τ) y) ≤ μ * (F.val (w156992 (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hC := Real.log_natCast_nonneg (k.choose μ)
  have w846707 : 0 ≤ t := (F.w147118 ..).trans (ht default)
  have hg : F.g y ≤ 4 * t := (F.w795586 y z).trans (by simpa using sum_le_card_nsmul univ _ t fun l _ => ht l)
  have hsum : w983708 L k τ = ∑ M : powersetCard μ (univ : Finset (Fin k)),
      fun x : w651222 → Fin k → Q => (∏ i ∈ M.1, L 0 fun l => x l i) * w433116 L k τ M x := funext fun x => by
    rw [w707953 L τ hμ, Finset.sum_apply, ← sum_coe_sort]
  by_cases h0 : w983708 L k τ = 0
  · have hd : 0 ≤ ∑ l, F.d (w l) (y l) := sum_nonneg fun _ _ => F.w147118 ..
    have w573381 := F.v479103 (w156992 (L 0) w)
    have hk' : (0 : ℝ) ≤ k - μ := sub_nonneg.2 (by exact_mod_cast hk)
    rw [h0, F.zero]
    positivity
  rw [hsum] at h0 ⊢
  refine (F.v812981 _ y (fun M hM => ?_) h0).trans (add_le_add le_rfl ?_)
  · have h := w958149 F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (w852461 F (L 0) w y) μ.cast_nonneg) le_rfl)
  · rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hg hC

private theorem w342403 {P : Type} (G : w615083 P) {g k : ℕ} (hg : 0 < g) (L : Fin 3 → (w651222 → Q) → ℚ)
    (τ : w624524 g k) (μ : w379801 g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0) (z : w379801 g → P) (Φ : w552288 g → P)
    (c : w379801 g → w651222 → P) (y : v879065 g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (w156992 (L 0) (c s)) ≤ σ)
    (w812100 : ∀ s l, G.d (z s) (Φ (w544040 s l)) ≤ 1 / g)
    (w011084 : ∑ s, ∑ l, G.d (G.w281695 (z s) (c s l) (1 / g)) (Φ (w544040 s l)) ≤ ε * g)
    (w890221 : ∀ e, G.d (Φ (v614483 e)) (y e) ≤ ε) :
    G.val (w156992 (v108763 L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hk : ∀ s, μ s ≤ k := fun s => (hμ s).trans (τ s 0).is_le
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr : 1 / (g : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg1⟩
  have hw : ∀ s, G.val (w156992 (L 0) fun l => G.w281695 (z s) (c s l) (1 / g)) ≤ 1 / g * σ := fun s => by
    have h := G.v964276 (L 0) (fun _ => z s) (c s) _ hr fun l => G.w765257 (z s) (c s l) _ hr
    rw [G.w995867 (L 0) (fun _ => z s) fun _ _ => rfl, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hσ s) hr.1)
  have w644256 : ∀ s, G.val (w156992 (w983708 L k fun c => τ s c) (Φ ∘ w544040 s)) ≤
      (μ s * σ + (k - μ s) * (4 * Real.log (Fintype.card Q)) + 4 * Real.log (k.choose (μ s))) / g +
        k * Real.log (Fintype.card Q) * ∑ l, G.d (G.w281695 (z s) (c s l) (1 / g)) (Φ (w544040 s l)) := fun s => by
    have h := w343084 G.tov412880 L k (fun c => τ s c) (hμ s) (hk s) (z s) (Φ ∘ w544040 s)
      (fun l => G.w281695 (z s) (c s l) (1 / g)) (w812100 s)
    have h1 := mul_le_mul_of_nonneg_left (hw s) (μ s).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_right (show (μ s : ℝ) ≤ k by exact_mod_cast hk s)
      (mul_nonneg hQ (sum_nonneg (s := univ) fun l _ => G.w147118 (G.w281695 (z s) (c s l) (1 / g)) (Φ (w544040 s l))))
    simp only [Function.comp] at h ⊢
    rw [div_eq_mul_one_div]
    linarith
  have w390198 := (w962739 G.tov412880 _ Φ).trans (sum_le_sum fun s _ => w644256 s)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_comm _ (k : ℝ)] at w390198
  have w234761 : ∑ e, G.d (Φ (v614483 e)) (y e) ≤ 4 * g * ε := by
    refine (sum_le_card_nsmul univ _ ε fun e _ => w890221 e).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have w399197 := w852461 G.tov412880 (v108763 L τ) (Φ ∘ v614483) y
  rw [w004606, Fintype.card_fin] at w399197
  have w699658 : 0 ≤ k * Real.log (Fintype.card Q) := by positivity
  have h1 := mul_le_mul_of_nonneg_left w011084 w699658
  have h2 := mul_le_mul_of_nonneg_left w234761 w699658
  unfold v108763 at w399197 ⊢
  simp only [Function.comp] at w399197 w390198
  linarith

theorem w898315 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (w651222 → Q) → ℚ) (τ : w624524 (2 * m * h) k)
      (μ : w379801 (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : v412880 (w566519 m)) (σ : ℝ), v026118 F.d →
      (∀ α, F.val (w156992 (L 0) (target α)) ≤ σ) →
      F.val (w156992 (v108763 L τ) fun e => w545243 (w387122 e)) + h * k * q * Real.log (Fintype.card Q) * w461774 F.d ≤
        ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [w487981 (show 0 < ε / 5 by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, w011084⟩ hm
  obtain ⟨γ, hγ, w555331⟩ :=
    w925934 w301100 2 κ two_pos hκ (v394629 m) (v640539.w874512 hm) v640539.w759081
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hq : 32 * m ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  generalize ⌈32 * m / γ⌉₊ = q at hq ⊢
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  by_cases hdiag : w461774 F.d < 8 * √2 - γ
  ·
    have w066165 := w980192 F (v108763 L τ) (v640539.v903378 m) (fun e => w545243 (w387122 e))
      fun _ => v640539.w210660 hm hd _
    rw [w004606] at w066165
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at w066165
    have w732630 : 0 ≤ σ := (F.v479103 _).trans (hσ fun _ => ⟨0, by omega⟩)
    have hk : ∑ s, (μ s : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 := by
      refine (sum_le_card_nsmul univ _ (k : ℝ) fun s _ => ?_).trans_eq ?_
      · exact_mod_cast (hμ s).trans (τ s 0).is_le
      · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hC : 0 ≤ ∑ s, Real.log (k.choose (μ s)) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have hk' := sub_nonneg.2 hk
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left hdiag.le (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ h * k * Real.log (Fintype.card Q) by positivity)
    have h3 : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := by positivity
    push_cast at w066165
    linarith
  · obtain ⟨P, G, ι, rfl⟩ := F.v954721
    simp only [w461774, v412880.w153851, not_lt] at hdiag
    obtain ⟨Φ, hlip, w752278⟩ := w555331 G ι (fun p p' hp => by simpa using hd p p' hp) (by linarith)
    obtain ⟨h₁, h₂⟩ := w011084 h hh G ι Φ hlip w752278
    have w107972 := w342403 G hg L τ μ hμ (fun s => Φ (w917702 s)) (fun e => Φ (w134817 e))
      (fun s l => ι (target (v382616 s) l)) (fun e => ι (w545243 (w387122 e))) (fun s => hσ (v382616 s))
      (fun s l => (hlip _ _ (v640539.w285281 s) (v640539.w925720 _)).trans_eq (v640539.w902856 s l)) h₁ h₂
    have h1 := mul_le_mul_of_nonneg_left (v640539.w144633 hm _ hd)
      (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    refine (add_le_add w107972 h1).trans_eq ?_
    ring

end w080086

end w357961
