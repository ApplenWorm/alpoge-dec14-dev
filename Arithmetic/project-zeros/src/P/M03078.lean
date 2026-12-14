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

private theorem w852461 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : v412880 P)
    (T : (V → A) → ℚ) (y y' : V → P) :
    F.val (w156992 T y') ≤ F.val (w156992 T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  have h := F.w201085 T y y' (fun _ => univ) fun _ _ _ => mem_univ _
  simpa [← mul_sum] using h

private theorem w980192 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : v412880 P)
    (T : (V → A) → ℚ) (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (w156992 T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := w852461 F T (fun _ => z) y
  rw [F.w995867 T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem w004606 (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem w958149 {P : Type} (F : v412880 P) (L : Fin 3 → (w651222 → Q) → ℚ) {k : ℕ}
    (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : P) (y : w651222 → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : w651222 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * w433116 L k τ M x) ≠ 0) :
    F.val (w156992 (fun x : w651222 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * w433116 L k τ M x) y) ≤
      #M * F.val (w156992 (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  let R : (w651222 → ↥Mᶜ → Q) → ℚ := fun u =>
    w433116 L k τ M fun l i => if hi : i ∈ M then x₀ l i else u l ⟨i, mem_compl.2 hi⟩
  have hR := w980192 F R z y ht
  simp only [w004606, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at hR
  push_cast [Nat.cast_sub (by simpa using M.card_le_univ : #M ≤ k)] at hR
  calc _ ≤ F.val (w156992 (w595371 (w127807 fun _ : ↥M => L 0) R) y) :=
        F.v163401 (v949032.sub' (fun _ x => (fun i : ↥M => x i, fun i : ↥Mᶜ => x i)) fun x => by
          simp only [w595371, w127807, R]
          congr 1
          · exact (prod_coe_sort M fun i => L 0 fun l => x l i).symm
          · exact w523517 L τ M fun l i hi => by rw [dite_eq_right hi]) y
    _ ≤ _ := F.v904578 _ _ y
    _ ≤ _ := by
      rw [F.w127807 _ (fun i hz => hx₀ (by
        show _ * _ = 0; rw [prod_eq_zero i.prop (by rw [hz]; rfl), zero_mul])) y, sum_const,
        card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

theorem w343084 {P : Type} (F : v412880 P) (L : Fin 3 → (w651222 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ)
    {μ : ℕ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : w651222 → P) {t : ℝ}
    (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (w156992 (w983708 L k τ) y) ≤
      μ * (F.val (w156992 (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have w846707 : 0 ≤ t := (F.w147118 _ _).trans (ht (0, true))
  have hc := Real.log_natCast_nonneg (k.choose μ)
  have hsum : F.g y ≤ 4 * t := (F.w795586 y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ => ht l
  by_cases h0 : w983708 L k τ = 0
  · rw [h0, F.zero]
    have := mul_nonneg (Nat.cast_nonneg μ) (add_nonneg (F.v479103 (w156992 (L 0) w))
      (mul_nonneg hQ (sum_nonneg fun l (_ : l ∈ univ) => F.w147118 (w l) (y l))))
    have := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (mul_nonneg w846707 hQ)
    nlinarith
  rw [(funext (w707953 L τ hμ)).trans (sum_fn _ _).symm,
    ← sum_coe_sort (powersetCard μ univ)] at h0 ⊢
  refine (F.v812981 _ y (s := μ * (F.val (w156992 (L 0) w) + Real.log (Fintype.card Q) *
    ∑ l, F.d (w l) (y l)) + (k - μ) * (4 * t * Real.log (Fintype.card Q)))
    (fun M hM => ?_) h0).trans ?_
  · have h1 := w958149 F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h1
    have := mul_le_mul_of_nonneg_left (w852461 F (L 0) w y) (Nat.cast_nonneg μ)
    linarith
  · simp only [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    have := mul_le_mul_of_nonneg_right hsum hc
    linarith

private theorem w342403 {P : Type} (G : w615083 P) {g k : ℕ} (hg : 0 < g)
    (L : Fin 3 → (w651222 → Q) → ℚ) (τ : w624524 g k) (μ : w379801 g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0)
    (z : w379801 g → P) (Φ : w552288 g → P)
    (c : w379801 g → w651222 → P) (y : v879065 g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (w156992 (L 0) (c s)) ≤ σ)
    (w812100 : ∀ s l, G.d (z s) (Φ (w544040 s l)) ≤ 1 / g)
    (w011084 : ∑ s, ∑ l, G.d (G.w281695 (z s) (c s l) (1 / g)) (Φ (w544040 s l)) ≤ ε * g)
    (w890221 : ∀ e, G.d (Φ (v614483 e)) (y e) ≤ ε) :
    G.val (w156992 (v108763 L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hr : (1 / g : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hg').2 (by exact_mod_cast hg)⟩
  have w644256 : ∀ s, G.val (w156992 (w983708 L k fun c => (τ s c : ℕ)) (Φ ∘ w544040 s)) ≤
      μ s * σ * (1 / g) + k * Real.log (Fintype.card Q) *
        ∑ l, G.d (G.w281695 (z s) (c s l) (1 / g)) (Φ (w544040 s l)) +
      (k - μ s) * (4 * (1 / g) * Real.log (Fintype.card Q)) +
        4 * (1 / g) * Real.log (k.choose (μ s)) := by
    intro s
    have hk : μ s ≤ k := (hμ s).trans (τ s 0).is_le
    have h := w343084 G.tov412880 L k (fun c => τ s c) (hμ s) hk (z s) (Φ ∘ w544040 s)
      (fun l => G.w281695 (z s) (c s l) (1 / g)) fun l => w812100 s l
    have w573381 := G.tov412880.v964276 (L 0) (fun _ => z s) (c s) (fun l => G.w281695 (z s) (c s l) (1 / g)) hr
      fun l => G.w765257 _ _ _ hr
    rw [G.w995867 (L 0) (fun _ => z s) fun _ _ => rfl] at w573381
    have e1 := mul_le_mul_of_nonneg_left w573381 (Nat.cast_nonneg (μ s))
    have e2 := mul_le_mul_of_nonneg_left (hσ s) (by positivity : (0 : ℝ) ≤ μ s * (1 / g))
    have w694113 := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk : (μ s : ℝ) ≤ k)
      (mul_nonneg hQ (sum_nonneg fun l _ => G.w147118 _ _ :
        0 ≤ ∑ l, G.d (G.w281695 (z s) (c s l) (1 / g)) (Φ (w544040 s l))))
    simp only [Function.comp_apply] at h
    linarith
  have hΦ := w852461 G.tov412880 (v108763 L τ) (Φ ∘ v614483) y
  rw [w004606, Fintype.card_fin] at hΦ
  have w234761 := sum_le_card_nsmul univ (fun e => G.d ((Φ ∘ v614483) e) (y e)) ε fun e _ => w890221 e
  have w950759 : G.val (w156992 (v108763 L τ) (Φ ∘ v614483)) ≤
      ∑ s, G.val (w156992 (w983708 L k fun c => (τ s c : ℕ)) (Φ ∘ w544040 s)) := w962739 _ _ _
  have hsum := sum_le_sum fun s (_ : s ∈ univ) => w644256 s
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum w234761
  push_cast at hsum w234761
  have hk := mul_le_mul_of_nonneg_left w234761 (mul_nonneg (Nat.cast_nonneg k) hQ)
  have hs := mul_le_mul_of_nonneg_left w011084 (mul_nonneg (Nat.cast_nonneg k) hQ)
  rw [div_eq_mul_one_div _ (g : ℝ)]
  linarith

theorem w898315 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (w651222 → Q) → ℚ) (τ : w624524 (2 * m * h) k)
      (μ : w379801 (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : v412880 (w566519 m)) (σ : ℝ), v026118 F.d →
      (∀ α, F.val (w156992 (L 0) (target α)) ≤ σ) →
      F.val (w156992 (v108763 L τ) fun e => w545243 (w387122 e)) +
          h * k * q * Real.log (Fintype.card Q) * w461774 F.d ≤
        ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [w487981 (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m hs hm
  obtain ⟨κ, hκ, hs⟩ := hs
  obtain ⟨γ, hγ, hr⟩ := w925934 (w301100 (m := m)) 2 κ two_pos hκ (v394629 m)
    (v640539.w874512 hm) v640539.w759081
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have w732630 : 0 ≤ σ := (F.v479103 _).trans (hσ fun _ => ⟨0, by omega⟩)
  have w882351 : ∀ s, (μ s : ℝ) ≤ k := fun s => by exact_mod_cast (hμ s).trans (τ s 0).is_le
  have w649193 : (0 : ℝ) ≤ h * k * ⌈32 * m / γ⌉₊ * Real.log (Fintype.card Q) :=
    mul_nonneg (by positivity) hQ
  by_cases hlt : w461774 F.d < 8 * √2 - γ
  · have w573381 := w980192 F (v108763 L τ) (v640539.v903378 m) (fun e => w545243 (w387122 e)) (t := 4)
      fun e => v640539.w210660 hm hd _
    have h1 := sum_le_card_nsmul univ (fun s => (μ s : ℝ)) k fun s _ => w882351 s
    simp only [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul] at w573381 h1
    refine le_add_of_nonneg_of_le (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · have := sum_nonneg fun s (_ : s ∈ univ) => Real.log_natCast_nonneg (k.choose (μ s))
      have := mul_nonneg (sum_nonneg fun s _ => Nat.cast_nonneg (μ s) : 0 ≤ ∑ s, (μ s : ℝ)) w732630
      push_cast at *
      nlinarith
    have := mul_le_mul_of_nonneg_left hlt.le w649193
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) hQ :
      (0 : ℝ) ≤ h * k * Real.log (Fintype.card Q))
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := mul_nonneg (by positivity) hQ
    push_cast at *
    linarith
  · obtain ⟨P', G, i, rfl⟩ := F.v954721
    obtain ⟨Φ, hlip, w752278⟩ := hr G i (fun p q hpq => by simpa using hd p q hpq)
      (by simp only [not_lt, w461774, v412880.w153851] at hlt; linarith)
    obtain ⟨hst, w890221⟩ := hs h hh G i Φ hlip w752278
    exact (add_le_add (w342403 G hg L τ μ hμ (fun s => Φ (w917702 s)) (fun j => Φ (w134817 j))
      (fun s l => i (target (v382616 s) l)) (fun e => i (w545243 (w387122 e))) (fun s => hσ (v382616 s))
      (fun s l => (hlip _ _ (v640539.w285281 s) (v640539.w925720 _)).trans
        (v640539.w902856 s l).le) hst w890221)
      (mul_le_mul_of_nonneg_left (v640539.w144633 hm _ hd) w649193)).trans_eq (by ring)

end w080086

end w357961
