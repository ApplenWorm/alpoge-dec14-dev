module
public import P.M63724
public import P.M43210
public import P.M21425
public import P.M69694
public import P.M19925
public import P.M92072

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v307400.w430191
open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

theorem w613146 (N : Finset (OnePoint (ZMod p))) (z ℓ : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, w406324 e ∧ z v = ℓ v ⊞₂ e) (η : w250134 p W.M) (hfin : η.w106031)
    (w243587 : ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η) (s : OnePoint (ZMod p)) (x : W.M.F) {d : ℝ}
    (hd : dist (η.v892529 (v343061 (K := w702044 p) p s)) x ≤ d) :
    w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => ℓ (Function.invFun (v343061 (K := w702044 p) p) v)) η -
        w225675 (v812354 p N z s) * d ≤ w530770 (v812354 p N z s) x := by
  have h1 : w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => ℓ (Function.invFun (v343061 (K := w702044 p) p) v)) η ≤
      w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v)) η := by
    unfold w628217.w943908
    rw [Finset.sum_map, Finset.sum_map]
    simp only [w714229.w737623]
    refine sub_le_sub_right (Finset.sum_le_sum fun v w573381 => ?_) _
    obtain ⟨e, he, w629826⟩ := hz v w573381
    rw [w629826]
    have hb := w628217.w935685 η (v343061 (K := w702044 p) p v) (ℓ v) e
    linarith [w243587 e he]
  have h2 := (w739140 N z).le η hfin
  have h3 := w628217.w024730 η (w784561 N z) (v343061 (K := w702044 p) p s)
  rw [w336367] at h3
  have h4 := (le_abs_self _).trans (w357961.w903466.w366186 (v812354 p N z s) (η.v892529 (v343061 (K := w702044 p) p s)) x)
  have h5 := mul_le_mul_of_nonneg_left hd (w603083 (v812354 p N z s))
  have w911673 := w044525 (η.v892529 (v343061 (K := w702044 p) p s)) (v812354 p N z s)
  linarith

open w920300.v307400.w498265

variable {D : v873289 W} (S : w911996 D) {n : ℕ} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w321338 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (w350689 : ∀ m μ, a m μ ≤ 1)
    {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : w369767 (v908891 E₁ E₂)) (hn : 0 < n)
    (N : Finset (OnePoint (ZMod p))) (w957165 : OnePoint (ZMod p) → Fin 3)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, w406324 e ∧
      z v = w372404 S n (w416474 n σ lo hi a (w957165 v)) (w986697 σ c (w957165 v)) E₁ E₂ v ⊞₂ e)
    (s : OnePoint (ZMod p)) (w136683 : 8 * √(n : ℝ) * w225675 (v812354 p N z s) ≤ p) :
    ∑ v ∈ N, w028165 p n σ lo hi a c (w957165 v) -
        ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((a m μ : ℝ) - c m μ) * μ ∂w099946 p - 2 ≤
      w530770 (v812354 p N z s) (w372404 S n a c E₁ E₂ s) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w076323 : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans hlh
  have w532320 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hP : 16 * ((N.card : ℝ) + 1) ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * ((N.card : ℝ) + 1) ≤ 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi := by
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * hi := by nlinarith
      nlinarith
    linarith
  set N' : Finset (OnePoint (ZMod p)) :=
    (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))) \ N with hN'
  have w423473 : (p : ℝ) - N.card ≤ N'.card := by
    have h1 : (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))).card = p := by
      rw [Finset.card_image_of_injective _ OnePoint.coe_injective, Finset.card_univ, ZMod.card]
    have h2 := Finset.le_card_sdiff N (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p)))
    rw [h1] at h2
    have h3 : (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := by
      rcases le_total N.card p with hkp | hkp
      · rw [Nat.cast_sub hkp]
      · have : (p : ℝ) ≤ N.card := by exact_mod_cast hkp
        linarith [Nat.cast_nonneg (α := ℝ) (p - N.card)]
    calc (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := h3
      _ ≤ N'.card := by exact_mod_cast h2
  have w675039 : (0 : ℝ) < N'.card := by linarith
  have w151528 : 3 ≤ N'.card := by
    have : (3 : ℝ) ≤ N'.card := by linarith
    exact_mod_cast this
  set δ : ℝ := 1 / (4 * ((N.card : ℝ) + 1) * (w225675 (v812354 p N z s) + 1)) with w930953
  have w254702 := w603083 (v812354 p N z s)
  have hδ : 0 < δ := by positivity
  have w333658 : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have haJ : ∀ j, w849085 n (w416474 n σ lo hi a j) := by
    intro j
    fin_cases j
    · exact w883580.w264836.w703127 σ ha
    · exact w307353.w526436.w253548 n lo
    · exact w307353.w526436.w253548 n hi
  have w277847 : ∀ j, w849085 n (w986697 σ c j) := by
    intro j
    fin_cases j
    · exact w883580.w264836.w703127 σ hc
    · exact w333658
    · exact w333658
  have hρ : ∀ j m, Measurable (w825980 σ lo hi a c j m) ∧
      ∀ μ ∈ v383305 p, (w825980 σ lo hi a c j m μ : ℝ) ≤ μ := by
    intro j m
    refine ⟨w276318 ha hc j m, fun μ hμ => ?_⟩
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
      have h := hμ
      unfold v383305 at h
      exact h
    have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
    fin_cases j
    · show ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ μ
      by_cases h0 : a m μ = 0
      · rw [h0, zero_tsub, mul_zero, NNReal.coe_zero]
        exact hμ0
      · have h1 := (hsupp m μ h0).1
        have h2 : σ * (a m μ - c m μ) ≤ lo :=
          (mul_le_of_le_one_right zero_le (tsub_le_self.trans (w350689 m μ))).trans hσ
        have h3 : ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ lo := by exact_mod_cast h2
        linarith
    · show ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
    · show ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
  have w770969 : ∀ j m, ∀ μ ∈ v383305 p, c m μ < a m μ →
      w986697 σ c j m μ + w825980 σ lo hi a c j m μ ≤ w416474 n σ lo hi a j m μ := by
    intro j m μ _ hlt
    have hmn : m < n := by
      by_contra hmn
      have h0 : a m μ = 0 := by rw [ha.2.2.2 m (not_lt.1 hmn)]; rfl
      rw [h0] at hlt
      exact (not_lt.2 zero_le) hlt
    fin_cases j
    · show σ * c m μ + σ * (a m μ - c m μ) ≤ σ * a m μ
      rw [← mul_add, add_tsub_cancel_of_le hlt.le]
    · show (0 : ℝ≥0) + min lo μ.toNNReal ≤ w398937 n (fun _ => lo) m μ
      simp [w398937, hmn]
    · show (0 : ℝ≥0) + min hi μ.toNNReal ≤ w398937 n (fun _ => hi) m μ
      simp [w398937, hmn]
  have w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, w825980 σ lo hi a c j m μ ≤ t ∧
      t ≤ w416474 n σ lo hi a j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w986697 σ c j m μ ≤ w416474 n σ lo hi a j m μ ∧
        w416474 n σ lo hi a j (m + 1) μ ≤ w986697 σ c j m μ := by
    intro j
    fin_cases j
    · right
      intro m μ hμ
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 zero_le, mul_le_mul_of_nonneg_left (hac m μ hμ).2 zero_le⟩
    · left
      refine ⟨lo, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show lo ≤ w398937 n (fun _ => lo) (n - 1) μ
      simp [w398937, show n - 1 < n by omega]
    · left
      refine ⟨hi, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show hi ≤ w398937 n (fun _ => hi) (n - 1) μ
      simp [w398937, show n - 1 < n by omega]
  obtain ⟨η, hfin, -, w423081, -, w243587, -, -, w795580⟩ := w474556 S hW w151528 ha hc hac hE hδ
    (w416474 n σ lo hi a) (w986697 σ c) (w825980 σ lo hi a c) haJ w277847 hρ w770969 w875129
  have hD := w795580 N Finset.disjoint_sdiff w957165 (fun v => w339665 E₁ E₂ v) (fun v => w734374 E₁ E₂ v)
    (fun v _ => w883580.w088717 E₁ E₂ v)
  have hC := w613146 N z (fun v => w372404 S n (w416474 n σ lo hi a (w957165 v)) (w986697 σ c (w957165 v)) E₁ E₂ v) hz
    η hfin w243587 s (w372404 S n a c E₁ E₂ s) (w423081 s)
  have hC' : w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => w255659 S n (w416474 n σ lo hi a
        (w957165 (Function.invFun (v343061 (K := w702044 p) p) v))) (w339665 E₁ E₂ (Function.invFun (v343061 (K := w702044 p) p) v)) ⊞₂
      w255659 S n (w986697 σ c (w957165 (Function.invFun (v343061 (K := w702044 p) p) v)))
        (w734374 E₁ E₂ (Function.invFun (v343061 (K := w702044 p) p) v))) η -
      w225675 (v812354 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * v376252 p n (a - c) (a - c)) + δ) ≤
      w530770 (v812354 p N z s) (w372404 S n a c E₁ E₂ s) := hC
  have w005232 : ∑ v ∈ N, (w028165 p n σ lo hi a c (w957165 v) - 4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤
      ∑ v ∈ N, (v376252 p n (w416474 n σ lo hi a (w957165 v) + w986697 σ c (w957165 v)) c +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w986697 σ c (w957165 v) m + w825980 σ lo hi a c (w957165 v) m))
          (w883580.v036057 p (a m - c m)) -
        4 * n * (N'.card : ℝ)⁻¹ *
          ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w825980 σ lo hi a c (w957165 v) m)) (w883580.v036057 p (a m - c m))) :=
    Finset.sum_le_sum fun v _ => w138801 ha hc hac w350689 hσ hlo hlh hhi hsupp (w957165 v) (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at w005232
  have hG := w959025 (p := p) ha hc w350689 hlo hlh hhi hsupp
  have e1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤ 1 / 2 := by
    have h1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) = 4 * ((n : ℝ) ^ 2 * hi * N.card) / N'.card := by
      field_simp
    rw [h1, div_le_iff₀ w675039]
    have h2 : 0 ≤ (n : ℝ) ^ 2 * hi := by positivity
    linarith
  have e2 : (N.card : ℝ) * δ ≤ 1 / 4 := by
    rw [w930953, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ w225675 (v812354 p N z s) + 1 by linarith)
      (show (0 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)]
  have w694113 : w225675 (v812354 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * v376252 p n (a - c) (a - c)) + δ) ≤ 5 / 8 := by
    have hs1 : √(2 * v376252 p n (a - c) (a - c)) ≤ √2 * √(n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have w344415 : √(2 : ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsn := Real.sqrt_nonneg (n : ℝ)
    have w874173 : √(2 * v376252 p n (a - c) (a - c)) ≤ 3 / 2 * √(n : ℝ) :=
      hs1.trans (mul_le_mul_of_nonneg_right w344415 hsn)
    have h4 : w225675 (v812354 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * v376252 p n (a - c) (a - c))) ≤
        3 / 2 * (w225675 (v812354 p N z s) * √(n : ℝ)) / N'.card := by
      rw [le_div_iff₀ w675039]
      have h5 := mul_le_mul_of_nonneg_left w874173 w254702
      have w911673 : w225675 (v812354 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * v376252 p n (a - c) (a - c))) * N'.card =
          w225675 (v812354 p N z s) * √(2 * v376252 p n (a - c) (a - c)) := by
        field_simp
      rw [w911673]
      linarith
    have h7 : 3 / 2 * (w225675 (v812354 p N z s) * √(n : ℝ)) / N'.card ≤ 3 / 8 := by
      rw [div_le_iff₀ w675039]
      linarith
    have w376869 : w225675 (v812354 p N z s) * δ ≤ 1 / 4 := by
      rw [w930953, mul_one_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)
        (show (0 : ℝ) ≤ w225675 (v812354 p N z s) + 1 by linarith)]
    rw [mul_add]
    linarith
  linarith

end w920300.v307400.w430191

namespace w920300.v307400
open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {E₁ E₂ : w131897 → ZMod (p ^ n)}

def w548253 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ := v376252 p n a a + v376252 p n c c

def w579473 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((a m μ : ℝ) - c m μ) * μ ∂w099946 p

def w628764 (a c : ℕ → ℝ → ℝ≥0) (σ : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) : Prop :=
  ∀ v ∈ N, ∃ e : W.M.F, w406324 e ∧ z v = w372404 S n (σ • a) (σ • c) E₁ E₂ v ⊞₂ e

theorem w146444 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (w350689 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : w369767 (v908891 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : w628764 S (E₁ := E₁) (E₂ := E₂) a c σ N z) (s : OnePoint (ZMod p)) (hs : s ∉ N)
    (w136683 : 8 * √(n : ℝ) * w225675 (v812354 p N z s) ≤ p) :
    N.card * σ * w548253 p n a c - w579473 p n a c - 2 ≤ w530770 (v812354 p N z s) (w372404 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : w372404 S 0 a c E₁ E₂ s = 0 := by
      unfold w372404 w501155
      rw [w883580.Cone.w158941.w496677, w883580.Cone.w158941.w496677, w360789]
    rw [hl]
    simp [w548253, w579473, v376252]
  · have hp' : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p := by
      have : 0 ≤ 16 * (n : ℝ) ^ 2 * hi := by positivity
      nlinarith
    have h := w430191.w321338 S hW ha hc hac w350689 hσ hlo hlh hhi hsupp hE hn N (fun _ => 0) hp' z
      (fun v w573381 => hz v w573381) s w136683
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hg : w498265.w028165 p n σ lo hi a c 0 = σ * w548253 p n a c := rfl
    rw [hg] at h
    unfold w579473
    linarith

open Classical in
theorem w517520 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (w350689 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : w369767 (v908891 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : w628764 S (E₁ := E₁) (E₂ := E₂) a c σ N z) (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, w406324 e ∧
      z v₀ = w372404 S n (w398937 n fun _ => lo) 0 E₁ E₂ v₀ ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (w136683 : 8 * √(n : ℝ) * w225675 (v812354 p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * w548253 p n a c - w579473 p n a c + lo * v296260 p n a - 2 ≤
      w530770 (v812354 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (w372404 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : w372404 S 0 a c E₁ E₂ s = 0 := by
      unfold w372404 w501155
      rw [w883580.Cone.w158941.w496677, w883580.Cone.w158941.w496677, w360789]
    rw [hl]
    simp [w548253, w579473, v376252, w883580.Cone.v296260]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨w957165, w173450⟩ : ∃ w957165 : OnePoint (ZMod p) → Fin 3, ∀ v, w957165 v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∃ e : W.M.F, w406324 e ∧
        z v = w372404 S n (w498265.w416474 n σ lo hi a (w957165 v)) (w498265.w986697 σ c (w957165 v)) E₁ E₂ v ⊞₂ e := by
      intro v w573381
      rcases Finset.mem_insert.1 w573381 with rfl | w974297
      · rw [w173450, if_pos rfl]
        exact hz₀
      · have w713276 : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ w974297)
        rw [w173450, if_neg w713276]
        exact hz v w974297
    have h := w430191.w321338 S hW ha hc hac w350689 hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) w957165 hp' z hz' s w136683
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, w498265.w028165 p n σ lo hi a c (w957165 v) = ∑ _v ∈ N, w498265.w028165 p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v w974297 => by rw [w173450, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ w974297))]
    have h0 : w498265.w028165 p n σ lo hi a c 0 = σ * w548253 p n a c := rfl
    have h1 : w498265.w028165 p n σ lo hi a c (w957165 (v₀ : OnePoint (ZMod p))) = lo * w883580.Cone.v296260 p n a := by
      rw [w173450, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    unfold w579473
    linarith

open Classical in
theorem w111297 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (w350689 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : w369767 (v908891 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : w628764 S (E₁ := E₁) (E₂ := E₂) a c σ N z)
    (hzi : ∃ e : W.M.F, w406324 e ∧
      z OnePoint.infty = w372404 S n (w398937 n fun _ => hi) 0 E₁ E₂ OnePoint.infty ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert OnePoint.infty N)
    (w136683 : 8 * √(n : ℝ) * w225675 (v812354 p (insert OnePoint.infty N) z s) ≤ p) :
    N.card * σ * w548253 p n a c + hi * v296260 p n c - 2 ≤
      w530770 (v812354 p (insert OnePoint.infty N) z s) (w372404 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : w372404 S 0 a c E₁ E₂ s = 0 := by
      unfold w372404 w501155
      rw [w883580.Cone.w158941.w496677, w883580.Cone.w158941.w496677, w360789]
    rw [hl]
    simp [w548253, w579473, v376252, w883580.Cone.v296260]
  · have hcard : (insert OnePoint.infty N).card = N.card + 1 := Finset.card_insert_of_notMem w814082
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert OnePoint.infty N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨w957165, w173450⟩ : ∃ w957165 : OnePoint (ZMod p) → Fin 3, ∀ v, w957165 v = if v = OnePoint.infty then 2 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert OnePoint.infty N, ∃ e : W.M.F, w406324 e ∧
        z v = w372404 S n (w498265.w416474 n σ lo hi a (w957165 v)) (w498265.w986697 σ c (w957165 v)) E₁ E₂ v ⊞₂ e := by
      intro v w573381
      rcases Finset.mem_insert.1 w573381 with rfl | w974297
      · rw [w173450, if_pos rfl]
        exact hzi
      · have w713276 : v ≠ OnePoint.infty := fun h => w814082 (h ▸ w974297)
        rw [w173450, if_neg w713276]
        exact hz v w974297
    have h := w430191.w321338 S hW ha hc hac w350689 hσ hlo hlh hhi hsupp hE hn
      (insert OnePoint.infty N) w957165 hp' z hz' s w136683
    rw [Finset.sum_insert w814082] at h
    have hs : ∑ v ∈ N, w498265.w028165 p n σ lo hi a c (w957165 v) = ∑ _v ∈ N, w498265.w028165 p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v w974297 => by rw [w173450, if_neg (fun h : v = OnePoint.infty => w814082 (h ▸ w974297))]
    have h0 : w498265.w028165 p n σ lo hi a c 0 = σ * w548253 p n a c := rfl
    have h1 : w498265.w028165 p n σ lo hi a c (w957165 OnePoint.infty) =
        hi * w883580.Cone.v296260 p n c + ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((a m μ : ℝ) - c m μ) * μ ∂w099946 p := by
      rw [w173450, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    linarith

end w920300.v307400
