module

public import P.M62985
public import P.M82052
public import P.M69011
public import P.M71468
public import P.M72065
public import P.M17947

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}

def w338620 (c : w569116 M) (κ : ℝ) (w669257 : ℕ) (θ : ℝ) : ℕ → w657597 M :=
  fun i => c.step (κ * ((i : ℝ) - w669257 - θ))

def w220915 (c : w569116 M) (g : Matrix (Fin 2) (Fin 2) K) (κ : ℝ) (b : ℕ) (z a' : M.F) : ℝ :=
  dist z a' + √(w225675 a' ^ 2 + c.w545985 c / κ ^ 2 - 2 * c.v748064 g a' / κ) + b

theorem w706732 (hM : M.v296260 = 1) (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b)
    (htop : ∀ x ≤ -κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊤)
    (hbot : ∀ x > κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊥) {z : M.F} (hz : w327685 z w669257) (a' : M.F) :
    w473527 g w669257 b (w338620 c κ w669257 θ) z ≤ w220915 c g κ b z a' ∧
      w225675 (z.v933416 w669257) ^ 2 - w243430 w669257 b (w338620 c κ w669257 θ) ≤
        2 * (2 * w669257 : ℕ) * w220915 c g κ b z a' := by
  set D := w220915 c g κ b z a' with w134855
  set δ := w473527 g w669257 b (w338620 c κ w669257 θ) z with hδ
  set N := w243430 w669257 b (w338620 c κ w669257 θ) with hN
  set w608293 : ℝ := ((2 * w669257 : ℕ) : ℝ) with w599816
  obtain ⟨w873955, w316566, hD⟩ := v774328.v591684 hM c hg hκ hb w457901 hθ w511358 htop hbot hz a'
  obtain ⟨w636152, hε2, w854262⟩ := v774328.v798563 hM c hg hκ hb w457901 hθ w511358 htop hbot
  have hD0 : 0 ≤ D := by
    rw [w134855]; unfold w220915; positivity
  have w221092 : ∀ q : ℕ, 1 ≤ q →
      dist (w459726 (z.v933416 w669257) q) (v774328.v387518 c g hg hκ b w669257 θ q) ≤ √(q : ℝ) * (D + w873955 q) := by
    intro q hq
    have := hD q hq
    rw [w134855]; unfold w220915
    exact this
  constructor
  ·
    have hlim : Filter.Tendsto (fun q : ℕ => D + w873955 q + w608293 * δ / q) Filter.atTop (nhds (D + 0 + 0)) :=
      (tendsto_const_nhds.add w316566).add (tendsto_const_div_atTop_nhds_zero_nat (w608293 * δ))
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2 * w669257 + 1, fun q hq => ?_⟩)
    have w094685 : 1 ≤ q := by omega
    have hq' : (0 : ℝ) < q := by exact_mod_cast w094685
    have hS : ((q : ℝ) - w608293) * δ ≤ √(q : ℝ) * dist (w459726 (z.v933416 w669257) q) (v774328.v387518 c g hg hκ b w669257 θ q) :=
      v774328.w323269 hM c hg hκ hb w457901 hθ w511358 htop hbot hz (by omega)
    have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq'.le
    have h1 : ((q : ℝ) - w608293) * δ ≤ q * (D + w873955 q) := by
      calc ((q : ℝ) - w608293) * δ ≤ √(q : ℝ) * (√(q : ℝ) * (D + w873955 q)) :=
            hS.trans (mul_le_mul_of_nonneg_left (w221092 q w094685) (Real.sqrt_nonneg _))
        _ = q * (D + w873955 q) := by rw [← mul_assoc, hsq]
    rw [show D + w873955 q + w608293 * δ / q = ((D + w873955 q) * q + w608293 * δ) / q by field_simp, le_div_iff₀ hq']
    nlinarith
  ·
    have w143865 : 0 ≤ w225675 (z.v933416 w669257) := dist_nonneg
    have hnR : w225675 (z.v933416 w669257) ≤ w608293 := v774328.w380700 hM hz
    have w595136 : 0 ≤ N := v774328.w752992 _
    have hlim : Filter.Tendsto (fun q : ℕ => D + √N + (w873955 q + w636152 q)) Filter.atTop (nhds (D + √N + (0 + 0))) :=
      tendsto_const_nhds.add (w316566.add hε2)
    rw [add_zero, add_zero] at hlim
    have hn : w225675 (z.v933416 w669257) ≤ D + √N := by
      refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
      have hq' : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
      have w580944 : dist (w459726 (z.v933416 w669257) q) (w459726 (0 : M.F) q) = √(q : ℝ) * w225675 (z.v933416 w669257) :=
        w738349 _ _ q
      have w631905 := dist_triangle (w459726 (z.v933416 w669257) q) (v774328.v387518 c g hg hκ b w669257 θ q) (w459726 (0 : M.F) q)
      have h2 : √(q : ℝ) * w225675 (z.v933416 w669257) ≤ √(q : ℝ) * (D + √N + (w873955 q + w636152 q)) := by
        have := w854262 q hq
        rw [← w580944]
        calc _ ≤ _ := w631905
          _ ≤ √(q : ℝ) * (D + w873955 q) + √(q : ℝ) * (√N + w636152 q) := add_le_add (w221092 q hq) this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hq'
    have hsN : √N ^ 2 = N := Real.sq_sqrt w595136
    have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
    rcases le_or_gt (w225675 (z.v933416 w669257)) (√N) with hle | hlt
    · have : w225675 (z.v933416 w669257) ^ 2 ≤ N := by rw [← hsN]; exact pow_le_pow_left₀ w143865 hle 2
      have : 0 ≤ 2 * w608293 * D := by positivity
      push_cast at this ⊢
      nlinarith
    · have hsum : w225675 (z.v933416 w669257) + √N ≤ 2 * w608293 := by linarith
      have hdiff : w225675 (z.v933416 w669257) - √N ≤ D := by linarith
      have hfac : w225675 (z.v933416 w669257) ^ 2 - N = (w225675 (z.v933416 w669257) - √N) * (w225675 (z.v933416 w669257) + √N) := by
        linear_combination hsN
      have : (w225675 (z.v933416 w669257) - √N) * (w225675 (z.v933416   w669257) + √N) ≤ D * (2 * w608293) :=
        mul_le_mul hdiff hsum (by linarith) hD0
      have hR : (2 : ℝ) * ((2 * w669257 : ℕ) : ℝ) * D = D * (2 *        w608293) := by rw [w599816]; ring
      rw [hR, hfac]
      exact this

end w920300.w403676
