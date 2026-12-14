module

public import P.M09698
import P.M34272
import P.M21736
import P.M35476
import P.M07097
import P.M10674
import P.M99878
import P.M59505
import P.M68071
import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w740223

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private theorem w133277 {w : w883580.w178017} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : w032032 u (R / t)) : (t • u).v311397 (R : ℝ≥0) = t • u := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply w560912.ext
  funext a
  rw [w560912.w664324, w560912.w927538 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ w846707, neg_mul, div_mul_cancel₀ _ w846707.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) w846707

private theorem w632172 {w : w883580.w178017} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : w032032 u (R / t)) (hud : dist u x ≤ o) :
    dist (w904492.w381057 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have w316332 : dist ((t • x).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • x)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • x).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).v311397 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [w133277 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (w904492.w381057 R (t • x)) ((t • x).v311397 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem w931359 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) :
    Function.Injective (w877402 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

private theorem w005443 {κ m N : ℕ} [NeZero N] {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {b : ℝ}
    (w700477 : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ b) (x : w799124 (w141851 E) N) (α : w536022 κ m) :
    |((w877402 (w141851 E) N x α : ℤ) : ℝ)| ≤ N * (b + 1) := by
  have hz : |((x.1.1 α : ℤ) : ℝ)| ≤ b := by
    have hx := x.1.2
    simp only [w141851, Finset.mem_map] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    rw [← hxa]
    exact w700477 a ha α.1 α.2
  have w961853 : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := Nat.cast_nonneg _
  have w573381 : ((x.2 α).val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt (x.2 α)).le
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold w877402
  push_cast
  calc |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ) + ((x.2 α).val : ℝ)|
      ≤ |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
    _ = N * |((x.1.1 α : ℤ) : ℝ)| + (x.2 α).val := by rw [abs_mul, abs_of_nonneg w595136, abs_of_nonneg w961853]
    _ ≤ N * b + N := add_le_add (mul_le_mul_of_nonneg_left hz w595136) w573381
    _ = N * (b + 1) := by ring

private theorem v351515 {Θ m c ϖ R : ℝ} (hΘ : 100 ≤ Θ) (hm0 : 0 ≤ m) (w394628 : m ≤ Θ) (hc : c ≤ 4)
    (hϖ : 0 < ϖ) (hR : ϖ * Θ ^ 10 ≤ R) :
    c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log ((2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)))))) ≤ R / ϖ := by
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w361782 : (2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)) = 64 * Θ ^ 4 := by field_simp; ring
  rw [w361782]
  have w008945 : (1 : ℝ) ≤ 64 * Θ ^ 4 := by
    have : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have w463900 : 1 + Real.log (64 * Θ ^ 4) ≤ 64 * Θ ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 * Θ ^ 4 by positivity)
    linarith
  have w671926 : 0 ≤ 1 + Real.log (64 * Θ ^ 4) := by
    have := Real.log_nonneg w008945
    linarith
  have w456038 : 20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)) ≤ 20 * (2 * Θ ^ 2) * (64 * Θ ^ 4) :=
    mul_le_mul_of_nonneg_left w463900 (by positivity)
  have w475049 : m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4))) ≤ Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4)) :=
    mul_le_mul w394628 w456038 (by positivity) (by positivity)
  have w303567 : c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)))) ≤
      4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) :=
    mul_le_mul hc w475049 (by positivity) (by norm_num)
  have w824431 : 4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) = 10240 * Θ ^ 7 := by ring
  have h3 : (10240 : ℝ) ≤ Θ ^ 3 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hΘ 3
    norm_num at h
    linarith
  have w353047 : 10240 * Θ ^ 7 ≤ Θ ^ 10 := by
    have h7 : (0 : ℝ) ≤ Θ ^ 7 := by positivity
    calc 10240 * Θ ^ 7 ≤ Θ ^ 3 * Θ ^ 7 := mul_le_mul_of_nonneg_right h3 h7
      _ = Θ ^ 10 := by ring
  have w629055 : Θ ^ 10 ≤ R / ϖ := by
    rw [le_div_iff₀ hϖ, mul_comm]
    exact hR
  linarith

private theorem w949211 {Θ m ϖ n d : ℝ} (hΘ : 100 ≤ Θ) (hm : 1 ≤ m) (hϖ : 40 * Θ ^ 2 ≤ ϖ)
    (hn : n ≤ 2 * Θ ^ 2) (w579870 : 0 ≤ d) (hd : d ≤ ϖ * m / (4 * Θ ^ 2) + 1) : n * d ≤ ϖ * m := by
  have w423507 : (0 : ℝ) < Θ := by linarith
  have s1 : n * d ≤ 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) := mul_le_mul hn hd w579870 (by positivity)
  have s2 : 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) = ϖ * m / 2 + 2 * Θ ^ 2 := by field_simp; ring
  have w624511 : 2 * Θ ^ 2 ≤ ϖ * m / 2 := by
    have : ϖ ≤ ϖ * m := le_mul_of_one_le_right (by nlinarith [sq_nonneg Θ]) hm
    nlinarith [sq_nonneg Θ]
  linarith

set_option maxHeartbeats 800000 in
theorem w387479 : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : w131897 → w799124 (w141851 E) N, w369767 X → ∀ B : w036615, B.Is X → ∀ i : Fin 3,
      (ϖ : ℝ) * w530770 ((w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 (w141851 E) N))).Y X)
          (w036615.v480196 w.A.tow058570 B) - ϖ * (m + w648824.v670591 sc 5 / 3) ≤
        w530770 (w904492.w381057 R (ϖ • (w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i)
          (w877402 (w141851 E) N))).Y X)) (w036615.v480196 w.A.tow058570 B) := by
  refine ⟨10, 3, ?_⟩
  intro w sc g w556666 ε Θ r κ m N _ ϖ i₀ kl w202795 hS E hE R hR₁ _ X hX B hB i
  set v : v617641 := w071925 i with w573381
  set Y : w.A.M.F := (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 (w141851 E) N))).Y X with w850221
  set w523663 : w.A.M.F := w036615.v480196 w.A.tow058570 B with hnB
  have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
  have w423507 : (0 : ℝ) < Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.w562341
  have w394628 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have w263410 : (κ : ℝ) ≤ Θ := hS.w823281
  have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have w587115 : Real.log N ≤ Θ := hS.w701021
  set w223642 : ℝ := N * (Real.exp (Θ ^ 2) + 1) with w595179
  have w239113 : (1 : ℝ) ≤ Real.exp (Θ ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 ≤ w223642 := by rw [w595179]; nlinarith
  have w279686 : ∀ x α, |(w877402 (w141851 E) N x α : ℝ)| ≤ w223642 := fun x α => w005443 hE x α
  have hinj : Function.Injective (w877402 (w141851 E) N) := w931359 _
  have w491648 : Real.log (3 * w223642) ≤ Θ ^ 2 + Θ + 3 := by
    have hpos : (0 : ℝ) < Real.exp (Θ ^ 2) + 1 := by positivity
    rw [w595179, ← mul_assoc, Real.log_mul (by positivity) hpos.ne',
      Real.log_mul (by norm_num) (by linarith)]
    have w694113 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have w221971 : Real.exp (Θ ^ 2) + 1 ≤ Real.exp (Θ ^ 2 + 1) := by
      rw [Real.exp_add]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have w033666 : Real.log (Real.exp (Θ ^ 2) + 1) ≤ Θ ^ 2 + 1 := by
      calc Real.log (Real.exp (Θ ^ 2) + 1) ≤ Real.log (Real.exp (Θ ^ 2 + 1)) := Real.log_le_log hpos w221971
        _ = Θ ^ 2 + 1 := Real.log_exp _
    linarith
  set σ : ℝ := 2 * Θ ^ 2 with w978826
  have hσ : 1 ≤ σ := by nlinarith
  have w873795 : (κ : ℝ) * (m + 1) * Real.log (3 * w223642) ≤ σ ^ 2 := by
    have w308160 : 0 ≤ Real.log (3 * w223642) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul w263410 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * w223642) ≤ Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) :=
      mul_le_mul e1 w491648 w308160 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + Θ + 3 ≤ 2 * Θ ^ 2 := by nlinarith
    have w694113 : Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have w033666 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [w978826]; ring
    linarith
  have w674471 : H X ≤ σ ^ 2 := (w920300.Filter.w331165.w321104 hinj h1 w279686 X hX).trans w873795
  have w254702 : w225675 w523663 = w225675 (w851296 w.A.tow058570 X) := by
    have hB' : Setoid.ker X = B.v910903 := hB
    rw [hnB, w920300.v307400.w407366.w108553]
    simp only [w036615.top, w851296, hB']
  have w143865 : 0 ≤ w225675 w523663 := w603083 _
  have hn : w225675 w523663 ≤ σ := by
    have hsq : w225675 w523663 ^ 2 ≤ σ ^ 2 := by rw [w254702, w761826 hX.1]; exact w674471
    nlinarith
  have w828013 : Θ ^ 3 ≤ sc.T := hS.w241964
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by linarith)) w828013
  have w813904 : sc.T ^ 3 ≤ g.β := w556666.w654594.2.2.2.1
  have w414016 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ w857782 (by norm_num)
  have w354342 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138.le; positivity)
  have w263270 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hS.w631386]
    have := g.w751549
    nlinarith
  have w134156 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    calc 100 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right hΘ this
      _ = Θ ^ 3 := by ring
  have w779782 : 20 * σ ≤ (ϖ : ℝ) := by rw [w978826]; linarith
  have w041374 : (0 : ℝ) < ϖ := by nlinarith
  have w845218 : 0 < ϖ := by exact_mod_cast w041374
  set δ : ℝ := 1 / (32 * Θ ^ 2) with w930953
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [w930953, div_le_one (by positivity)]; nlinarith
  have w351557 : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [w364621]
  have w990341 : (0 : ℝ) ≤ ((w364621 v : ℝ≥0) : ℝ) := (w364621 v).2
  have w660186 := w920300.w098372.w214624 (w := w) hinj h1 w279686 v (w364621 v) hσ w873795 hδ hδ₁ X hX
  obtain ⟨u, hu, hud⟩ := w660186
  have hrange : ((w364621 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ :=
    v351515 hΘ (by positivity) w394628 w351557 w041374 (by exact_mod_cast hR₁)
  have hu' : w032032 u ((R : ℝ) / ϖ) := w032032.mono hu hrange
  have hdist := w632172 w845218 hu' hud
  have w294449 : ((w364621 v : ℝ≥0) : ℝ) * (m * δ) ≤ m / (8 * Θ ^ 2) := by
    have : (m : ℝ) * δ = m / (32 * Θ ^ 2) := by rw [w930953]; ring
    rw [this]
    have e : (m : ℝ) / (8 * Θ ^ 2) = 4 * (m / (32 * Θ ^ 2)) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right w351557 (by positivity)
  have hD : dist (w904492.w381057 R (ϖ • Y)) (ϖ • Y) ≤ ϖ * m / (4 * Θ ^ 2) + 1 := by
    have : 2 * ((ϖ : ℝ) * (((w364621 v : ℝ≥0) : ℝ) * (m * δ))) ≤ 2 * (ϖ * (m / (8 * Θ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w294449 w041374.le) (by norm_num)
    have e : 2 * ((ϖ : ℝ) * (m / (8 * Θ ^ 2))) = ϖ * m / (4 * Θ ^ 2) := by field_simp; ring
    linarith
  have hD0 : 0 ≤ dist (w904492.w381057 R (ϖ • Y)) (ϖ • Y) := dist_nonneg
  have w128125 : w225675 w523663 * dist (ϖ • Y) (w904492.w381057 R (ϖ • Y)) ≤ ϖ * m := by
    rw [dist_comm]
    exact w949211 hΘ hm1 (by rw [w978826] at w779782; linarith) hn hD0 hD
  have key := w000746 w523663 (ϖ • Y) (w904492.w381057 R (ϖ • Y))
  rw [w659468, w044525 w523663 Y, w044525 w523663] at key
  have w032394 : 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; positivity
  nlinarith

end w920300.Filter.w740223
