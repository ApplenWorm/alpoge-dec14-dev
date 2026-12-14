module
public import P.M09698
public import P.M83858
public import P.M52190
public import P.M56361
public import P.M69499
public import P.M15499
public import P.M52213
public import P.M54325
public import P.M21736
public import P.M12974
public import P.M11952
public import P.M90063
public import P.M71475

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace w920300.Filter.w901559

open w883580 w357961 w357961.w080701 w903466

variable {K : Type} [Field K] {W : w058570 K} {Γ : Type} [Fintype Γ]

theorem w898691 {X : w131897 → Γ} {B : w036615} (hB : B.Is X) : w851296 W X = B.top W := by
  unfold w851296 w036615.top
  rw [show Setoid.ker X = B.v910903 from hB]

theorem w366381 (B : w036615) (θ : ℝ≥0) : θ • B.top W ⊞₂ θ • B.v480196 W = 0 := by
  rw [← w658576, w661912, w352282.v431133, w903466.v171606]

theorem w794968 {n n' z : W.M.F} (h : w903466.w478944 n n' z) (θ : ℝ≥0) : w903466.w478944 (θ • n) (θ • n') z := by
  unfold w903466.w478944 at *
  rw [w659468, w659468, ← mul_add, h, mul_zero]

theorem w169678 {n n' z : W.M.F} (h : w903466.w478944 n n' z) (a : ℝ≥0) : w478944 n n' (a • z) := by
  unfold w903466.w478944 at *
  rw [w126598, w126598, ← mul_add, h, mul_zero]

theorem w572888 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : w518834 K Q) (hK' : 0 ≤ K') (hK : K' ≤ K) :
    w518834 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

variable [W.IsDense]

theorem w514630 {X : w131897 → Γ} {B : w036615} (hB : B.Is X) {y : W.M.F} (hy : v050344 X y) (θ : ℝ≥0) :
    (y ⊞₂ θ • B.v480196 W) ⊞₂ θ • w851296 W X = y := by
  have w408410 : B.w662836 y := v050344.on hy (show B.v910903 ≤ Setoid.ker X from le_of_eq (show Setoid.ker X = B.v910903 from hB).symm)
  have h0 : θ • B.top W ⊞₂ θ • B.v480196 W = 0 := w366381 B θ
  have hy' : w903466.w478944 (θ • B.top W) (θ • B.v480196 W) y := w794968 (w352282.w044284 w408410) θ
  have hn : w903466.w478944 (θ • B.top W) (θ • B.v480196 W) (θ • B.v480196 W) :=
    w169678 (w794968 (w352282.w044284 (w036615.w208856 (W := W) B).2) θ) θ
  rw [w898691 hB, w903466.w478944.v084743 h0 hy' hn, ← w658576, w352282.v431133, w903466.v171606, w903466.w360789]

theorem w714094 {X : w131897 → Γ} {B : w036615} (hB : B.Is X) {y : W.M.F} (hy : v050344 X y) (θ : ℝ≥0) :
    dist y (w831599 X (y ⊞₂ θ • B.v480196 W) ⊞₂ θ • w851296 W X) ≤
      dist (y ⊞₂ θ • B.v480196 W) (w831599 X (y ⊞₂ θ • B.v480196 W)) := by
  calc dist y (w831599 X (y ⊞₂ θ • B.v480196 W) ⊞₂ θ • w851296 W X)
      = dist ((y ⊞₂ θ • B.v480196 W) ⊞₂ θ • w851296 W X) (w831599 X (y ⊞₂ θ • B.v480196 W) ⊞₂ θ • w851296 W X) := by
        rw [w514630 hB hy θ]
    _ ≤ dist (y ⊞₂ θ • B.v480196 W) (w831599 X (y ⊞₂ θ • B.v480196 W)) + dist (θ • w851296 W X) (θ • w851296 W X) :=
        w933315 _ _ _ _
    _ = _ := by rw [dist_self, add_zero]

theorem w804164 {X : w131897 → Γ} (hX : w369767 X) {B : w036615} (hB : B.Is X) (y : W.M.F) (θ : ℝ≥0) :
    w530770 (w831599 X (y ⊞₂ θ • B.v480196 W)) (w851296 W X) ≤
      -w530770 y (B.v480196 W) - θ * H X +
        Real.sqrt (H X) * dist (y ⊞₂ θ • B.v480196 W) (w831599 X (y ⊞₂ θ • B.v480196 W)) := by
  set u := y ⊞₂ θ • B.v480196 W with hu
  have hF : w851296 W X = B.top W := w898691 hB
  have w484146 : w225675 (w851296 W X) = Real.sqrt (H X) := by
    rw [← w761826 (W := W) hX.1, Real.sqrt_sq (w603083 _)]
  have e0 : B.top W ⊞₂ B.v480196 W = 0 := by rw [w661912]; exact w352282.v431133 B
  have h1 : w530770 u (w851296 W X) + w530770 u (B.v480196 W) ≤ 0 := by
    have := w828581 u (B.top W) (B.v480196 W)
    rw [e0, w087532, ← hF] at this
    exact this
  have p1 := w352282.w044284 (w036615.w208856 (W := W) B).2
  have p2 := w352282.w044284 (w036615.w208856 (W := W) B).1
  unfold w903466.w478944 at p1 p2
  have d : w530770 (B.top W) (B.top W) = H X := by rw [w206583, ← hF, w761826 hX.1]
  have c : w530770 (B.v480196 W) (B.top W) = w530770 (B.top W) (B.v480196 W) := w044525 _ _
  have hnn : w530770 (B.v480196 W) (B.v480196 W) = H X := by linarith
  have h2 : w530770 (B.v480196 W) y + θ * H X ≤ w530770 (B.v480196 W) u := by
    have := w828581 (B.v480196 W) y (θ • B.v480196 W)
    rw [w659468, hnn] at this
    exact this
  have h3 : w530770 (w851296 W X) (w831599 X u) - w530770 (w851296 W X) u ≤ w225675 (w851296 W X) * dist (w831599 X u) u := w000746 _ _ _
  rw [w044525 (w851296 W X) (w831599 X u), w044525 (w851296 W X) u, w484146, dist_comm] at h3
  rw [w044525 (B.v480196 W) y, w044525 (B.v480196 W) u] at h2
  linarith

end w920300.Filter.w901559

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w442416 (hH : w416668) (hR : w327258) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, v599770 v * ∑ i : Fin m,
          w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              v996149 v (w934137 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (w625294 m : ℝ) * w868153 + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
      Function.Injective (w877402 (w141851 E) N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 (w141851 E) N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      v477383.w623087 (w954675 (w := w) (w141851 E) N ϖ R)
          (v477383.w062687 ((5 * m : ℕ) : ℝ≥0) id (w204465 (w141851 E) N ϖ R)) (w648824.v670591 sc 6) ∧
        ∀ X : w131897 → w799124 (w141851 E) N, w369767 X →
          w530770 ((w204465 (w := w) (w141851 E) N ϖ R).Y X) (w851296 w.A.tow058570 X) ≤
            5 * κ * (w625294 m : ℝ) * w868153 + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
              w648824.v670591 sc 6 := by
  obtain ⟨w450218, w010438, hB⟩ := w810851 hH
  obtain ⟨CP, w593578, hP⟩ := w876549 hH hR
  obtain ⟨w042389, w151872, hI⟩ := w768988 hH (w010438 + w593578)
  obtain ⟨w296332, w335936, hM⟩ := w120621
  obtain ⟨c₀, hc₀⟩ := w923998.w666324 CP
  refine ⟨w450218 + CP + w042389 + w296332, w010438 + w593578 + w151872 + w335936 + c₀ + 1, ?_⟩
  intro w sc g hE ε Θ r κ m N hN ϖ i₀ kl w202795 hS E hreg w148147 hinj w223642 w279686 w594416 R hR1 w043364
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have w286941 : ∀ C' : ℕ, C' ≤ w450218 + CP + w042389 + w296332 → (ϖ : ℝ) * Θ ^ C' ≤ R :=
    fun C' h => le_trans (w739493 ϖ w650868 h) hR1
  set w905580 : ℝ := max w223642 1 with w290807
  have w664383 : ∀ x α, |(w877402 (w141851 E) N x α : ℝ)| ≤ w905580 := fun x α => le_trans (w279686 x α) (le_max_left _ _)
  have w561743 : Real.log w905580 ≤ Θ ^ 2 := by
    rcases le_total w223642 1 with h | h
    · rw [w290807, max_eq_right h, Real.log_one]; positivity
    · rw [w290807, max_eq_left h]; exact w594416
  have w819867 : 1 ≤ w905580 := le_max_right _ _
  obtain ⟨sc', g', k, w745764, hω, hT, hG, -, -, hn', hβ', w603626, w347995, w999132, w430553, w942730, w917051, w835022, w730263, ⟨J⟩⟩ :=
    hI w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) w905580 w819867 w561743
  have w857782 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.w487912]
  have hTs : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w195375 : 1 ≤ g'.β := le_trans (one_le_pow₀ w857782) w745764.w654594.2.2.2.1
  have w813904 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w462571 : ∀ a : ℕ, a ≤ w010438 + w593578 → (g'.β * sc'.T) ^ a ≤ (g'.β * sc'.T) ^ (w010438 + w593578) :=
    fun a h => pow_le_pow_right₀ w813904 h
  have w106760 : ∀ a : ℕ, a ≤ w010438 + w593578 → w518834 ((g'.β * sc'.T) ^ a) (fun i => 2 ^ k i) :=
    fun a h => w901559.w572888 w430553 (by positivity) (w462571 a h)
  have w443121 : ∀ a : ℕ, a ≤ w010438 + w593578 → ∀ i, w905580 * (g'.β * sc'.T) ^ a ≤ (2 : ℝ) ^ k i :=
    fun a h i => le_trans (mul_le_mul_of_nonneg_left (w462571 a h) (by positivity)) (w942730 i)
  have w778583 : ∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (w593578 * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 (Nat.mul_le_mul_right _ (by omega)))
      (pow_nonneg sc'.w625194 _)) (w917051 i)
  have hbelow := hB w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega))
    (w141851 E) hinj w905580 w664383 w561743 R (w286941 w450218 (by omega)) w043364 sc' g' (w745764.mono (by omega)) hω hT hG hβ'
    w603626 w347995 k (w106760 w010438 (by omega)) w835022 (w443121 w010438 (by omega)) w999132 J
  have w193870 := hP w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega))
    (w141851 E) hinj w905580 w664383 w561743 R (w286941 CP (by omega)) w043364 sc' g' hn' (w745764.mono (by omega)) hω hT hG hβ'
    w603626 w347995 k (w106760 w593578 (by omega)) w835022 (w443121 w593578 (by omega)) w999132 w778583 w730263 J _ hbelow
  have w132534 : 2 * w905580 < (2 : ℝ) ^ sc'.n := by
    have w739633 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ hTs
    have : 2 * w905580 < 4 * w905580 * sc.T ^ 20 := by nlinarith
    exact lt_of_lt_of_le this hn'
  have hι := w211363.w892141 (n := sc'.n) hinj w664383 w132534
  have w032394 : w648824.v670591 sc' 5 = w648824.v670591 sc 5 := by unfold w648824.v670591; rw [hT]
  obtain ⟨w002994, w084656⟩ := hc₀ _ (by omega) sc Θ hS.w076532 hS.w241964
  have hθ : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by push_cast; ring
  have key : ∀ X : w131897 → w799124 (w141851 E) N, w369767 X → ∃ B : w036615, B.Is X ∧
      (w204465 (w := w) (w141851 E) N ϖ R).Y X =
        w831599 X ((w954675 (w := w) (w141851 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.v480196 w.A.tow058570) ∧
      dist ((w954675 (w := w) (w141851 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.v480196 w.A.tow058570)
        (w831599 X ((w954675 (w := w) (w141851 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.v480196 w.A.tow058570)) ≤
        4 * (20 * w648824.v670591 sc 5 + Θ ^ CP * sc.T ^ (-(1 / 81 : ℝ))) := by
    intro X hX
    obtain ⟨B, hBX, hd⟩ := w763861.w916699 (w := w) hι w193870 X hX
    rw [w032394] at hd
    exact ⟨B, hBX, w705388 hBX ((w954675 (w := w) (w141851 E) N ϖ R).fix X hX) _, hd⟩
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨B, hBX, w469651, hd⟩ := key X hX
    show dist ((w954675 (w := w) (w141851 E) N ϖ R).Y X)
      ((w204465 (w := w) (w141851 E) N ϖ R).Y X ⊞₂ ((5 * m : ℕ) : ℝ≥0) • w851296 w.A.tow058570 X) ≤ w648824.v670591 sc 6
    rw [hθ, w469651]
    exact le_trans (w901559.w714094 hBX ((w954675 (w := w) (w141851 E) N ϖ R).fix X hX) _)
      (hd.trans w002994)
  · obtain ⟨B, hBX, w469651, hd⟩ := key X hX
    rw [w469651]
    have h1 := w901559.w804164 hX hBX ((w954675 (w := w) (w141851 E) N ϖ R).Y X) (5 * m : ℝ≥0)
    have h2 := hM w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) E hreg w148147
      R (w286941 w296332 (by omega)) w043364 X hX B hBX
    have w152520 : 0 ≤ H X := w763856 X
    have w674471 : H X ≤ κ * (m + 1) * Real.log (3 * w905580) := w331165.w321104 hinj w819867 w664383 X hX
    have w317100 : Real.log (3 * w905580) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hκ : (κ : ℝ) ≤ Θ := hS.w823281
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
    have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
    have w555781 : 0 ≤ Real.log (3 * w905580) := Real.log_nonneg (by linarith)
    have w504689 : H X ≤ (2 * Θ ^ 2) ^ 2 := by
      have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by positivity)
      have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * w905580) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
        mul_le_mul e1 w317100 w555781 (by positivity)
      nlinarith
    have hsq : Real.sqrt (H X) ≤ 2 * Θ ^ 2 := by
      rw [show 2 * Θ ^ 2 = Real.sqrt ((2 * Θ ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt w504689
    have h3 := w084656 (Real.sqrt (H X)) (Real.sqrt_nonneg _) hsq
    have h4 := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (H X))
    push_cast at h1
    linarith

end w920300.Filter
