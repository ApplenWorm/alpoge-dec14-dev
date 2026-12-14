import P.M89658
import P.M40766
import P.M88122
import P.M07387
import P.M71103
import P.M81603
import P.M10674
import P.M99878
import P.M59505

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w427225 {L : Type*} [w694147 L] (u v : w560912 L) :
    u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

private theorem w668549 {A : v166225} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    w225675 (y ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048 ≤ w225675 y.w219048 + k := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have h₁ : w225675 (w560912.v777704 T) ≤ 1 := by
    have h₂ := (w560912.w021539 T).trans_eq hm
    rw [← w560912.w626534] at h₂
    nlinarith [w603083 (w560912.v777704 T)]
  have h₃ := (w560912.w257955 hm (w560912.v777704 T)).trans h₁
  rw [← w427225, w560912.w500733]
  have h₄ : w225675 (y.w219048 ⊞₂ (k : ℝ≥0) • (w560912.v777704 T).w219048) ≤
      w225675 y.w219048 + w225675 ((k : ℝ≥0) • (w560912.v777704 T).w219048) := by
    simpa [w903466.w225675] using w903466.w933315 y.w219048 ((k : ℝ≥0) • (w560912.v777704 T).w219048) 0 0
  rw [w889675, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem w207178 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) (k w733626 ny : ℝ)
    (hk₁ : K.w485201 4 ≤ k) (hk₂ : k ≤ 2 * K.w485201 4) (hnx : w733626 ≤ K.Q * K.lam) (hny : ny ≤ w733626 + k) :
    K.w485201 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.w485201 60 + k / (K.Q : ℝ) ^ 15 + K.S.v159054) + K.w485201 40 +
      2 * K.w485201 9 * K.lam + k ^ 2 / 2 + K.w485201 10 * (2 * w733626 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.w485201 3 := by
  have w605702 := hK.w885716
  have w532320 : 0 ≤ k := (hK.w317451 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.w485201 60 = K.w485201 49 := hK.w576254 rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.w485201 19 = K.w485201 8 := hK.w576254 rfl
  have w694113 : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.w485201 19 := by
    rw [div_le_iff₀ (hK.w654653 15)]
    have : (K.Q : ℝ) ^ 15 * K.w485201 19 = K.w485201 4 := hK.w576254 rfl
    linarith
  have w033666 : K.lam * K.S.v159054 ≤ K.w485201 60 :=
    calc K.lam * K.S.v159054 ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 w605702.le
      _ = K.w485201 60 := by rw [v479324.w306008.w759747]; ring
  have f1 := mul_le_mul_of_nonneg_left w694113 (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left w033666 (hK.w654653 11).le
  have w207706 : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.w485201 19) = 2 * K.lam * K.w485201 8 := by rw [← e2]; ring
  have w816711 : (K.Q : ℝ) ^ 11 * K.lam * (K.w485201 60 + k / (K.Q : ℝ) ^ 15 + K.S.v159054) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.w485201 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.v159054) := by ring
  have w931234 := (hK.w317451 10).le
  have a1 := mul_le_mul_of_nonneg_left hny w931234
  have a2 := mul_le_mul_of_nonneg_left hnx w931234
  have w776937 : (K.Q : ℝ) * K.w485201 10 = K.w485201 9 := hK.w825735 9
  have a3 : K.w485201 10 * (K.Q * K.lam) = K.w485201 9 * K.lam := by rw [← w776937]; ring
  have w560602 := mul_le_mul_of_nonneg_left hk₂ w532320
  have w747348 : 1 / (K.Q : ℝ) ^ 60 ≤ K.w485201 60 := by
    rw [v479324.w306008.w759747]; gcongr; exact hK.w582702
  have c1 := mul_le_mul_of_nonneg_left (hK.w059576 (show 3 < 4 by norm_num)) w532320
  have c2 := mul_le_mul_of_nonneg_left (hK.w059576 (show 3 < 10 by norm_num)) w532320
  have w915672 := mul_le_mul_of_nonneg_left (hK.w059576 (show 8 < 9 by norm_num)) w605702.le
  have w905775 := mul_le_mul_of_nonneg_left (hK.w059576 (show 7 < 8 by norm_num)) w605702.le
  have w383179 := mul_le_mul_of_nonneg_left (hK.w059576 (show 7 < 49 by norm_num)) w605702.le
  have w550517 := hK.w059576 (show 7 < 40 by norm_num)
  have w548892 := hK.w059576 (show 7 < 49 by norm_num)
  have w421463 := hK.w059576 (show 7 < 60 by norm_num)
  have w858088 : K.w485201 7 ≤ K.lam * K.w485201 7 := le_mul_of_one_le_left (hK.w317451 7).le hK.w582702
  have p1 : K.w485201 4 * K.w485201 3 = K.w485201 7 * K.lam := v479324.w306008.w418016 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.w317451 3).le
  have w564439 : 0 ≤ K.lam * K.w485201 7 := mul_nonneg w605702.le (hK.w317451 7).le
  rw [w816711, e1]
  linarith

theorem w327784 : w327483 := by
  intro w988464 hMk w937202 w328628 w109544 A n ι _ _ K dep τ a hK hS V ω p x hω hp w040236 hx w240261
  have hM := hMk K hK
  have hR := w937202 K hK a.F (K.w581994 (w536022 dep))
  have w862524 := w988464 K.S a.F
  obtain ⟨-, hrp, -, hnx, w252782⟩ := V.rep 0 (fun β => ω (G.w036615.v153197 β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.w036615.v153197 β))
  generalize V.x 0 (fun β => ω (G.w036615.v153197 β)) = y at hrp hnx w252782 hfin ⊢
  obtain ⟨w600426, w966369, w116069⟩ := w328628 a hK hS V x hx w240261
  generalize x.eval V.val = T at w600426 w966369 w116069 ⊢
  obtain ⟨hk₁, hk₂, hk₀, w615223⟩ := hK.w317795
  generalize ⌈K.w485201 4⌉₊ = k at hk₁ hk₂ hk₀ w615223
  have w586426 : 1 ≤ K.Q ^ 10 := hK.w078410 10
  have w286635 : K.w143539 1 y := hrp.1
  have w800715 : K.S.w135607 y := hM.w908526 _ (hM.mid 1 y w286635 w586426)
  have hind := hM.ind k T y w600426 w966369 w615223 w286635
  have w961789 : K.S.w135607 ((k : ℝ≥0) • w560912.v777704 T) := hM.w908526 _ hind.1
  have w587241 : K.w765278 a.F (K.w581994 (w536022 dep)) (G.wt dep 0 fun β => ω (G.w036615.v153197 β)) y (K.w485201 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.w841343 (by norm_num : 50 ≤ 60)) (by norm_num) w586426
  obtain ⟨hdist, hb⟩ := w040236 y w587241
  have hπ : 0 ≤ K.π := hK.w987722.1.le
  have hμ := hK.w837146
  have w074124 := w862524.mono y _ _ _ (K.w485201 60) (10 * K.π) K.μ (hR.w130928 _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have w661166 := w862524.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (w116069 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.w456622 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.w189020 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.v523752 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.v523752 20) hK.w456622.1
    linarith [hK.w456622.2.1]
  have w800729 := w862524.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (w862524.box y _ _ _ _ _ _ w074124 w661166 w800715 w961789) le_rfl le_rfl hm
  have he0 : 0 ≤ K.w485201 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.v159054 :=
    add_nonneg (add_nonneg (hK.w317451 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 w800729
  have w942730 : k ≤ K.S.w392597 :=
    w615223.trans ((Nat.le_mul_of_pos_left _ (hK.w078410 200)).trans hK.low.1)
  have w108786 := w109544 K.S.c₀ K.J (K.w485201 10) _ _ a.q a.Λ p y T K.S.w392597 k K.S.w727006.twist K.S.one_le w942730 hfin
    w800715.2.1 w600426 a.w907786 hp hK.w705503.le (hK.w317451 10).le hdist (hb y) htop w252782
  have hC : K.S.c₀ * (K.S.w392597 : ℝ) * Real.log (2 * K.S.w392597) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.w392597 := by exact_mod_cast K.S.one_le
    have w463900 : Real.log (2 * K.S.w392597) ≤ 2 * K.S.w392597 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.w392597 : ℝ) * Real.log (2 * K.S.w392597) ≤ K.S.c₀ * K.S.w392597 * (2 * K.S.w392597) :=
          mul_le_mul_of_nonneg_left w463900 (mul_nonneg K.S.w727006.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.w392597 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.w894435
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (w207178 hK k _ _ hk₁ hk₂ hnx
    (w668549 y T k)) hK.w705503.le
  have w306636 : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ w306636
  linarith

end w439130.w906888.w682013.v992012
