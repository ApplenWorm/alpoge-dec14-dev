module
public import P.M26897
public import P.M03691
public import P.M67268
public import P.M72875

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w341261 {m : ℕ} [NeZero m] {D : w131897 → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : v780494 (fun ω => D ω ≠ 0) ≤ τ₀ + 2 * τ) (w647906 : 0 ≤ τ₀) (w242663 : τ₀ ≤ 1 / 4) (w551961 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : Real.log m ≤ T) : √(H D) ≤ w176568 (2 * τ₀ + 2 * τ) T := by
  unfold w176568
  apply Real.sqrt_le_sqrt
  have hF := w304879 hD (0 : ZMod m)
  rw [ZMod.card] at hF
  set t := v780494 fun ω => D ω ≠ 0 with ht
  have w846707 : 0 ≤ t := v724198.w814336 _
  have hm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  have w427748 : Real.binEntropy t ≤ Real.binEntropy (2 * τ₀ + 2 * τ) := by
    by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨w846707, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
    · rw [← Real.binEntropy_one_sub (2 * τ₀ + 2 * τ)]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨w846707, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
  have w463900 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := by
    have h1 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * Real.log m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have h2 : (2 * τ₀ + 2 * τ) * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := mul_le_mul_of_nonneg_left hm (by linarith)
    linarith
  linarith

theorem w000746 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x x' y : X) :
    w530770 x y - w530770 x' y ≤ dist x x' * w225675 y := by
  have h := w539883.w097848 x x' y 0
  rw [w539883.w087532, w539883.w087532] at h
  unfold w225675
  linarith

variable (w : w178017) {sc : w816080}

theorem w178017.w871488 {q w166199 : ℕ} [NeZero q] [NeZero w166199] {b a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q b)
    (w173335 : w.w514595 sc w166199 a) {Z X : w131897 → ZMod q} {U₀ : w131897 → ZMod w166199} (hZU : w369767 (v908891 Z U₀)) (hX : w369767 X)
    {τ₀ : ℝ} (w647906 : 0 ≤ τ₀) (w242663 : τ₀ ≤ 1 / 4) (w169242 : v780494 (fun ω => w136914 X ω ≠ w136914 Z ω + w136914 U₀ ω) ≤ τ₀)
    {w680947 w045498 wz : w.A.M.F} (hda : dist w680947 (w173335.Y U₀) ≤ sc.e)
    (w653034 : dist wz (w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 X) →
      dist (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 U₀) →
      dist (w.A.w420401 P (w173335.Y U₀)) (w.v439092 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.A.w420401 P wz) (w.A.w420401 P w680947 ⊞₂ w.A.w420401 P w045498) ≤ sc.e)
    (h4 : dist (w.A.w420401 P w045498) (w851296 (w.A.res P) Z) ≤ sc.e) :
    dist (w.A.w420401 P (J.Y X)) (w.A.w420401 P (w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z)) ^ 2 ≤
      w225675 (J.Y X) ^ 2 + w225675 (w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z) ^ 2 - 2 * w081091 sc.n b a +
        2 * (sc.e * w225675 (w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z) +
          (7 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) * (w225675 (J.Y X) + sc.e)) := by
  obtain ⟨w336062, w079495, w080951⟩ := w250976.1 hZU
  have w512847 : Loc Z := w336062.1
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.w899016 P hP
  have hlo : sc.lo ≤ (P : ℝ) := (sc.w694196 P hP).1
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have w773064 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 w768970 _
  have hτ := sc.w282656
  have w597482 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) w773064
  obtain ⟨w870515, w669738⟩ := w104564 (m := (P : ℕ) ^ sc.n) hX
  have w746814 : w239044 sc.τ w870515 (w136914 X) := w669738.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  obtain ⟨w110935, w041411, w343407⟩ := w477446 (m := (P : ℕ) ^ sc.n) hZU
  have w424921 : w239044 sc.τ w110935 (w136914 U₀) := w041411.mono (by
    have hq : (0 : ℝ) < w166199 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w166199)
    rw [div_le_iff₀ hq]
    have := w173335.hat
    nlinarith)
  set κ : ZMod q → ZMod ((P : ℕ) ^ sc.n) := fun c => ((c.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hκ
  have w990265 : w704569 (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have w243264 : w369767 fun ω => w110935 ω + κ (Z ω) := (w181844.shift w424921.1 w343407 w990265).1
  have w800729 := w.w030310 P h7 w173335.w321324 w173335.le_one w512847 κ w424921.1 w343407 w746814.1 w243264
  have w310520 : Loc fun ω => w110935 ω + κ (Z ω) - w870515 ω :=
    v724198.w863886 (v724198.w863886 w424921.1.1 w512847 fun u z => u + κ z) w746814.1.1 fun u v => u - v
  have hpr : v780494 (fun ω => w110935 ω + κ (Z ω) - w870515 ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : v780494 (fun ω => w110935 ω + κ (Z ω) - w870515 ω ≠ 0) ≤ v780494 (fun ω => w110935 ω ≠ w398963 _ (w136914 U₀) ω) +
        v780494 (fun ω => w870515 ω ≠ w398963 _ (w136914 X) ω ∨ w136914 X ω ≠ w136914 Z ω + w136914 U₀ ω) := by
      apply v724198.w268309
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1]
      simp only [w398963, hκ, w136914] at hC ⊢
      rw [hC.2]
      push_cast
      ring
    have hC : v780494 (fun ω => w870515 ω ≠ w398963 _ (w136914 X) ω ∨ w136914 X ω ≠ w136914 Z ω + w136914 U₀ ω) ≤
        v780494 (fun ω => w870515 ω ≠ w398963 _ (w136914 X) ω) + v780494 (fun ω => w136914 X ω ≠ w136914 Z ω + w136914 U₀ ω) := by
      apply v724198.w268309
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [w424921.2, w746814.2]
  have w496657 : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have w108215 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) w768970
    have := sc.w746105
    have w143865 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (one_div_le_one_div_of_le (by norm_num) sc.w487912)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.w840497
    have he0 := sc.w126749
    have hT := sc.w487912
    have w860464 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) w860464 (by norm_num)
    have w977972 : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have w472331 := w341261 w310520 hpr w647906 w242663 hτ.le hτ1 w496657
  set w246440 := w.v439092 P sc.n b w870515
  set w745381 := w.v439092 P sc.n a w870515 ⊞₂ w851296 (w.A.res P) Z
  have hG : w081091 sc.n b a ≤ w530770 w246440 w745381 :=
    w.w539985 P h7 (by exact_mod_cast hlo) w173335.w321324 J.w321324 w173335.supp J.supp w746814.1 w512847
  set u := w.A.w420401 P (J.Y X)
  set v := w.A.w420401 P (w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z)
  have hu : dist u w246440 ≤ sc.e := h1 w870515 w746814
  have w573381 : dist v w745381 ≤ 7 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.A.w420401 P wz) ≤ 3 * sc.e := (w.w429674 P _ _).trans (by rw [dist_comm]; exact w653034)
    have d2 : dist (w.A.w420401 P w680947) (w.v439092 P sc.n a w110935) ≤ 2 * sc.e := by
      have := (w.w429674 P w680947 (w173335.Y U₀)).trans hda
      have := h2 w110935 w424921
      linarith [dist_triangle (w.A.w420401 P w680947) (w.A.w420401 P (w173335.Y U₀)) (w.v439092 P sc.n a w110935)]
    have d3 : dist (w.A.w420401 P w680947 ⊞₂ w.A.w420401 P w045498) (w.v439092 P sc.n a w110935 ⊞₂ w851296 (w.A.res P) Z) ≤ 3 * sc.e := by
      have := w539883.w933315 (w.A.w420401 P w680947) (w.A.w420401 P w045498) (w.v439092 P sc.n a w110935) (w851296 (w.A.res P) Z)
      linarith
    have w485701 : dist (w.v439092 P sc.n a w110935 ⊞₂ w851296 (w.A.res P) Z) w745381 ≤ 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
      linarith
    linarith [dist_triangle v (w.A.w420401 P wz) (w.A.w420401 P w680947 ⊞₂ w.A.w420401 P w045498),
      dist_triangle v (w.A.w420401 P w680947 ⊞₂ w.A.w420401 P w045498) (w.v439092 P sc.n a w110935 ⊞₂ w851296 (w.A.res P) Z),
      dist_triangle v (w.v439092 P sc.n a w110935 ⊞₂ w851296 (w.A.res P) Z) w745381]
  have w247376 : w225675 u = w225675 (J.Y X) := v746865.w466093 P _
  have w867565 : w225675 v = w225675 (w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z) := v746865.w466093 P _
  have w480617 : w225675 w246440 ≤ w225675 (J.Y X) + sc.e := by
    have := dist_triangle w246440 u 0
    unfold w225675 at w247376 ⊢
    rw [dist_comm] at hu
    linarith
  have w674330 : w530770 w246440 v - w530770 u v ≤ dist w246440 u * w225675 v := w000746 w246440 u v
  have w399631 : w530770 w745381 w246440 - w530770 v w246440 ≤ dist w745381 v * w225675 w246440 := w000746 w745381 v w246440
  rw [w539883.w044525 w745381 w246440, w539883.w044525 v w246440] at w399631
  have p1 : dist w246440 u * w225675 v ≤ sc.e * w225675 (w173335.Y U₀ ⊞₂ w851296 w.A.tow058570 Z) := by
    rw [w867565, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold w225675; exact dist_nonneg)
  have p2 : dist w745381 v * w225675 w246440 ≤ (7 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) * (w225675 (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul w573381 w480617 (by unfold w225675; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := w745381)])
  have hd : dist u v ^ 2 = w225675 u ^ 2 + w225675 v ^ 2 - 2 * w530770 u v := by unfold w530770; ring
  rw [hd, w247376, w867565]
  linarith

end w883580
