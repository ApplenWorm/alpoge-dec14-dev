module
public import P.M30483
public import P.M42796
public import P.M87564
public import P.M70818
public import P.M90820
public import P.M91284

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {sc : w816080}

theorem w871488 {β : L ≃ₐ[ℚ] L} {q w166199 : ℕ} [NeZero q] [NeZero w166199] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q b) (w173335 : w.w514595 sc β w166199 a) {Z X : w131897 → w778835 w.D q} {U₀ : w131897 → w778835 w.D w166199}
    (hZU : w369767 (v908891 Z U₀)) (hX : w369767 X) {τ₀ : ℝ} (w647906 : 0 ≤ τ₀) (w242663 : τ₀ ≤ 1 / 4)
    (w169242 : v780494 (fun ω => w.w623945 β X ω ≠ w.w623945 β Z ω + w.w623945 β U₀ ω) ≤ τ₀)
    {w680947 w045498 wz : w.W.M.F} (hda : dist w680947 (w173335.Y U₀) ≤ sc.e)
    (w653034 : dist wz (w173335.Y U₀ ⊞₂ w851296 w.W Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (w.w623945 β X) →
      dist (w.v040221 P (J.Y X)) (w.v886128.v439092 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (w.w623945 β U₀) →
      dist (w.v040221 P (w173335.Y U₀)) (w.v886128.v439092 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.v040221 P wz) (w.v040221 P w680947 ⊞₂ w.v040221 P w045498) ≤ sc.e)
    (h4 : dist (w.v040221 P w045498) (w851296 (w.A.res P) Z) ≤ sc.e) :
    dist (w.v040221 P (J.Y X)) (w.v040221 P (w173335.Y U₀ ⊞₂ w851296 w.W Z)) ^ 2 ≤
      w225675 (J.Y X) ^ 2 + w225675 (w173335.Y U₀ ⊞₂ w851296 w.W Z) ^ 2 - 2 * w081091 sc.n b a +
        2 * (sc.e * w225675 (w173335.Y U₀ ⊞₂ w851296 w.W Z) +
          (7 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) * (w225675 (J.Y X) + sc.e)) := by
  obtain ⟨w336062, w079495, w080951⟩ := w250976.1 hZU
  have w512847 : Loc Z := w336062.1
  have hSp : P ∈ w.w467740 := J.w131364 hP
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
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hrd : ∀ a, w.w293067 P sc.n a = w.w834790 P hSp sc.n a := fun a => w.w191849 hSp sc.n a
  obtain ⟨w870515, w669738⟩ := w.w104564 hSp (n := sc.n) (β := β) hX
  have w746814 : w.w625872 P sc.n sc.τ w870515 (w.w623945 β X) := w669738.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  have hρ : ∃ j, IsUnit (w.w834790 P hSp sc.n (w.v072991 β j)) := by
    obtain ⟨j, hj⟩ := w.w084876 hSp β sc.n
    exact ⟨j, by rwa [hrd] at hj⟩
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (one_div_le_one_div_of_le (by norm_num) sc.w487912)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.w840497
    have he0 := sc.w126749
    have hT := sc.w487912
    have w860464 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) w860464 (by norm_num)
    have w977972 : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have w908310 : (0 : ℝ) < w166199 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w166199)
  have w542729 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * w166199 := by
    have := w173335.hat
    nlinarith
  have w125084 : (P : ℕ) ^ sc.n ≤ w166199 := by
    have w703474 : sc.τ ≤ 1 := by linarith
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ w166199 := by nlinarith
    exact_mod_cast this
  obtain ⟨w110935, w303304, w343407, w139782⟩ :=
    w883580.Field.w699141 (w.v072991 β) (w.w834790 P hSp sc.n) hρ w079495 w512847 w080951.symm w125084
  have w424921 : w.w625872 P sc.n sc.τ w110935 (w.w623945 β U₀) := by
    refine ⟨w303304, ?_⟩
    simp only [hrd]
    refine w139782.trans ?_
    rw [div_le_iff₀ w908310]
    exact w542729
  set κ : w778835 w.D q → ZMod ((P : ℕ) ^ sc.n) := fun c => w.w293067 P sc.n (w136914 (w.v072991 β) c) with hκ
  have w990265 : w704569 (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have w243264 : w369767 fun ω => w110935 ω + κ (Z ω) := (w181844.shift w424921.1 w343407 w990265).1
  have w800729 := w.v886128.w030310 P h7 w173335.w321324 w173335.le_one w512847 κ w424921.1 w343407 w746814.1 w243264
  have w310520 : Loc fun ω => w110935 ω + κ (Z ω) - w870515 ω :=
    v724198.w863886 (v724198.w863886 w424921.1.1 w512847 fun u z => u + κ z) w746814.1.1 fun u v => u - v
  have hpr : v780494 (fun ω => w110935 ω + κ (Z ω) - w870515 ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : v780494 (fun ω => w110935 ω + κ (Z ω) - w870515 ω ≠ 0) ≤ v780494 (fun ω => w110935 ω ≠ w.w293067 P sc.n (w.w623945 β U₀ ω)) +
        v780494 (fun ω => w870515 ω ≠ w.w293067 P sc.n (w.w623945 β X ω) ∨ w.w623945 β X ω ≠ w.w623945 β Z ω + w.w623945 β U₀ ω) := by
      apply v724198.w268309
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1, hC.2, map_add]
      simp only [hκ, w178017.w623945]
      abel
    have hC : v780494 (fun ω => w870515 ω ≠ w.w293067 P sc.n (w.w623945 β X ω) ∨ w.w623945 β X ω ≠ w.w623945 β Z ω + w.w623945 β U₀ ω) ≤
        v780494 (fun ω => w870515 ω ≠ w.w293067 P sc.n (w.w623945 β X ω)) + v780494 (fun ω => w.w623945 β X ω ≠ w.w623945 β Z ω + w.w623945 β U₀ ω) := by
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
  have w472331 := w341261 w310520 hpr w647906 w242663 hτ.le hτ1 w496657
  set w246440 : (w.A.res P).M.F := w.v886128.v439092 P sc.n b w870515
  set w745381 : (w.A.res P).M.F := w.v886128.v439092 P sc.n a w870515 ⊞₂ w851296 (w.A.res P) Z
  set w441057 : (w.A.res P).M.F := w.v886128.v439092 P sc.n a w110935
  have hG : w081091 sc.n b a ≤ w530770 w246440 w745381 :=
    w.v886128.w539985 P h7 (by exact_mod_cast hlo) w173335.w321324 J.w321324 w173335.supp J.supp w746814.1 w512847
  set u := w.v040221 P (J.Y X)
  set v := w.v040221 P (w173335.Y U₀ ⊞₂ w851296 w.W Z)
  have hu : dist u w246440 ≤ sc.e := h1 w870515 w746814
  have w573381 : dist v w745381 ≤ 7 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.v040221 P wz) ≤ 3 * sc.e := (w.w608838 P _ _).trans (by rw [dist_comm]; exact w653034)
    have d2 : dist (w.v040221 P w680947) (w441057) ≤ 2 * sc.e := by
      have := (w.w608838 P w680947 (w173335.Y U₀)).trans hda
      have := h2 w110935 w424921
      linarith [dist_triangle (w.v040221 P w680947) (w.v040221 P (w173335.Y U₀)) (w441057)]
    have d3 : dist (w.v040221 P w680947 ⊞₂ w.v040221 P w045498) (w441057 ⊞₂ w851296 (w.A.res P) Z) ≤ 3 * sc.e := by
      have := w539883.w933315 (w.v040221 P w680947) (w.v040221 P w045498) (w441057) (w851296 (w.A.res P) Z)
      linarith
    have w485701 : dist (w441057 ⊞₂ w851296 (w.A.res P) Z) w745381 ≤ 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T :=
      w800729.trans (by linarith [w472331])
    have t1 := dist_triangle v (w.v040221 P wz) (w.v040221 P w680947 ⊞₂ w.v040221 P w045498)
    have t2 := dist_triangle v (w.v040221 P w680947 ⊞₂ w.v040221 P w045498) (w441057 ⊞₂ w851296 (w.A.res P) Z)
    have w823203 : dist v w745381 ≤ dist v (w441057 ⊞₂ w851296 (w.A.res P) Z) +
        dist (w441057 ⊞₂ w851296 (w.A.res P) Z) w745381 := dist_triangle _ _ _
    linarith
  have w247376 : w225675 u = w225675 (J.Y X) := (w.w986725 hSp _).2
  have w867565 : w225675 v = w225675 (w173335.Y U₀ ⊞₂ w851296 w.W Z) := (w.w986725 hSp _).2
  have w480617 : w225675 w246440 ≤ w225675 (J.Y X) + sc.e := by
    have := dist_triangle w246440 u 0
    unfold w225675 at w247376 ⊢
    rw [dist_comm] at hu
    linarith
  have w674330 : w530770 w246440 v - w530770 u v ≤ dist w246440 u * w225675 v := w000746 w246440 u v
  have w399631 : w530770 w745381 w246440 - w530770 v w246440 ≤ dist w745381 v * w225675 w246440 := w000746 w745381 v w246440
  rw [w539883.w044525 w745381 w246440, w539883.w044525 v w246440] at w399631
  have p1 : dist w246440 u * w225675 v ≤ sc.e * w225675 (w173335.Y U₀ ⊞₂ w851296 w.W Z) := by
    rw [w867565, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold w225675; exact dist_nonneg)
  have p2 : dist w745381 v * w225675 w246440 ≤ (7 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) * (w225675 (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul w573381 w480617 (by unfold w225675; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := w745381)])
  have hd : dist u v ^ 2 = w225675 u ^ 2 + w225675 v ^ 2 - 2 * w530770 u v := by unfold w530770; ring
  rw [hd, w247376, w867565]
  linarith

end w178017

end w883580.Field.v690086
