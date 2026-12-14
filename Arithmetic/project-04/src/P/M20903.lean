import P.M20410
import P.M86425
import P.M24838
import P.M36676
import P.M77905

noncomputable section

open MvPolynomial Filter Topology

namespace w439130.w772194.v795747

namespace w967689

open w439130.w772194.w967689 (w197712 w062837 v983619
  w741837 w705481 w294863)
open w439130.w772194.w533971 (w379107 w034707)

theorem w877736 {n : ℕ} (v : v506607 n) : w142498 (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + w142498 v := by
  simp [w142498, Fin.sum_univ_succ]

theorem w520261 (w501723 : w915377) (w208275 : w889430) (w667848 : w041309)
    (w606282 : w817885) (w690977 : w878916) : w791061 := by
  intro k K _ _ _ _ n Y C ω ε ξ D l ζ h hP hN hh
  obtain ⟨hC, σ, θ, u, hσ, hθ, hu, w058356⟩ := hP
  obtain ⟨hξ, hD, hζ, w203525, w227894⟩ := hN
  choose c hcx w826260 using fun j => w058356 (D j)
  obtain ⟨β, hβ⟩ := w379107 (w540563 Y.x D) (w034707 Y hD)
  set s := w087580 (R := C.R) Y.x ξ D c ζ (aeval Y.x h) (v015178 (w540563 Y.x D) β) with hs
  obtain ⟨t, Δ, Z, w512847, hS0⟩ := w667848 k K (v696134 n Y.M C.R) n ξ s ⟨Y⟩ hξ
  choose S₀ w209012 using hS0
  obtain ⟨S, hS, w975557⟩ : ∃ S : v696134 n Y.M C.R → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, w492717 ξ t (S v) = aeval ξ Δ * s v) ∧ S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases w573381 : v = .frame 0 0
    · subst w573381
      simp [hs, w087580, w540563, Y.x_zero, w293528]
    · simp only [w573381, ↓reduceIte]
      exact w209012 v
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, w087580, w540563]
  set w := w197712 Δ S with hw
  have hΔ : ∀ p ∈ Z.w715738, w765188 p (Polynomial.C Δ) ≠ 0 := fun p hp => w741837 w512847 hp
  have hrel : ∀ G : MvPolynomial (v696134 n Y.M C.R) k, aeval s G = 0 → ∀ p ∈ Z.w715738,
      aeval (w p) G = 0 :=
    fun G hG p hp => w062837 w512847 hS hG hp
  have w502249 : ∀ {ι : Type} (e : ι → v696134 n Y.M C.R) (p : v506607 n × ℂ),
      Z.v455516 (fun i => w379750 (S (e i))) 1 p = fun i => w p (e i) := by
    intro ι e p
    funext i
    simp only [v748001.v455516, hw, w197712, pow_one]
    rw [w512847.w937512, w426176]
  have w599972 : (fun b a => aeval s (w137665 θ u b a)) = w137285 ω ε D := by
    rw [w074301, hsx]
    funext b a
    cases b using Fin.cases with
    | zero => simp [w137285, (hu a).2]
    | succ j => simp [w137285, hs, w087580, w826260 j a]
  have w563614 : ∀ p, C.v157218 (fun i => w p (.frame 0 i)) (fun j r => w p (.lift j r)) =
      fun b a => aeval (w p) (w137665 θ u b a) := by
    intro p
    rw [w074301]
    funext b a
    cases b using Fin.cases with
    | zero => simp [Pair.v157218, (hu a).1, aeval_def]
    | succ j => simp [Pair.v157218, v279246, hθ, aeval_def]
  have w783849 : ∀ p ∈ Z.w715738, w p (.frame 0 0) = 1 := fun p hp => by
    simp only [hw, w197712, w975557, div_self (hΔ p hp)]
  have w721131 : ∀ p ∈ Z.w715738, (fun j => w p (.coord j)) = p.1 := by
    intro p hp
    funext j
    have h1 := w512847.w789641 (S := S (.coord j)) (S' := Polynomial.C (Δ * X j))
      (by rw [w916771, w916771, hS, w293528]; simp [hs, w087580, mul_comm]) hp
    have h2 := hΔ p hp
    rw [w318453] at h2
    simp only [hw, w197712, h1, w318453, map_mul, map_X, eval_X]
    exact mul_div_cancel_left₀ _ h2
  have w167635 : ∀ p ∈ Z.w715738, (fun i => w p (.frame 0 i)) ∈ C.w715738 := by
    intro p hp
    refine (hC _).2 ⟨fun h0 => by simpa [w783849 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
    have hG' : aeval s (rename (v696134.frame 0) G) = 0 := by
      rw [aeval_rename]
      exact (congrArg (aeval · G) hsx).trans hG
    have h1 := hrel _ hG' p hp
    rwa [aeval_rename] at h1
  have w224029 : ∀ p ∈ Z.w715738, aeval (fun i => w p (.frame 0 i)) h ≠ 0 := by
    intro p hp h0
    have h1 := hrel (rename (v696134.frame 0) h * X v696134.w172235 - 1) (by
      rw [map_sub, map_mul, aeval_rename, aeval_X, map_one]
      rw [show s ∘ v696134.frame 0 = Y.x from hsx]
      simp [hs, w087580, hh]) p hp
    rw [map_sub, map_mul, aeval_rename, aeval_X, map_one] at h1
    rw [show w p ∘ v696134.frame 0 = fun i => w p (.frame 0 i) from rfl, h0] at h1
    simp at h1
  have w023143 : ∀ p ∈ Z.w715738, w p .zeta ≠ 0 := by
    intro p hp h0
    have h1 := hrel (X v696134.zeta * X v696134.w683702 - 1) (by simp [hs, w087580, hζ]) p hp
    simp [h0] at h1
  have w346771 : ∀ p ∈ Z.w715738, v015178 (fun a i => w p (.frame a i)) β ≠ 0 := by
    intro p hp h0
    have h1 := hrel (v015178 (fun a i => X (v696134.frame a i)) β * X v696134.w793990 - 1) (by
      rw [map_sub, map_mul, map_one, aeval_X]
      rw [w389597]
      simp [hs, w087580, hβ]) p hp
    rw [map_sub, map_mul, map_one, aeval_X] at h1
    rw [w389597] at h1
    simp [h0] at h1
  have hdx : ∀ p ∈ Z.w715738, ∀ j i, w p (.frame j.succ i) =
      v279246 C.field (fun i => w p (.frame 0 i)) (fun r => w p (.lift j r)) i := by
    intro p hp j i
    have h1 := hrel (X (v696134.frame j.succ i) -
        ∑ r, X (v696134.lift j r) * rename (v696134.frame 0) (σ r i)) (by
      simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename]
      rw [show s ∘ v696134.frame 0 = Y.x from hsx]
      simp [hs, w087580, w540563, hcx j i]) p hp
    simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename, sub_eq_zero] at h1
    rw [h1]
    simp [v279246, hσ, aeval_def, Function.comp_def]
  have w286148 : ∀ p ∈ Z.w715738, ∀ i, v137121 (fun a α => algebraMap k ℂ (l i a α))
      (fun a => w p (.frame 0 a))
        (C.v157218 (fun a => w p (.frame 0 a)) fun j r => w p (.lift j r)) =
        (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (v137121 (fun a α => MvPolynomial.C (l i a α)) (fun a => X (v696134.frame 0 a))
        (w137665 θ u) - w118867 k i * X v696134.zeta) (by
      rw [map_sub, map_mul, aeval_X, w488603, sub_eq_zero]
      rw [w505649]
      simp only [aeval_C, aeval_X]
      rw [hsx, w599972]
      simpa [hs, w087580] using w203525 i) p hp
    rw [map_sub, map_mul, aeval_X, w488603, sub_eq_zero] at h1
    rw [w505649] at h1
    simp only [aeval_C, aeval_X] at h1
    rw [w563614, ← w721131 p hp]
    exact h1
  have w700477 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.w715738,
      ‖w p (.frame 0 a) * v015178 (C.v157218 (fun a => w p (.frame 0 a))
        fun j r => w p (.lift j r)) α‖ ^ 2 ≤
        B * w142498 fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := v983619 w512847 w690977 hS (X (v696134.frame 0 a) * v015178 (w137665 θ u) α)
      (fun i => w118867 k i * X v696134.zeta) (by
        simp only [map_mul, aeval_X, w488603]
        rw [w389597]
        rw [w599972]
        simpa [hs, w087580, w540563] using w227894 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, w488603] at h1
    rw [w389597] at h1
    rw [w563614, ← w721131 p hp]
    exact h1
  choose B hB using w700477
  obtain ⟨B', hB'⟩ := w629348 w501723 (fun i a α => algebraMap k ℂ (l i a α)) B
  have hinner : ∀ p ∈ Z.w715738, (fun i => w p (.frame 0 i)) ∈ C.v668078 := by
    intro p hp
    have hy := w167635 p hp
    obtain ⟨w959473, -, -, ⟨w879939, w613851, -⟩, w340201⟩ := C.fibre _ hy
    have hB : ∀ a, ∃ c', v279246 C.field (fun i => w p (.frame 0 i)) c' =
        fun i => w p (.frame a i) := by
      intro a
      cases a using Fin.cases with
      | zero => exact ⟨w879939, w613851⟩
      | succ j => exact ⟨fun r => w p (.lift j r), funext fun i => (hdx p hp j i).symm⟩
    have hframe : C.w012146 (fun i => w p (.frame 0 i)) fun a i => w p (.frame a i) := by
      refine ⟨hy, fun a => ?_, w761555 w501723 (w346771 p hp)⟩
      obtain ⟨c', hc'⟩ := hB a
      change C.v864413 _ (fun i => w p (.frame a i))
      rw [← hc']
      exact w959473 c'
    refine ⟨hy, w340201.1 fun V hV => ?_⟩
    exact w797268 C.field _ _ hB
      ((((w208275 _ _ C.toCone).2.2 _ hy).2.2.1) _ hframe V hV)
  refine ⟨t, Δ, Z, ⟨fun i => w379750 (S (.frame 0 i)), fun j r => w379750 (S (.lift j r)),
      fun i α => algebraMap k ℂ (l 0 i α), ?_, ?_, ?_, ?_⟩,
    ⟨w512847, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, w087580, w540563]⟩⟩, ?_⟩
  · rw [w975557, w379750, Polynomial.map_C, ← w512847.1, pow_one]
  · intro p hp
    rw [w502249 (v696134.frame 0) p]
    simp only [w502249]
    refine ⟨hinner p hp, w167635 p hp, w981506 w501723
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [w286148 p hp 0]
    simpa using w023143 p hp
  · intro U τ hU y hy j
    have hq : (y, τ y) ∈ Z.w715738 := hU.2.2 y hy
    funext i
    have hd := w606282 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) w512847
      (fun i' => hD i' j) (by rw [hS]; simp [hs, w087580, w540563])
      (by rw [hS]; simp [hs, w087580, w540563]) U τ hU y hy
    have e0 : (fun z => Z.v455516 (fun i => w379750 (S (.frame 0 i))) 1 (z, τ z) i) =
        fun z => w021680 (w379750 (S (.frame 0 i))) (z, τ z) / eval z Z.w739387 := by
      funext z
      simp [v748001.v455516]
    have e1 : w021680 (w379750 (S (.frame j.succ i))) (y, τ y) / eval y Z.w739387 =
        w (y, τ y) (.frame j.succ i) := by
      simpa [v748001.v455516] using congrFun (w502249 (v696134.frame j.succ) (y, τ y)) i
    rw [w705481 (fun i' => by
      simpa [v748001.v455516] using w294863 Z (w379750 (S (.frame 0 i'))) hU hy)]
    rw [e0, hd, e1, w502249 (v696134.frame 0), w502249 (v696134.lift j), hdx _ hq]
  · refine ⟨B', fun p hp W hW => ?_⟩
    subst hW
    rw [w502249 (v696134.frame 0) p]
    simp only [w502249]
    rw [← w877736]
    exact hB' _ _ _ _ (by simp) (w286148 p hp) fun a α => hB a α p hp
  · intro p hp
    rw [w502249 (v696134.frame 0) p]
    exact w224029 p hp

end w967689

theorem w638781 : w749935 :=
  fun w501723 w208275 _ w667848 w606282 w690977 =>
    w967689.w520261 w501723 w208275 w667848 w606282 w690977

end w439130.w772194.v795747
