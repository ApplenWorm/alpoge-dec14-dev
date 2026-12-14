import P.M45419
import P.M66640
import P.M24838
import P.M36676
import P.M35331

noncomputable section

open MvPolynomial Filter Topology

namespace w439130.w772194

namespace w967689

theorem w877736 {n : ℕ} (v : v506607 n) : w142498 (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + w142498 v := by
  simp [w142498, Fin.sum_univ_succ]

theorem w520261 (w501723 : w915377) (w152886 : w823593) (w667848 : w041309)
    (w606282 : w817885) (w690977 : w878916) : w791061 := by
  intro k K _ _ _ _ n Y C ξ D l ζ h w740395 hN hh
  obtain ⟨hξ, hD, hζ, w203525, w227894⟩ := hN
  obtain ⟨t, Δ, Z, w512847, hS0⟩ := w667848 k K (v696134 n Y.M) n ξ (w087580 Y.x ξ D ζ (aeval Y.x h))
      ⟨Y⟩ hξ
  choose S₀ w209012 using hS0
  obtain ⟨S, hS, w975557⟩ : ∃ S : v696134 n Y.M → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, w492717 ξ t (S v) = aeval ξ Δ * w087580 Y.x ξ D ζ (aeval Y.x h) v) ∧
        S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases w573381 : v = .frame 0 0
    · subst w573381
      simp [w087580, w540563, Y.x_zero, w293528]
    · simp only [w573381, ↓reduceIte]
      exact w209012 v
  set s := w087580 Y.x ξ D ζ (aeval Y.x h) with hs
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, w087580, w540563]
  set w := w197712 Δ S with hw
  have hΔ : ∀ p ∈ Z.w715738, w765188 p (Polynomial.C Δ) ≠ 0 := fun p hp => w741837 w512847 hp
  have hrel : ∀ G : MvPolynomial (v696134 n Y.M) k, aeval s G = 0 → ∀ p ∈ Z.w715738, aeval (w p) G = 0 :=
    fun G hG p hp => w062837 w512847 hS hG hp
  have w502249 : ∀ (a : Fin (n + 1)) (p : v506607 n × ℂ),
      Z.v455516 (fun i => w379750 (S (.frame a i))) 1 p = fun i => w p (.frame a i) := by
    intro a p
    funext i
    simp only [v748001.v455516, hw, w197712, pow_one]
    rw [w512847.w937512, w426176]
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
    refine (w740395 _).2 ⟨fun h0 => by simpa [w783849 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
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
  have w286148 : ∀ p ∈ Z.w715738, ∀ i, v137121 (fun a α => algebraMap k ℂ (l i a α)) (fun a => w p
      (.frame 0 a))
      (fun a b => w p (.frame a b)) = (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (w824052 (l i) - w118867 k i * X v696134.zeta) (by
      rw [map_sub, map_mul, w796005, w488603, aeval_X, sub_eq_zero, hsx]
      simpa [hs, w087580] using w203525 i) p hp
    rw [map_sub, map_mul, w796005, w488603, aeval_X, sub_eq_zero, w721131 p hp] at h1
    exact h1
  have w700477 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.w715738,
      ‖w p (.frame 0 a) * v015178 (fun b c => w p (.frame b c)) α‖ ^ 2 ≤
        B * w142498 fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := v983619 w512847 w690977 hS (X (v696134.frame 0 a) * w976284 k α)
      (fun i => w118867 k i * X v696134.zeta) (by
        simp only [map_mul, aeval_X, w295146, w488603]
        exact w227894 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, w295146, w488603] at h1
    rwa [w721131 p hp] at h1
  choose B hB using w700477
  obtain ⟨B', hB'⟩ := w629348 w501723 (fun i a α => algebraMap k ℂ (l i a α)) B
  obtain ⟨-, -, w000881⟩ := w152886 n 0 0 Z (fun i => i.elim0)
  obtain ⟨a₀, ha₀⟩ := w000881.exists
  have w291618 : ∀ p ∈ Z.w715738, ∃ (U : Set (v506607 n)) (τ : v506607 n → ℂ), Z.w166675 U τ ∧ p.1 ∈ U ∧ τ
      p.1 = p.2 := by
    intro p hp
    obtain ⟨-, -, τ, hτ, w546120, -⟩ := ha₀ p hp
    refine ⟨_, τ, hτ, Metric.mem_ball_self ?_, w546120⟩
    have h0 : 0 ≤ w142498 p.1 := Finset.sum_nonneg fun _ _ => by positivity
    exact pow_pos (div_pos (norm_pos_iff.2 hp.2) (pow_pos (by linarith) _)) _
  have hdiff : ∀ U τ, Z.w166675 U τ → ∀ y ∈ U, ∀ a i,
      DifferentiableAt ℂ (fun z => Z.v455516 (fun i => w379750 (S (.frame a i))) 1 (z, τ z) i) y
          := by
    intro U τ hU y hy a i
    simpa [v748001.v455516, pow_one] using w294863 Z (w379750 (S (.frame a i))) hU hy
  have w560890 : ∀ U τ, Z.w166675 U τ → ∀ y ∈ U,
      w926074 (fun z => Z.v455516 (fun i => w379750 (S (.frame 0 i))) 1 (z, τ z)) y =
        fun a => Z.v455516 (fun i => w379750 (S (.frame a i))) 1 (y, τ y) := by
    intro U τ hU y hy
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [w926074]
    · simp only [w926074, Fin.cons_succ]
      funext i
      rw [w705481 (hdiff U τ hU y hy 0)]
      simp only [v748001.v455516, pow_one]
      exact w606282 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) w512847 (fun i'
          => hD i' j)
        (by rw [hS]; simp [hs, w087580, w540563]) (by rw [hS]; simp [hs, w087580,
            w540563]) U τ hU y hy
  have htan : ∀ p ∈ Z.w715738, ∀ a, C.v864413 (fun i => w p (.frame 0 i)) fun i => w p (.frame a i)
      := by
    intro p hp a m
    refine Fin.cases ?_ (fun j => ?_) a
    · obtain ⟨e, he⟩ := C.homogeneous m
      rw [w956447 he, (w167635 p hp).2 m, mul_zero]
    · obtain ⟨U, τ, hU, hpU, hτ⟩ := w291618 p hp
      have hχ : DifferentiableAt ℂ (fun z => Z.v455516 (fun i => w379750 (S (.frame 0 i))) 1 (z,
          τ z)) p.1 :=
        differentiableAt_pi.2 (hdiff U τ hU p.1 hpU 0)
      have w307406 : ∀ᶠ z in 𝓝 p.1,
          eval (Z.v455516 (fun i => w379750 (S (.frame 0 i))) 1 (z, τ z)) (C.eqn m) = 0 := by
        filter_upwards [hU.1.mem_nhds hpU] with z hz
        rw [w502249]
        exact (w167635 _ (hU.2.2 z hz)).2 m
      have h1 := w519786 (C.eqn m) hχ w307406 (w984732 j)
      have h2 := congrFun (w560890 U τ hU p.1 hpU) j.succ
      simp only [w926074, Fin.cons_succ] at h2
      rw [h2, hτ, w502249, w502249] at h1
      exact h1
  refine ⟨t, Δ, Z, ⟨1, fun a i => w379750 (S (.frame a i)), fun i α => algebraMap k ℂ (l 0 i α),
      ?_, ?_, ?_, ?_⟩,
    ⟨w512847, rfl, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, w087580, w540563]⟩⟩, ?_⟩
  · rw [w975557, w379750, Polynomial.map_C, ← w512847.1, pow_one]
  · intro p hp
    simp only [w502249]
    refine ⟨w167635 p hp, htan p hp, w981506 w501723
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [w286148 p hp 0]
    simpa using w023143 p hp
  · intro U τ hU y hy
    exact w560890 U τ hU y hy
  · refine ⟨B', fun p hp => ?_⟩
    simp only [w502249]
    rw [← w877736]
    exact hB' _ _ _ _ (by simp) (w286148 p hp) fun a α => hB a α p hp
  · intro p hp
    simp only [w045503.v779970, w502249]
    exact w224029 p hp

end w967689

open w967689 in
theorem w638781 : w749935 :=
  fun w501723 w152886 w667848 w606282 w690977 => w520261 w501723 w152886 w667848 w606282 w690977

end w439130.w772194
