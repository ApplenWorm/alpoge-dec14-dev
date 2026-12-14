module
public import P.M51897
public import P.M08807
public import P.M12124
public import P.M38925

@[expose] public section

open Polynomial MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100.w805619
open w357961 w357961.w904492 w357961.w080701 w903466 w920300.w209100

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {F G : K[X]} {𝔟 : w657597 M}

theorem w886853 (A : ℝ≥0) (x : M.F) {a : ℝ} (h₁ : -(A : ℝ) < a) (h₂ : a ≤ A) :
    (x.v311397 A).step a = x.step a := by
  show (if a ≤ -(A : ℝ) then ⊤ else if a ≤ (A : ℝ) then x.step a else ⊥) = x.step a
  rw [if_neg (not_le.2 h₁), if_pos h₂]

theorem w696825 : (w004295 ((0 : K) : OnePoint K)).det ≠ 0 := by
  have h : w004295 ((0 : K) : OnePoint K) = !![1, -0; 0, 1] := rfl
  rw [h, Matrix.det_fin_two_of]
  simp

theorem w154064 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G)
    (hψ : w689577 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) :
    1 ≤ w698702 ((0 : K) : OnePoint K) (w555703 F G) (w465446 (w689577 F G ((0 : K) : OnePoint K)) F G) := by
  have w736210 : G ≠ 0 := by
    rintro rfl
    have hu : IsUnit F := isCoprime_zero_right.1 hFG
    have h0 : w555703 F 0 = 0 := by simp [w555703, natDegree_eq_zero_of_isUnit hu]
    omega
  have w432456 : G.eval 0 = 0 := by
    have h := hψ
    change v455516 (F.eval 0) (G.eval 0) = ((0 : K) : OnePoint K) at h
    unfold v455516 at h
    split_ifs at h with h0
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · rcases div_eq_zero_iff.1 (OnePoint.coe_injective h) with h1 | h1
      · exact h1
      · exact absurd h1 h0
  rw [hψ]
  change 1 ≤ rootMultiplicity (0 : K) (G - C 0 * F)
  rw [map_zero, zero_mul, sub_zero]
  exact Polynomial.rootMultiplicity_pos'.2 ⟨w736210, w432456⟩

def w834905 (𝔟 : w657597 M) (z : M.F) (n : ℕ) (φ : ℝ) : ℝ :=
  𝔟.v748064 (w004295 ((0 : K) : OnePoint K)) ((w390207 z φ).v311397 (n : ℝ≥0))

theorem w990620 (𝔟 : w657597 M) (z : M.F) (n : ℕ) : Monotone (w834905 𝔟 z n) := by
  intro φ φ' hφ
  refine w657597.w766881 𝔟 w696825 fun a => w588927 (fun b => ?_) _ a
  rw [w100375, w100375]
  exact z.anti (by linarith)

theorem w253805 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (w028456 : 𝔟.w015542)
    (hψ : w689577 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) {e : ℕ}
    (he : w698702 ((0 : K) : OnePoint K) (w555703 F G) (w465446 (w689577 F G ((0 : K) : OnePoint K)) F G) = e)
    (he1 : 1 ≤ e) (z : M.F) (n : ℕ) (θ : ℝ) :
    ∑ r : Fin e, w834905 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) ≤
      w834905 (w374343 F G (w555703 F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ := by
  have hg := (w696825 : (w004295 ((0 : K) : OnePoint K)).det ≠ 0)
  have heR : (0 : ℝ) < e := by exact_mod_cast he1
  have he0 : (e : ℝ≥0) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hL := w567863.w721477 (𝔟 := 𝔟) hFG hδ hψ he n
    (fun r : Fin e => (w390207 z ((((r : ℕ) : ℝ) + θ) / e)).v311397 (n : ℝ≥0))
    ((w390207 ((e : ℝ≥0) • z) θ).v311397 ((e * n : ℕ) : ℝ≥0)) (by
      intro j hj r k hk hjk
      beta_reduce
      have hj' : (j : ℝ) < 2 * n := by exact_mod_cast hj
      have hk' : (k : ℝ) < 2 * ((e * n : ℕ) : ℝ) := by exact_mod_cast hk
      have w195378 : (e : ℝ) * j + ((r : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
      have h1 : ((w390207 z ((((r : ℕ) : ℝ) + θ) / e)).v311397 (n : ℝ≥0)).step ((n : ℝ) - j) ≤
          z.step ((n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e) := by
        rw [w886853 (n : ℝ≥0) (w390207 z ((((r : ℕ) : ℝ) + θ) / e))
          (by push_cast; linarith) (by push_cast; linarith), w100375]
        exact z.anti (by linarith [Int.le_ceil ((n : ℝ) - j)])
      have h2 : z.step ((((e * n : ℕ) : ℝ) - k - θ) / e) ≤
          ((w390207 ((e : ℝ≥0) • z) θ).v311397 ((e * n : ℕ) : ℝ≥0)).step (((e * n : ℕ) : ℝ) - k) := by
        rw [w886853 ((e * n : ℕ) : ℝ≥0) (w390207 ((e : ℝ≥0) • z) θ)
          (by push_cast at hk' ⊢; linarith) (by push_cast; linarith), w100375]
        have hc : ⌈((e * n : ℕ) : ℝ) - (k : ℝ)⌉ = ((e * n : ℕ) : ℤ) - k := by
          rw [show ((e * n : ℕ) : ℝ) - (k : ℝ) = ((((e * n : ℕ) : ℤ) - k : ℤ) : ℝ) by push_cast <;> ring,
            Int.ceil_intCast]
        rw [hc, w560912.w927538 he0]
        apply le_of_eq
        congr 1
        push_cast <;> ring
      have h3 : (((e * n : ℕ) : ℝ) - k - θ) / e ≤ (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e := by
        have hd : (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e - (((e * n : ℕ) : ℝ) - k - θ) / e =
            ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := by
          push_cast
          field_simp
          ring
        have h0 : 0 ≤ ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := div_nonneg (by linarith) heR.le
        linarith
      exact h1.trans ((z.anti h3).trans h2))
  unfold w834905
  rw [w657597.w534824 _ hg (w438480 _ θ (e * n)),
    Finset.sum_congr rfl fun r _ => w657597.w534824 𝔟 hg (w438480 z _ n)]
  simp only [w657597.w625229]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    w344892 hFG hδ w028456]
  have h4 : (e : ℝ) * ((n : ℝ) * 𝔟.v857391) = ((e * n : ℕ) : ℝ) * 𝔟.v857391 := by push_cast; ring
  linarith

theorem w812857 {f : ℝ → ℝ} (hf : Monotone f) {e : ℕ} (he1 : 1 ≤ e) :
    (e : ℝ) * ∫ φ in (0 : ℝ)..1, f φ = ∑ r : Fin e, ∫ θ in (0 : ℝ)..1, f ((((r : ℕ) : ℝ) + θ) / e) := by
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hr : ∀ r : ℕ, ∫ θ in (0 : ℝ)..1, f (((r : ℝ) + θ) / e) =
      (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ := by
    intro r
    simp_rw [add_div]
    rw [intervalIntegral.integral_comp_add_div f heR, smul_eq_mul, zero_div, add_zero,
      show ((r : ℝ) / e + 1 / e) = ((r + 1 : ℕ) : ℝ) / e by push_cast; ring]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / e) (n := e) (fun k _ => hf.intervalIntegrable)
  simp only [Nat.cast_zero, zero_div, div_self heR] at hsum
  rw [← hsum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ)]
  exact Finset.sum_congr rfl fun r _ => (hr r).symm

theorem w117524 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (w028456 : 𝔟.w015542)
    (hψ : w689577 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) (z : M.F) :
    (w698702 ((0 : K) : OnePoint K) (w555703 F G) (w465446 (w689577 F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.v748064 (w004295 (w689577 F G ((0 : K) : OnePoint K))) z ≤
      (w374343 F G (w555703 F G) 𝔟).v748064 (w004295 ((0 : K) : OnePoint K)) ((w698702 ((0 : K) : OnePoint K) (w555703 F G) (w465446 (w689577 F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z) := by
  have he1 := w154064 hFG hδ hψ
  obtain ⟨e, he⟩ : ∃ e, w698702 ((0 : K) : OnePoint K) (w555703 F G)
      (w465446 (w689577 F G ((0 : K) : OnePoint K)) F G) = e := ⟨_, rfl⟩
  rw [he] at he1 ⊢
  rw [hψ]
  have hg := (w696825 : (w004295 ((0 : K) : OnePoint K)).det ≠ 0)
  have hint : ∀ n : ℕ, (e : ℝ) * 𝔟.v748064 (w004295 ((0 : K) : OnePoint K)) (z.v311397 (n : ℝ≥0)) ≤
      (w374343 F G (w555703 F G) 𝔟).v748064 (w004295 ((0 : K) : OnePoint K))
        (((e : ℝ≥0) • z).v311397 ((e * n : ℕ) : ℝ≥0)) := by
    intro n
    rw [w657597.w058208 𝔟 hg z n, w657597.w058208 _ hg _ (e * n)]
    have hmono : ∀ r : Fin e, Monotone fun θ : ℝ => w834905 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) := by
      intro r a b hab
      apply w990620
      gcongr
    show (e : ℝ) * ∫ θ in (0 : ℝ)..1, w834905 𝔟 z n θ ≤
      ∫ θ in (0 : ℝ)..1, w834905 (w374343 F G (w555703 F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ
    rw [w812857 (w990620 𝔟 z n) he1,
      ← intervalIntegral.integral_finset_sum fun r _ => (hmono r).intervalIntegrable]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Monotone.intervalIntegrable fun a b hab => Finset.sum_le_sum fun r _ => hmono r hab)
      (w990620 _ _ _).intervalIntegrable fun θ _ => ?_
    exact w253805 hFG hδ w028456 hψ he he1 z n θ
  have w305252 := (w657597.w499987 𝔟 hg z).const_mul (e : ℝ)
  have w602443 := (w657597.w499987 (w374343 F G (w555703 F G) 𝔟) hg ((e : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n he1) tendsto_id)
  exact le_of_tendsto_of_tendsto' w305252 w602443 hint

end w920300.w209100.w805619
