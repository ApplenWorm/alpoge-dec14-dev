module

public import P.M36396
import P.M06599

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.v317288
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : w889322 B Z W V X} {y : V → v297605}
  (h0 : T ≠ 0) (hy : 0 < Flat.w844658 y) {D : w974874 B} {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀)
include h0 hy hD

theorem w263568 (hR : ∀ b, D.v048733 b ⊆ w349048 y) (N n : ℕ) :
    w952187 F.tov412880 ((T.w857491 N).w595371 (T.w857491 n)) y D.node D.pos
      ((N + n) * w389865 F T y fun b => convexHull ℝ (D.v048733 b)) fun b => w772680 (D.v048733 b) := by
  have hB : w485098 (w349048 y) fun b => convexHull ℝ (D.v048733 b) := fun b =>
    ⟨(w431261 hD b).convexHull, (w009009 D b).isCompact_convexHull (𝕜 := ℝ),
      convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, w573381⟩ := v413367 F h0 hy hB
  have hN := w136327.w825182 h0 N
  have hn := w136327.w825182 h0 n
  have := w668408.w411369 F hy hψ (w085598 hN hn) (w186413 y) D.node
    (fun a => ⟨D.pos a, hR _ ⟨a, rfl, rfl⟩⟩) fun a => subset_convexHull ℝ _ ⟨a, rfl, rfl⟩
  simp only [ψ.mul _ hN hn, ψ.pow, w573381, ← add_mul, w307519 (w009009 D _).isBounded] at this
  exact this

theorem w781158 (hγ : 0 < γ₀) {K : B → Set v297605} (hK : w485098 (w349048 y) K)
    (w730030 : ∀ b, D.v048733 b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (w315482 : κ * ∑ b, w772680 (K b) ≤ θ)
    (hθ : ∀ K' : B → Set v297605, w485098 (w349048 y) K' → (∀ b, K' b ⊆ K b) →
      δ ≤ ∑ b, (w772680 (K b) - w772680 (K' b)) →
      w389865 F T y K + θ ≤ w389865 F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    w389865 F T y K - κ * δ + κ * ∑ b, (w772680 (D.v048733 b) - w772680 (D.w268908 t b)) ≤
      w389865 F T y fun b => convexHull ℝ (D.w268908 t b) := by
  obtain ⟨hK', hsub⟩ := w565372 hK (w316018 D t) (w549707 hD hγ t) fun b =>
    (w840305 hD ht b).trans (convexHull_min (w730030 b) (hK b).2.2.1)
  have hd : ∑ b, (w772680 (D.v048733 b) - w772680 (D.w268908 t b)) ≤
      ∑ b, (w772680 (K b) - w772680 (convexHull ℝ (D.w268908 t b))) :=
    sum_le_sum fun b _ => by
      rw [w307519 (w316018 D t b).isBounded]
      linarith [w217900 (w730030 b) (hK b).2.1.isBounded]
  by_cases h : δ ≤ ∑ b, (w772680 (K b) - w772680 (convexHull ℝ (D.w268908 t b)))
  · have h1 : ∑ b, (w772680 (K b) - w772680 (convexHull ℝ (D.w268908 t b))) ≤ ∑ b, w772680 (K b) :=
      sum_le_sum fun b _ => by linarith [w849396 (hK' b).2.1.isBounded]
    linarith [hθ _ hK' hsub h, mul_le_mul_of_nonneg_left (hd.trans h1) hκ, mul_nonneg hκ hδ]
  · linarith [w324689 F h0 hy hK' hK hsub,
      mul_le_mul_of_nonneg_left (hd.trans (not_le.1 h).le) hκ]

theorem w753250 [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.v048733 b ⊆ w349048 y)
    {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (w450747 : Flat.w844658 y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, w772680 (D.v048733 b)) * Real.log (Fintype.card W) ≤
      F.val (w156992 (T.v276697 D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (w772680 (D.v048733 b) - w772680 (D.w268908 t b)) ≤
        w389865 F T y fun b => convexHull ℝ (D.w268908 t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (w389865 F T y fun b => convexHull ℝ (D.v048733 b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  have hc : ∀ (Y : Type) [Fintype Y] (k : ℕ), Real.log (Fintype.card (Fin k → Y)) =
      k * Real.log (Fintype.card Y) := fun Y _ k => by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (Fintype.card D.C * (Flat.w844658 y * Real.log 2)) / (q * ε'))
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, w721173, w107972⟩ :=
    w978300 F h0 hy hD hγ hR hκ he (half_pos hε') (q * r)
      (Nat.mul_pos hq (Nat.cast_pos.1 hr0))
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have w325299 := w252352 F hD (T.w857491 (q * r * m)) (T.w857491 (r * m)) (w136327.w825182 h0 _) y
    (w672144 hD hR) t hact (w263568 F h0 hy hD hR _ _) fun i => by
      have := mul_le_mul_of_nonneg_left (w450747.trans (mul_le_mul_of_nonneg_left (hD.w160781 i)
        (by positivity))) (by positivity : (0 : ℝ) ≤ r * m)
      have := w721173 i
      rw [hc]
      push_cast at *
      linarith
  have := w144028 F T D.node (r * m) (Sum.elim y D.pos)
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ r * m)
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < q * ε')).1 hr
  have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ r * (q * ε'))
  rw [hc, hc] at w325299
  push_cast at *
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < r * m)
  linarith

omit hD in
theorem w269056 [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → v297605),
      Function.Surjective node →
      s + (∑ b, w772680 (v746049 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (w156992 (T.v276697 node) (Sum.elim y pos))) : s ≤ w389865 F T y fun _ => w349048 y := by
  obtain ⟨K, hK, w430520, w159613⟩ := w810324 F h0 hy
  rw [← w430520]
  refine le_of_forall_pos_le_add fun e he => ?_
  have hL : 0 ≤ Real.log (Fintype.card Z) := Real.log_natCast_nonneg _
  have hd : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
  set e1 := e / (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z))
  have he1 : 0 < e1 := div_pos he hd
  obtain ⟨g, hg, hcap⟩ := w137770 K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) he1
  set c := Flat.w844658 y * (1 + Real.log (Fintype.card Z)) / g with h2
  have hc : 0 < c := by positivity
  obtain ⟨θ, hθ, w145591⟩ := w159613 (e1 / c) (by positivity)
  have hV : 0 ≤ ∑ b, w772680 (K b) := sum_nonneg fun b _ => w849396 (hK b).2.1.isBounded
  obtain ⟨q, hq⟩ := exists_nat_gt (c * (∑ b, w772680 (K b)) / θ)
  have w190203 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨S, hS, w572634⟩ := w909430 F h0 hy hK (ε := e1 / (2 * q + 1)) (by positivity)
  obtain ⟨D, hD, w886503⟩ := hcap S fun b => (hS b).2
  have hR : ∀ b, D.v048733 b ⊆ K b := fun b => (w886503 b).2
  have hP := w324689 F h0 hy (w565372 hK (fun b => (S b).finite_toSet)
    (fun b => Finset.coe_nonempty.2 (hS b).1) fun b => (hS b).2).1
    (w565372 hK (w009009 D) (w431261 hD) hR).1 fun b => convexHull_mono (w886503 b).1
  have := w753250 F h0 hy hD hg (fun b => (hR b).trans (hK b).2.2.2) (Nat.cast_pos.1 w190203)
    (κ := c / q) (by positivity)
    (by rw [div_mul_cancel₀ _ w190203.ne', h2, div_mul_cancel₀ _ hg.ne']; nlinarith)
    (h D.A D.node D.pos hD.w069986) (w781158 F h0 hy hD hg hK hR (by positivity) (by positivity)
      (by rw [div_mul_eq_mul_div, div_le_iff₀ w190203]; linarith [(div_lt_iff₀ hθ).1 hq]) w145591)
    (ε' := e1 / (2 * q + 1)) (by positivity)
  have : (q : ℝ) * (c / q * (e1 / c)) = e1 := by field_simp
  have : (2 * q + 1) * (e1 / (2 * q + 1)) = e1 := by field_simp
  have : e1 * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) = e := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_le_mul_of_nonneg_left (hP.trans w572634) (by positivity : (0 : ℝ) ≤ q + 1)]

end w357961.v174784.v317288
