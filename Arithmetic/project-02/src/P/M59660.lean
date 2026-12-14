module

public import P.M36396

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.v317288
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : w889322 B Z W V X} {y : V → v297605}
  (h0 : T ≠ 0) (hy : 0 < Flat.w844658 y) {D : w974874 B} {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀)
include h0 hy hD

theorem w263568 (hR : ∀ b, D.v048733 b ⊆ w349048 y) (N n : ℕ) :
    w952187 F.tov412880 ((T.w857491 N).w595371 (T.w857491 n)) y D.node D.pos
      ((N + n) * w389865 F T y fun b => convexHull ℝ (D.v048733 b)) fun b => w772680 (D.v048733 b) := by
  have hP : w485098 (w349048 y) fun b => convexHull ℝ (D.v048733 b) := fun b =>
    ⟨(w431261 hD b).convexHull, (w009009 D b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, w107972⟩ := v413367 F h0 hy hP
  have hmem : ∀ a, D.pos a ∈ D.v048733 (D.node a) := fun a => ⟨a, rfl, rfl⟩
  have h := hψ.w411369 F hy (w085598 (w825182 h0 N) (w825182 h0 n)) (w186413 y) D.node
    (fun a => ⟨D.pos a, hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (w825182 h0 N) (w825182 h0 n), ψ.pow, ψ.pow, w107972, ← add_mul] at h
  simpa only [w307519 (w009009 D _).isBounded] using! h

theorem w781158 (hγ : 0 < γ₀) {K : B → Set v297605} (hK : w485098 (w349048 y) K) (w730030 : ∀ b, D.v048733 b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (w315482 : κ * ∑ b, w772680 (K b) ≤ θ)
    (hθ : ∀ K' : B → Set v297605, w485098 (w349048 y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (w772680 (K b) - w772680 (K' b)) →
      w389865 F T y K + θ ≤ w389865 F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    w389865 F T y K - κ * δ + κ * ∑ b, (w772680 (D.v048733 b) - w772680 (D.w268908 t b)) ≤
      w389865 F T y fun b => convexHull ℝ (D.w268908 t b) := by
  obtain ⟨hX, w014601⟩ := w565372 hK (w316018 D t) (w549707 hD hγ t) fun b =>
    (w840305 hD ht b).trans (convexHull_min (w730030 b) (hK b).2.2.1)
  have w799057 : ∑ b, (w772680 (D.v048733 b) - w772680 (D.w268908 t b)) ≤ ∑ b, (w772680 (K b) - w772680 (convexHull ℝ (D.w268908 t b))) :=
    sum_le_sum fun b _ => by
      rw [w307519 (w316018 D t b).isBounded]
      linarith [w217900 (w730030 b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b, (w772680 (K b) - w772680 (convexHull ℝ (D.w268908 t b)))) with hle | hle
  · have w264725 : ∑ b, (w772680 (K b) - w772680 (convexHull ℝ (D.w268908 t b))) ≤ ∑ b, w772680 (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (w849396 (hX b).2.1.isBounded)
    linarith [hθ _ hX w014601 hle, mul_le_mul_of_nonneg_left (w799057.trans w264725) hκ, mul_nonneg hκ hδ]
  · linarith [w324689 F h0 hy hX hK w014601, mul_le_mul_of_nonneg_left (w799057.trans hle) hκ]

theorem w753250 [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.v048733 b ⊆ w349048 y) {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (w450747 : Flat.w844658 y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, w772680 (D.v048733 b)) * Real.log (Fintype.card W) ≤
      F.val (w156992 (T.v276697 D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (w772680 (D.v048733 b) - w772680 (D.w268908 t b)) ≤ w389865 F T y fun b => convexHull ℝ (D.w268908 t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (w389865 F T y fun b => convexHull ℝ (D.v048733 b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (Fintype.card D.C * (Flat.w844658 y * Real.log 2) / η))
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, w648310, w107972⟩ := w978300 F h0 hy hD hγ hR hκ he hε' (q * r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n, hn⟩ : ∃ n, n = r * m := ⟨_, rfl⟩
  have w815254 : ((q * r * m : ℕ) : ℝ) = q * n := by rw [hn, mul_assoc, Nat.cast_mul]
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have w143865 : (0 : ℝ) < n := ((le_max_left _ _).trans_lt hr).trans_le hrn
  have w463900 : ∀ (L : Type) [Fintype L], Real.log (Fintype.card (Fin n → L)) = n * Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have w325299 := w252352 F hD (T.w857491 (q * r * m)) (T.w857491 n) (w825182 h0 n) y (w672144 hD hR) t hact
    (w263568 F h0 hy hD hR _ n) fun i => le_trans (by
      rw [w463900, w815254]
      have h1 := mul_le_mul_of_nonneg_left w450747 w143865.le
      have h2 := mul_le_mul_of_nonneg_left (hD.w160781 i) (by positivity : 0 ≤ κ * (q * n))
      linarith) (w648310 i)
  have w313408 := (mul_le_mul_of_nonneg_left hs w143865.le).trans (w144028 F T D.node n _)
  have w015207 : Fintype.card D.C * (Flat.w844658 y * Real.log 2) ≤ n * η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [w463900, w463900, w815254] at w325299
  rw [w815254] at w107972
  refine le_of_mul_le_mul_left ?_ w143865
  linarith

omit hD in
theorem w269056 [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → v297605), Function.Surjective node →
      s + (∑ b, w772680 (v746049 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (w156992 (T.v276697 node) (Sum.elim y pos))) : s ≤ w389865 F T y fun _ => w349048 y := by
  obtain ⟨K, hK, hE, hθ⟩ := w810324 F h0 hy
  have w512847 := Real.log_natCast_nonneg (Fintype.card Z)
  suffices main : ∀ ε > 0, s ≤ w389865 F T y K + ε * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀, hγ, w574207⟩ := w137770 K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) hε
  obtain ⟨c, hc, w615323⟩ : ∃ c > 0, c * γ₀ = Flat.w844658 y * (1 + Real.log (Fintype.card Z)) :=
    ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ, w965683, hθ⟩ := hθ (ε / c) (div_pos hε hc)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (c * (∑ b, w772680 (K b)) / θ))
  have w190203 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have w315482 : c / q * ∑ b, w772680 (K b) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' w190203]
    exact (div_le_iff₀ w965683).1 ((le_max_right _ _).trans hq.le)
  have hε' : 0 < ε / (2 * q + 1) := by positivity
  obtain ⟨S, hS, w849675⟩ := w909430 F h0 hy hK hε'
  obtain ⟨D, hD, w886503⟩ := w574207 S fun b => (hS b).2
  have hΦ := (w324689 F h0 hy
    (w565372 hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (w565372 hK (w009009 D) (w431261 hD) fun b => (w886503 b).2).1
    fun b => convexHull_mono (w886503 b).1).trans w849675
  have w325299 := w753250 F h0 hy hD hγ (fun b => (w886503 b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 w190203)
    (div_pos hc w190203).le (by rw [div_mul_cancel₀ c w190203.ne', w615323]; linarith) (h D.A D.node D.pos hD.w069986)
    (w781158 F h0 hy hD hγ hK (fun b => (w886503 b).2) (div_pos hε hc).le (div_pos hc w190203).le w315482 hθ) hε'
  have h1 : q * (c / q * (ε / c)) = ε := by field_simp
  have h2 := mul_div_cancel₀ ε (by positivity : (2 * q + 1 : ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ q + 1)]

end w357961.v174784.v317288
