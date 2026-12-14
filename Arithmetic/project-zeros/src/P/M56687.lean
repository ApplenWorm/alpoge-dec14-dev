module

public import P.M66062
public import P.M19850

@[expose] public section

open Finset Filter Topology

namespace w357961

open w080086

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → v297605} {e : w651222 → Λ}

open Classical in
noncomputable def w168261 (e : w651222 → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ w960977 e z.1 z.2}

theorem w300699 {p q : Λ} : (p, q) ∈ w168261 e ↔ p ≠ q ∧ w960977 e p q := by
  simp [w168261]

theorem w252978 (he : ∀ l, pos (e l) = w246940 l) : (w168261 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), w300699.2 ⟨fun h => ?_, w044738 he true true⟩⟩
  have := w632436 ((he (0, true)).symm.trans ((congrArg pos h).trans (he (1, true))))
  simp at this

theorem w103350 (he : ∀ l, pos (e l) = w246940 l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (w269974 : ∀ f : v412880 Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ w168261 e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (w156992 (ℓ i) id) + ρ i * s ≤ f.val (w156992 b id))
    (h : ∀ f : v412880 Λ, f.w078039 → (∀ p q, w960977 e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (w156992 (ℓ i) id) + ρ i ≤ f.val (w156992 b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (w156992 x id) +
          f.val (w156992 b id)) :
    w451035 w724855.v233276 (push e (w412903 Q)) (w595371 x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine w451035.w720757 (hx.1.w595371 hb.1) (w085598 hx.2 hb.2) fun f hf => ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine (w355855 f e Q).trans ?_
  obtain ⟨s, hs, hd, w573381⟩ := w269974 f
  have hd' : ∀ p q, w960977 e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    rcases eq_or_ne p q with rfl | w713276
    · simp [f.w471543]
    · exact hd (p, q) (w300699.2 ⟨w713276, hpq⟩)
  have hL : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · nlinarith [w961654 he f le_rfl hd', f.v479103 (w156992 x id), f.v479103 (w156992 b id)]
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs
  have key := h _ (hf.v563462 _ hsi)
    (fun p q hpq => by rw [v412880.w622924, inv_mul_le_iff₀ hs0]; exact hd' p q hpq)
    fun i hi => by
      simp only [v412880.w068595]
      linarith [mul_le_mul_of_nonneg_left (w573381 i hi) hsi, mul_inv_cancel_right₀ hs0.ne' (ρ i)]
  simp only [v412880.w622924, v412880.w068595, ← mul_sum] at key
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 hs0)
  linarith

end

theorem w719612 {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 :=
    by
  have h1 : 1 < Real.exp y := by simpa using Real.exp_lt_exp.2 hy
  have hc := Nat.le_ceil (Real.exp y)
  have hc' : (⌈Real.exp y⌉₊ : ℝ) < Real.exp y + 1 := Nat.ceil_lt_add_one (Real.exp_pos y).le
  have hw : 0 < (⌈Real.exp y⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp y⌉₊, ?_, (Real.le_log_iff_exp_le hw).2 hc, ?_⟩
  · have : (1 : ℝ) < ⌈Real.exp y⌉₊ := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  · rw [Real.log_le_iff_le_exp hw, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]

theorem w253431 {ι : Type} [Fintype ι] (l : ι → w048932 v297605) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 <
    κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).v818434) ≤ δ := by
  have hn : ∀ i, 0 ≤ (l i).v818434 := fun i => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hS : 0 < 4 * (∑ i, (l i).v818434 + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hn i]
  obtain ⟨m, hm0, hm1, w304552⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ κ / 4 ∧ m * (4 * (∑ i, (l i).v818434 + 1)) ≤ δ :=
    ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  refine ⟨m, hm0, by linarith, fun i => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) (mem_univ i)) hm0.le]

theorem w103917 (F : Flat) (hF : F.w078039) (hF' : F.w735106) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (l : ι → w048932 v297605) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l
        i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → v297605) (e : w651222 → Λ) (π : v297605 → Λ) (ϱ :
        ℕ) (B : ℝ),
      (∀ l, pos (e l) = w246940 l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : w048932 v297605) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.v818434 ≤ N
          →
        (∀ G : Flat, G.w078039 → G.w735106 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          w451035 w724855.v233276 (push e (w412903 (Fin w))) (w595371 (w857491 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (w156992 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', w674770, w781590⟩ := w253431 l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := w474197 F l hl hκ' w781590
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := w061774 hκ'
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  obtain ⟨ℓ, w487548, w122429, w127989⟩ : ∃ ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ, (∀ i, Integral (ℓ i)) ∧
      (∀ i, (l i).T ≠ 0 → ℓ i ≠ 0) ∧
      ∀ (G : v412880 Λ) i, G.val (w156992 (ℓ i) id) = G.val (w156992 (l i).T (π ∘ (l i).y)) := by
    choose q hq w679150 using fun i => w078311 (l i).T
    have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
    refine ⟨fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T), fun i => (w679150 i).push _,
      fun i hi => w081962 (smul_ne_zero (hq' i) hi) _, fun G i => ?_⟩
    rw [G.push', Function.id_comp, G.smul (hq' i)]
  have w081204 : ∀ i, (F.v663963 pos).val (w156992 (ℓ i) id) = F.val (w156992 (l i).T (pos ∘ π ∘ (l i).y)) :=
    fun i => w127989 _ i
  obtain ⟨c, hc, w915468⟩ := w778951 (F.v663963 pos)
    (w252978 he) (len := fun z => dist (pos z.1) (pos z.2))
    (fun z hz => dist_pos.2 (hpos.ne (w300699.1 hz).1))
    (fun z _ => by rw [v412880.w153851, F.w749239])
    w487548 (w122429 i₀ h₀)
  obtain ⟨ϱ, w041845⟩ := exists_nat_gt (2 * c / κ)
  have w729198 : (0 : ℝ) < ϱ := (div_nonneg (by linarith) hκ.le).trans_lt w041845
  have w712789 : 2 * c < ϱ * κ := (div_lt_iff₀ hκ).1 w041845
  obtain ⟨M, w630093⟩ := Finite.exists_le fun i => F.val (w156992 (l i).T (pos ∘ π ∘ (l i).y))
  have w646646 : 0 ≤ M := (F.v479103 _).trans (w630093 i₀)
  set α : ℝ := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have w751545 : 0 ≤ (ϱ : ℝ) / γ := by positivity
  have w846707 : 0 < t := by rw [ht]; linarith [mul_nonneg hα0 w646646]
  have w982931 : 0 ≤ c * (32 * (t + 1) + α + 1) := mul_nonneg hc (by linarith)
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ,
    ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1), he,
    fun p hp => (hπ p hp).1.trans (by linarith), by exact_mod_cast w729198, by linarith, ?_⟩
  intro x N v hxI hx0 hxy hN w254376 w573381
  have w595136 : 0 ≤ N := by linarith
  have w974297 : v ≤ N := (w573381 F hF hF' fun i => by linarith).trans <| by
    simpa using F.w273074 (x.w099673.mono w254376) 0 zero_le_one fun u => by
      rw [F.w749239, dist_zero_left]; exact hxy u
  obtain ⟨w, w503105, hwl, hwu⟩ := w719612 (mul_pos w846707 (by linarith : 0 < N))
  have w187204 : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]; ring
  have w881088 : (ϱ : ℝ) * N ≤ γ * Real.log w := by
    have h1 : (ϱ : ℝ) * N / γ ≤ Real.log w := by
      linarith [mul_nonneg (mul_nonneg hα0 w646646) w595136, mul_nonneg w729198.le w595136]
    linarith [(div_le_iff₀ hγ).1 h1]
  set u := max 0 (v - 2 * κ' * N) with hu
  have hu1 : v - 2 * κ' * N ≤ u := hu ▸ le_max_right _ _
  have w680897 : (ϱ : ℝ) * u ≤ ϱ * N :=
    mul_le_mul_of_nonneg_left (hu ▸ max_le w595136 (by linarith [mul_nonneg hκ'.le w595136])) w729198.le
  obtain ⟨a, w350689, w158765⟩ : ∃ a : ℕ, 4 * ϱ * N ≤ a * δ ∧ (a : ℝ) ≤ α * N := by
    refine ⟨⌈4 * ϱ * N / δ⌉₊, (div_le_iff₀ hδ).1 (Nat.le_ceil _), ?_⟩
    have : α * N = 4 * ϱ * N / δ + N := by rw [hα]; ring
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * ϱ * N / δ)]
  set Γ := 32 * Real.log w - ϱ * u with hΓ
  obtain ⟨Y, _, b, w577920, w055743, w098717, hbz, hbF, hbs⟩ := w915468 a Γ fun i => by
    rw [w081204]
    linarith [mul_le_mul w158765 (w630093 i) (F.v479103 _) (mul_nonneg hα0 w595136),
      div_nonneg (mul_nonneg w729198.le w595136) hγ.le,
      mul_nonneg (mul_nonneg hα0 w646646) w595136, mul_nonneg w729198.le w595136]
  have hB : c * (Γ + a + 1) ≤ (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have := mul_le_mul_of_nonneg_left (show Γ + a + 1 ≤ (32 * (t + 1) + α + 1) * N by
      linarith [mul_nonneg w729198.le (hu ▸ le_max_left _ _ : (0 : ℝ) ≤ u)]) hc
    linarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) w846707.le) w595136]
  haveI : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
  refine ⟨w, Y, inferInstance, b, w503105, w577920, w103350 he (Fin w)
    ⟨(hxI.push _).w857491 _, w825182 (w081962 hx0 _) _⟩ ⟨w577920, w055743⟩ ℓ a
    _ hbs fun f hf hd w281643 => ?_, w098717.trans hB, fun z => (hbz z).trans (Real.exp_le_exp.2 hB),
    by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) w595136,
      mul_nonneg w982931 w595136], ?_⟩
  · rw [Fintype.card_fin, f.pow, f.push', Function.id_comp]
    have hax := w961654 he f zero_le_one (by simpa using hd)
    have hb := w281643 i₀ (w122429 i₀ h₀)
    rw [w081204, F.w995867 _ _ fun u v => by rw [Subsingleton.elim u v]] at hb
    have hx := mul_nonneg w729198.le (f.v479103 (w156992 x.T (π ∘ x.y)))
    have w353666 : Γ ≤ f.val (w156992 b id) := by
      linarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (f.v479103 (w156992 (ℓ i₀) id))]
    rcases hcases Λ pos e π he hπ x N v hxy w254376 w573381 f hf hd with h1 | ⟨i, hi⟩ | h3
    · linarith [mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg w)]
    · have hTi : (l i).T ≠ 0 := fun h => by rw [h, f.zero, F.zero] at hi; linarith
      have hi' := w281643 i (w122429 i hTi)
      rw [w127989, w081204] at hi'
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
    · linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.v479103 _) h3 : u ≤ _) w729198.le,
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
  · rw [v412880.w772218, Function.comp_id] at hbF
    linarith [mul_le_mul_of_nonneg_left hu1 w729198.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : κ' ≤ κ / 4) w729198.le) w595136,
      le_mul_of_one_le_right (mul_nonneg w729198.le hκ.le) hN]

end Liouville

end w357961
