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

theorem w300699 {p q : Λ} : (p, q) ∈ w168261 e ↔ p ≠ q ∧ w960977 e p q := by simp [w168261]

theorem w252978 (he : ∀ l, pos (e l) = w246940 l) : (w168261 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), w300699.2 ⟨fun h => ?_, w044738 he _ _⟩⟩
  simpa using w632436 ((he _).symm.trans ((congrArg pos h).trans (he _)))

theorem w103350 (he : ∀ l, pos (e l) = w246940 l) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p) → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (w269974 : ∀ f : v412880 Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ w168261 e, f.d z.1 z.2 ≤ s * dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (w156992 (ℓ i) id) + ρ i * s ≤ f.val (w156992 b id))
    (h : ∀ f : v412880 Λ, f.w078039 → (∀ p q, w960977 e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (w156992 (ℓ i) id) + ρ i ≤ f.val (w156992 b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (w156992 x id) + f.val (w156992 b id)) :
    w451035 w724855.v233276 (push e (w412903 Q)) (w595371 x b) := by
  have : Nonempty Λ := ⟨e (0, true)⟩
  refine w451035.w720757 (hx.1.w595371 hb.1) (w085598 hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (w355855 f e Q).trans ?_
  obtain ⟨s, hs, hd, w107972⟩ := w269974 f
  have hd' : ∀ p q, w960977 e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp : p = q
    · rw [hp, f.w471543, dist_self, mul_zero]
    · exact hd (p, q) (w300699.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (w961654 he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.v479103 (w156992 x id), f.v479103 (w156992 b id)]
  have h1 := h (f.v563462 s⁻¹ (inv_nonneg.2 hs.le)) (v412880.v974137.v563462 hf _ _)
    (fun p q hpq => by rw [v412880.w622924, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [v412880.w068595, v412880.w068595, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (w107972 i hi)
      field_simp
  simp only [v412880.w068595, v412880.w622924, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)

end

theorem w719612 {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]

theorem w253431 {ι : Type} [Fintype ι] (l : ι → w048932 v297605) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).v818434) ≤ δ := by
  have h0 : ∀ i, 0 ≤ (l i).v818434 := fun i => (l i).w099673.v479103
  have hS : 0 ≤ ∑ i, (l i).v818434 := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ / 4) (δ / (4 * (∑ i, (l i).v818434 + 1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ / 4) (δ / (4 * (∑ i, (l i).v818434 + 1))))
  have h2 : 0 ≤ min (κ / 4) (δ / (4 * (∑ i, (l i).v818434 + 1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith

theorem w103917 (F : Flat) (hF : F.w078039) (hF' : F.w735106) {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → w048932 v297605) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → v297605) (e : w651222 → Λ) (π : v297605 → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = w246940 l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : w048932 v297605) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.v818434 ≤ N →
        (∀ G : Flat, G.w078039 → G.w735106 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          w451035 w724855.v233276 (push e (w412903 (Fin w))) (w595371 (w857491 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (w156992 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', w674770, w781590⟩ := w253431 l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := w474197 F l hl hκ' w781590
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := w061774 hκ'
  have : Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => w078311 (l i).T
  have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T)
  have hℓ : ∀ (f : v412880 Λ) i, f.val (w156992 (ℓ i) id) = f.val (w156992 (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have w730413 : ℓ i₀ ≠ 0 := w081962 (smul_ne_zero (hq' i₀) h₀) _
  have w121385 : ∀ f : v412880 Λ, f.val (w156992 (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.w995867 _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, w915468⟩ := w778951 (A := fun i _ => ∀ v, (l i).X v) (E := w168261 e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.v663963 pos) (w252978 he)
    (fun z hz => dist_pos.2 (hpos.ne (w300699.1 hz).1)) (fun z _ => by rw [v412880.w153851, F.w749239])
    (fun i => (hint i).push _) w730413
  obtain ⟨ϱ, w041845⟩ := exists_nat_gt (2 * c / κ)
  have w729198 : (0 : ℝ) < ϱ := lt_of_le_of_lt (by positivity) w041845
  rw [div_lt_iff₀ hκ] at w041845
  set M := ∑ i, (F.v663963 pos).val (w156992 (ℓ i) id)
  have hM : ∀ i, (F.v663963 pos).val (w156992 (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.v663963 pos).val (w156992 (ℓ i) id)) (fun i _ => v412880.v479103 _ _) (mem_univ i)
  have w646646 : 0 ≤ M := (v412880.v479103 _ _).trans (hM i₀)
  set α := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 < α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have w846707 : 0 < t := by positivity
  have hB₁ : (0 : ℝ) ≤ ϱ * Fintype.card Λ := by positivity
  have hB₂ : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 w729198, by linarith,
    fun x N v hx hx0 hy hN w254376 w573381 => ?_⟩
  have w595136 : 0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := w719612 (mul_pos w846707 w595136)
  have w215666 : 0 ≤ 2 * κ' * N := by positivity
  have w974297 : v ≤ N := by
    have := F.w273074 (x.w099673.mono w254376) 0 zero_le_one fun u => by simpa [F.w749239] using hy u
    linarith [w573381 F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, w506213, hu⟩ : ∃ u, 0 ≤ u ∧ v - 2 * κ' * N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v - 2 * κ' * N ≤ r → u ≤ r :=
    ⟨max 0 (v - 2 * κ' * N), le_max_left .., le_max_right .., max_le w595136.le (by linarith), fun _ => max_le⟩
  have w680897 : ϱ * u ≤ ϱ * N := by gcongr
  have w503907 : 0 ≤ ϱ * u := by positivity
  set a := ⌈4 * ϱ / δ * N⌉₊
  have ha₁ : ϱ * N ≤ a * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * ϱ / δ * N)) (by positivity : 0 ≤ δ / 4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂ : a ≤ α * N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have w881088 : ϱ * N ≤ γ * Real.log w := by
    have h1 : ϱ / γ * N ≤ t * N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le w646646]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ : ∀ i, a * (F.v663963 pos).val (w156992 (ℓ i) id) ≤ 32 * Real.log w - ϱ * u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (v412880.v479103 _ _) (by positivity)
    have h2 : 0 ≤ ϱ / γ * N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, w055743, hY, hbz, w172889, w269974⟩ := w915468 a _ hΓ
  have hsize : c * (32 * Real.log w - ϱ * u + a + 1) ≤
      (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have h1 : c * (32 * Real.log w - ϱ * u + a + 1) ≤ c * ((32 * (t + 1) + α + 1) * N) := by
      gcongr
      linarith
    have h2 : 0 ≤ (ϱ * Fintype.card Λ + (t + 1)) * N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine w103350 he _ ⟨(hx.push _).w857491 _, w825182 (w081962 hx0 _) _⟩ ⟨hb, w055743⟩ ℓ a _ w269974
      fun f hf hd hfb => ?_
    have hx' : 0 ≤ f.val (w156992 x.T (π ∘ x.y)) := f.v479103 _
    have w801473 : 0 ≤ ϱ * f.val (w156992 x.T (π ∘ x.y)) := by positivity
    have w463900 := Real.log_natCast_nonneg w
    have w117114 := mul_le_mul_of_nonneg_right (w961654 (s := 1) he f zero_le_one (by simpa using hd)) w463900
    have hgauge := hfb i₀ w730413
    rw [w121385, w121385] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy w254376 w573381 f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h w463900]
    ·
      have h' : (F.v663963 pos).val (w156992 (ℓ i) id) + δ / 4 ≤ f.val (w156992 (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi : ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, v412880.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) w729198.le]
  · have : 0 ≤ (ϱ * Fintype.card Λ + c * (32 * (t + 1) + α + 1)) * N := by positivity
    linarith
  · have h1 : ϱ * κ ≤ ϱ * κ * N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv w729198.le
    have h3 := mul_le_mul_of_nonneg_left w674770 (by positivity : 0 ≤ ϱ * N)
    have h4 : F.val (w156992 b pos) ≤ 32 * Real.log w - ϱ * u + c := w172889
    linarith

end Liouville

end w357961
