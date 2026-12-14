module

public import P.M41036

@[expose] public section

open Finset Filter Topology

namespace w357961.w209440

private theorem w245272 {u v δ : ℝ} (hδ : 0 ≤ δ) (hq : u ^ 2 + v ^ 2 ≤ 512)
    (hs : 32 - δ ^ 2 / 32 ≤ u + v) :
    |u - 16| ≤ δ ∧ |v - 16| ≤ δ :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v - 16)]) hδ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (u - 16)]) hδ⟩

private theorem w575861 {u r δ : ℝ} (hu : |u - 16| ≤ δ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hr' : |r - 1 / 2| ≤ δ / 16) :
    |r * u - 8| ≤ 2 * δ := by
  obtain ⟨hu0, hu1⟩ := abs_le.1 hu
  obtain ⟨hr0, hr1⟩ := abs_le.1 hr'
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hr.1.le (sub_nonneg.2 hu1),
    mul_nonneg hr.1.le (by linarith : 0 ≤ u - 16 + δ),
    mul_nonneg (sub_nonneg.2 hr.2.le) (by linarith : (0 : ℝ) ≤ δ)]

private theorem w360386 {l α X δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hl : 8 - 3 * δ ≤ l)
    (hα : 8 - 2 * δ ≤ α) (h : l ^ 2 + α ^ 2 + 2 * X * α ≤ 128) : X ≤ 7 * δ := by
  by_contra! hX
  nlinarith [mul_nonneg (sub_nonneg.2 hl) (by linarith : 0 ≤ l + (8 - 3 * δ)),
    mul_nonneg (sub_nonneg.2 hα) (by linarith : 0 ≤ α + (8 - 2 * δ)),
    mul_lt_mul_of_pos_right hX (by linarith : 0 < α),
    mul_le_mul_of_nonneg_left hα (by linarith : 0 ≤ 7 * δ),
    mul_nonneg hδ (by linarith : 0 ≤ 16 - 8 * δ)]

theorem w493898 (x y x' y' : ℝ) : dist (!₂[x, y] : v297605) !₂[x', y'] ≤ |x - x'| + |y - y'| := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]
  nlinarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y')), sq_abs (x - x'),
    sq_abs (y - y')]

private theorem w593422 {l θ δ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (w308160 : 0 < l) (hl : |l - 8| ≤ 3 * δ)
    (hX : |l * Real.cos θ| ≤ 7 * δ) :
    dist (l • !₂[Real.cos θ, Real.sin θ] : v297605) !₂[0, 8] ≤ 17 * δ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h1 : 1 ≤ |Real.cos θ| + Real.sin θ := by
    nlinarith [sq_abs (Real.cos θ), Real.sin_sq_add_cos_sq θ,
      mul_nonneg (abs_nonneg (Real.cos θ)) (sub_nonneg.2 (Real.abs_cos_le_one θ)),
      mul_nonneg hs.le (sub_nonneg.2 (Real.sin_le_one θ))]
  rw [abs_mul, abs_of_pos w308160] at hX
  obtain ⟨w239942, w667311⟩ := abs_le.1 hl
  have e : (l • !₂[Real.cos θ, Real.sin θ] : v297605) = !₂[l * Real.cos θ, l * Real.sin θ] := by
    ext i; fin_cases i <;> simp
  have h2 : |l * Real.sin θ - 8| ≤ 10 * δ := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 w308160.le,
      mul_le_mul_of_nonneg_left (Real.sin_le_one θ) w308160.le,
      mul_nonneg w308160.le (abs_nonneg (Real.cos θ))]
  rw [e]
  refine (w493898 _ _ _ _).trans ?_
  rw [sub_zero, abs_mul, abs_of_pos w308160]
  linarith

variable {P : Type} (G : w615083 P)

private theorem w930016 {a b q : P} {r δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : G.d q a ^ 2 ≤ 128) (hb : G.d q b ^ 2 ≤ 128) (hα : 8 - 2 * δ ≤ r * G.d a b)
    (hβ : 8 - 2 * δ ≤ (1 - r) * G.d a b) : G.d q (G.w281695 a b r) ≤ 8 + 2 * δ := by
  have hs := G.w765257 a b r ⟨hr.1.le, hr.2.le⟩
  have hc := G.v990159 ⟨hr.1.le, hr.2.le⟩ hs.1 hs.2 q
  rw [G.v866139 (G.w281695 a b r) q, G.v866139 a q, G.v866139 b q] at hc
  have hm := mul_le_mul hα hβ (by linarith) (by linarith : 0 ≤ r * G.d a b)
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hr.2.le),
    mul_le_mul_of_nonneg_left hb hr.1.le,
    mul_self_lt_mul_self (by linarith) h, sq_nonneg δ]

theorem w473398 (a b q q' : P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ha : G.d q a ^ 2 ≤ 128)
    (hb : G.d q b ^ 2 ≤ 128) (ha' : G.d q' a ^ 2 ≤ 128) (hb' : G.d q' b ^ 2 ≤ 128)
    (hs : 32 - δ ^ 2 / 32 ≤ G.d a b + G.d q q') :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo 0 Real.pi, 0 < G.d a b ∧ 0 < G.d q (G.w281695 a b r) ∧
      HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-Real.cos θ * G.d a b) r ∧
      ∀ i, dist ((![!₂[-(r * G.d a b), 0], !₂[(1 - r) * G.d a b, 0],
        G.d q (G.w281695 a b r) • !₂[Real.cos θ, Real.sin θ]] : Fin 3 → v297605) i)
        ((![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → v297605) i) ≤ 17 * δ := by
  have hq := G.w098123 a q b q'
  rw [G.v866139 a q, G.v866139 b q'] at hq
  obtain ⟨hu, w573381⟩ := w245272 hδ.le (by linarith) hs
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hv1, w291978⟩ := abs_le.1 w573381
  have hab : 0 < G.d a b := by linarith
  obtain ⟨r, ⟨hr1, w367731⟩, hd⟩ := G.w973105 a b q (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by linarith : (1 : ℝ) / 2 < 1 / 2 + δ / 16) (by linarith)
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := w963491 G hab hd
  obtain ⟨h1, w860464⟩ := abs_le.1 (w575861 hu hr (abs_le.2 ⟨by linarith, by linarith⟩))
  have hr' : 1 - r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨h2, h2'⟩ := abs_le.1 (w575861 hu hr' (abs_le.2 ⟨by linarith, by linarith⟩))
  have e1 := w930016 G hδ.le hδ1 hr ha hb (by linarith) (by linarith)
  have e2 := w930016 G hδ.le hδ1 hr ha' hb' (by linarith) (by linarith)
  have w694113 := G.w707229 q (G.w281695 a b r) q'
  rw [G.v866139 (G.w281695 a b r) q'] at w694113
  have hl : |G.d q (G.w281695 a b r) - 8| ≤ 3 * δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hc := w677631 G a b q hr hk
  have x1 := w360386 hδ.le hδ1 (by linarith) (by linarith) (hc.1.trans ha)
  have w838305 := w360386 (l := G.d q (G.w281695 a b r)) (α := (1 - r) * G.d a b)
    (X := -(G.d q (G.w281695 a b r) * k)) hδ.le hδ1 (by linarith) (by linarith) (by nlinarith [hc.2])
  have hD : 0 < G.d q (G.w281695 a b r) := by linarith
  have w578897 : |k| < 1 := by
    rw [abs_lt]; constructor <;> by_contra! h
    · linarith [mul_le_mul_of_nonneg_left h hD.le]
    · linarith [mul_le_mul_of_nonneg_left h hD.le]
  obtain ⟨θ, hθ, rfl⟩ := w386434 w578897
  refine ⟨r, hr, θ, hθ, hab, hD, hk, ?_⟩
  intro i; fin_cases i
  iterate 2
    refine (w493898 _ _ _ _).trans ?_
    rw [sub_self, abs_zero, add_zero, abs_le]; constructor <;> linarith
  exact w593422 hθ hD hl (abs_le.2 ⟨by linarith, by linarith⟩)

theorem w833100 {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (w239942 : ∑ i, l i = 1)
    {A B : ι → v297605} {η : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) :
    dist (∑ i, l i • A i) (∑ i, l i • B i) ≤ η := by
  refine (dist_sum_sum_le_of_le univ (d := fun i => l i * η) fun i _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, w239942, one_mul])
  rw [dist_smul₀, Real.norm_of_nonneg (hl i)]
  exact mul_le_mul_of_nonneg_left (h i) (hl i)

theorem w191559 {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (w239942 : ∑ i, l i = 1)
    {A B : ι → v297605} {η R : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, x i ≤ dist (∑ j, l j • B j) (B i)) (hR : ∀ i, dist (∑ j, l j • B j) (B i) ≤ R) :
    ∑ i, l i * (x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) ≤ 4 * R * η := by
  have hc := w833100 hl w239942 h
  rw [dist_comm] at hc
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hl i)).trans_eq
    (by rw [← Finset.sum_mul, w239942, one_mul])
  have h4 := dist_triangle4 (∑ j, l j • B j) (∑ j, l j • A j) (A i) (B i)
  have hy := @dist_nonneg _ _ (∑ j, l j • A j) (A i)
  generalize dist (∑ j, l j • A j) (A i) = y at h4 hy ⊢
  have := hx i; have := hR i; have := hx0 i; have := h i; have hη := dist_nonneg.trans (h i)
  rcases le_total y (x i) with h' | h'
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * η - (x i - y)) (by linarith : 0 ≤ x i + y),
      mul_nonneg hη (by linarith : 0 ≤ 2 * R - x i - y)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h') (by linarith : 0 ≤ y + x i),
      mul_nonneg (by linarith : 0 ≤ R) hη]

theorem w347074 (p : v297605) (hp : ‖p‖ ≤ 1) : ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    ∑ j, l j • (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → v297605) j = p + !₂[0, 3] := by
  have hc : ∀ i, |p i| ≤ 1 := fun i =>
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le p i).trans hp)
  obtain ⟨h0, w918091⟩ := abs_le.1 (hc 0)
  obtain ⟨h1, w860464⟩ := abs_le.1 (hc 1)
  refine ⟨![(5 - p 1 - p 0) / 16, (5 - p 1 + p 0) / 16, (p 1 + 3) / 8], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

end w357961.w209440
