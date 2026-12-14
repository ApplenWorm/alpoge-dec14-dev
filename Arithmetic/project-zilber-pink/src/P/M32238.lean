module

public import P.M45441
public import P.M78089
public import P.M88122

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace w357961
open w903466 v767560
namespace w010284

section Lattice
variable {L : Type} [w694147 L] {δ : ℝ}

def w221172 (hδ : 0 < δ) (w : w560912 L) : w560912 L := ((1 / 2 : ℝ≥0) • w).v189190 δ 0 hδ
def w660242 (hδ : 0 < δ) (w : w560912 L) : w560912 L :=
  (((1 / 2 : ℝ≥0) • w).v933416 (δ / 2)).v189190 δ 0 hδ

theorem w254453 (hδ : 0 < δ) (w : w560912 L) (a : ℝ) :
    (w221172 hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [w221172, w560912.w722726, w560912.w927538 (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem w754424 (hδ : 0 < δ) (w : w560912 L) (a : ℝ) :
    (w660242 hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [w660242, w560912.w722726, w560912.w328518, w560912.w927538 (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem w515860 (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
theorem w860348 (hδ : 0 < δ) {r : ℕ} {w y : w560912 L} (hw : w510657 w δ (r * δ + r * δ))
    {j : ℤ} (h₀ : 0 ≤ j) (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) :
    w510657 y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy, hy, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hy, neg_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_neg, Int.floor_natCast]
    refine top_le_iff.1 (hw.2.1.ge.trans (w.anti ?_))
    push_cast
    nlinarith
  · rw [hy]
    have hc : (r : ℤ) + 1 ≤ ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have hc' : (r : ℝ) + 1 ≤ (⌈a / δ⌉ : ℝ) := by exact_mod_cast hc
    refine hw.2.2 _ ?_
    push_cast
    nlinarith
theorem w186328 (hδ : 0 < δ) {r : ℕ} {w : w560912 L} (hw : w510657 w δ (r * δ + r * δ)) :
    w510657 (w221172 hδ w) δ (r * δ) :=
  w860348 hδ hw (j := 0) le_rfl zero_le_one fun a => by rw [w254453, sub_zero]
theorem w131268 (hδ : 0 < δ) {r : ℕ} {w : w560912 L} (hw : w510657 w δ (r * δ + r * δ)) :
    w510657 (w660242 hδ w) δ (r * δ) :=
  w860348 hδ hw (j := 1) zero_le_one le_rfl (w754424 hδ w)
theorem w007315 (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ℤ => Even i) f]
  congr 1
  · refine Finset.sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
  · refine Finset.sum_nbij' (2 * · - 1) ((· + 1) / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
theorem w969894 (hδ : 0 < δ) {r : ℕ} {w : w560912 L} (hw : w510657 w δ (r * δ + r * δ))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((w221172 hδ w).step a)) + ∫ a, χ ((w660242 hδ w).step a) = ∫ a, χ (w.step a) := by
  have e := w007315 (fun i : ℤ => χ (w.step (i * δ))) r
  rw [(w186328 hδ hw).w266065 hδ χ h₀ h₁ le_rfl,
    (w131268 hδ hw).w266065 hδ χ h₀ h₁ le_rfl,
    hw.w266065 hδ χ h₀ h₁ (r := 2 * r) (le_of_eq (by push_cast; ring)), ← e, mul_add]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [w254453, w515860 hδ]
  · rw [w754424, w515860 hδ]
theorem w963178 (y z : w560912 L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul]
  norm_num
variable (hm : v296260 L = 1)
include hm

theorem w157326 (hδ : 0 < δ) (x : w560912 L) : w225675 (x.v189190 δ 0 hδ).w219048 ≤ w225675 x.w219048 + δ := by
  have h₁ := w560912.w473092 hm (x.v189190 δ 0 hδ) x
  have h₂ := w560912.w756577 hδ x (θ := 0)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at h₂
  have h₃ := dist_triangle (x.v189190 δ 0 hδ).w219048 x.w219048 0
  simp only [w225675]
  linarith
theorem w275908 {y : w560912 L} {R : ℝ} (hR : 0 ≤ R) (hy : w510657 y δ R) : w225675 y.w219048 ≤ R :=
  (w560912.w257955 hm y).trans <| (sq_le_sq₀ (w603083 y) hR).1 <| by
    simpa [hm] using w560912.w757145 hy.2.1 hy.2.2
theorem w767340 {y z u : w560912 L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : w510657 y δ R) (hz : w510657 z δ R) (hu : w225675 u.w219048 ≤ w225675 (mid y z).w219048 + δ) :
    w225675 u.w219048 ^ 2 ≤ (w225675 y.w219048 ^ 2 + w225675 z.w219048 ^ 2) / 2 - dist y.w219048 z.w219048 ^ 2 / 4 + 3 * R * δ := by
  have hc := w560912.w695728 hm y z
  have ny := w275908 hm (hδ.le.trans hR) hy
  have nz := w275908 hm (hδ.le.trans hR) hz
  have u₀ := w603083 u.w219048
  have w566685 : w225675 (mid y z).w219048 ≤ R := (sq_le_sq₀ (w603083 _) (hδ.le.trans hR)).1 (by
    nlinarith [sq_nonneg (dist y.w219048 z.w219048), w603083 y.w219048, w603083 z.w219048])
  nlinarith [mul_le_mul hu hu u₀ (u₀.trans hu), mul_le_mul_of_nonneg_right w566685 hδ.le,
    mul_le_mul_of_nonneg_right hR hδ.le]
theorem w760347 (hδ : 0 < δ) (y z : w560912 L) :
    w225675 (w221172 hδ (y ⊞₂ z)).w219048 ≤ w225675 (mid y z).w219048 + δ := by
  rw [w221172, w963178]
  exact w157326 hm hδ _
theorem w987455 (hδ : 0 < δ) (y z : w560912 L) :
    w225675 (w660242 hδ (y ⊞₂ z)).w219048 ≤ w225675 (mid y z).w219048 + δ := by
  rw [w660242, w963178]
  simpa only [w560912.w859308 hm] using w157326 hm hδ ((mid y z).v933416 (δ / 2))
end Lattice

variable {A : v746865} (d : v622112 A) (ν : A.v001272)

def w566519 (A : v746865) (δ R : ℝ) : Set A.M.F := {y | A.w152852 y ∧ w510657 y δ R}

def v034202 (Λ : ℝ) (y : A.M.F) : ℝ := -d.w664959 ν y - Λ / 2 * w225675 y.w219048 ^ 2

theorem w136977 (A : v746865) : v296260 (A.M.Sub Unit) = 1 := A.mass
theorem w421020 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (w665339 : A.w152852 w) : A.w152852 (w221172 hδ w) :=
  (w665339.smul _).v189190 0 hδ
theorem w922926 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (w665339 : A.w152852 w) : A.w152852 (w660242 hδ w) :=
  ((w665339.smul _).v933416 _).v189190 0 hδ
theorem w912111 {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (w665339 : A.w152852 w)
    (hw : w510657 w δ (r * δ + r * δ)) :
    d.w664959 ν (w221172 hδ w) + d.w664959 ν (w660242 hδ w) = d.w664959 ν w := by
  have h := w969894 hδ hw (d.w733565 ν) (d.w000748 ν) (d.w780555 ν)
  rw [d.w498278 ν (w421020 hδ w665339), d.w498278 ν (w922926 hδ w665339),
    d.w498278 ν w665339]
  linarith
theorem w840329 {C δ Λ : ℝ} (hC : d.w292158 C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ}
    (hr : δ ≤ r * δ) {y z : A.M.F} (hy : y ∈ w566519 A δ (r * δ)) (hz : z ∈ w566519 A δ (r * δ)) :
    ∃ u ∈ w566519 A δ (r * δ), (v034202 d ν Λ y + v034202 d ν Λ z) / 2 + Λ * dist y.w219048 z.w219048 ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ v034202 d ν Λ u := by
  obtain ⟨w971534, my⟩ := hy
  obtain ⟨w001209, w646542⟩ := hz
  have hm := w136977 A
  have w665339 := w971534.box w001209
  have w383109 := my.box hδ w646542
  have hb := d.w659418 ν hC hδ hr w971534 w001209 my w646542
  have hs := w912111 d ν hδ w665339 w383109
  have ne := mul_le_mul_of_nonneg_left
    (w767340 hm hδ hr my w646542 (w760347 hm hδ y z)) hΛ
  have no := mul_le_mul_of_nonneg_left
    (w767340 hm hδ hr my w646542 (w987455 hm hδ y z)) hΛ
  by_cases h : v034202 d ν Λ (w660242 hδ (y ⊞₂ z)) ≤ v034202 d ν Λ (w221172 hδ (y ⊞₂ z))
  · refine ⟨_, ⟨w421020 hδ w665339, w186328 hδ w383109⟩, ?_⟩
    simp only [v034202] at h ⊢
    linarith
  · refine ⟨_, ⟨w922926 hδ w665339, w131268 hδ w383109⟩, ?_⟩
    simp only [v034202] at h ⊢
    linarith
end w010284
end w357961
