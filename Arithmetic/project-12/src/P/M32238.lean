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
def w660242 (hδ : 0 < δ) (w : w560912 L) : w560912 L := (((1 / 2 : ℝ≥0) • w).v933416 (δ / 2)).v189190 δ 0 hδ

theorem w254453 (hδ : 0 < δ) (w : w560912 L) (a : ℝ) :
    (w221172 hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [w221172, w560912.w722726, w560912.w927538 (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem w754424 (hδ : 0 < δ) (w : w560912 L) (a : ℝ) :
    (w660242 hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [w660242, w560912.w722726, w560912.w328518, w560912.w927538 (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem w515860 (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]

theorem w860348 (hδ : 0 < δ) {r : ℕ} {w y : w560912 L} (hw : w510657 w δ (r * δ + r * δ)) {j : ℤ} (h₀ : 0 ≤ j)
    (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) : w510657 y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, w515860 hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r * δ) = ((-r : ℤ) : ℝ) * δ by push_cast; ring, w515860 hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt : (r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le : (r : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith

theorem w186328 (hδ : 0 < δ) {r : ℕ} {w : w560912 L} (hw : w510657 w δ (r * δ + r * δ)) :
    w510657 (w221172 hδ w) δ (r * δ) :=
  w860348 hδ hw le_rfl zero_le_one fun a => by rw [w254453, sub_zero]

theorem w131268 (hδ : 0 < δ) {r : ℕ} {w : w560912 L} (hw : w510657 w δ (r * δ + r * δ)) :
    w510657 (w660242 hδ w) δ (r * δ) :=
  w860348 hδ hw zero_le_one le_rfl (w754424 hδ w)

theorem w007315 (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2 * i - 1) (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega

theorem w969894 (hδ : 0 < δ) {r : ℕ} {w : w560912 L} (hw : w510657 w δ (r * δ + r * δ)) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((w221172 hδ w).step a)) + ∫ a, χ ((w660242 hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(w186328 hδ hw).w266065 hδ χ h₀ h₁ le_rfl, (w131268 hδ hw).w266065 hδ χ h₀ h₁ le_rfl,
    hw.w266065 hδ χ h₀ h₁ (r := 2 * r) (by push_cast; linarith), ← mul_add,
    ← w007315 (fun i => χ (w.step (i * δ))) r]
  simp only [w254453, w754424, w515860 hδ]

theorem w963178 (y z : w560912 L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hm : v296260 L = 1)
include hm

theorem w157326 (hδ : 0 < δ) (x : w560912 L) : w225675 (x.v189190 δ 0 hδ).w219048 ≤ w225675 x.w219048 + δ := by
  have w305471 := (w560912.w473092 hm _ _).trans (w560912.w756577 (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at w305471
  linarith [dist_triangle (x.v189190 δ 0 hδ).w219048 x.w219048 0, show w225675 x.w219048 = dist x.w219048 0 from rfl,
    show w225675 (x.v189190 δ 0 hδ).w219048 = dist (x.v189190 δ 0 hδ).w219048 0 from rfl]

theorem w275908 {y : w560912 L} {R : ℝ} (hR : 0 ≤ R) (hy : w510657 y δ R) : w225675 y.w219048 ≤ R := by
  have := w560912.w757145 hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (w560912.w257955 hm y).trans (abs_le_of_sq_le_sq' this hR).2

theorem w767340 {y z u : w560912 L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hy : w510657 y δ R) (hz : w510657 z δ R)
    (hu : w225675 u.w219048 ≤ w225675 (mid y z).w219048 + δ) :
    w225675 u.w219048 ^ 2 ≤ (w225675 y.w219048 ^ 2 + w225675 z.w219048 ^ 2) / 2 - dist y.w219048 z.w219048 ^ 2 / 4 + 3 * R * δ := by
  have w669257 : 0 ≤ R := hδ.le.trans hR
  have cn := w560912.w695728 hm y z
  have ry := pow_le_pow_left₀ (w603083 _) (w275908 hm w669257 hy) 2
  have w744206 := pow_le_pow_left₀ (w603083 _) (w275908 hm w669257 hz) 2
  have w517237 : w225675 (mid y z).w219048 ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.w219048 z.w219048)]) w669257).2
  have := pow_le_pow_left₀ (w603083 _) hu 2
  nlinarith

theorem w760347 (hδ : 0 < δ) (y z : w560912 L) : w225675 (w221172 hδ (y ⊞₂ z)).w219048 ≤ w225675 (mid y z).w219048 + δ := by
  rw [w221172, w963178]; exact w157326 hm hδ _

theorem w987455 (hδ : 0 < δ) (y z : w560912 L) : w225675 (w660242 hδ (y ⊞₂ z)).w219048 ≤ w225675 (mid y z).w219048 + δ := by
  rw [w660242, w963178, ← w560912.w859308 hm (mid y z) (δ / 2)]; exact w157326 hm hδ _
end Lattice

variable {A : v746865} (d : v622112 A) (ν : A.v001272)

def w566519 (A : v746865) (δ R : ℝ) : Set A.M.F := {y | A.w152852 y ∧ w510657 y δ R}

def v034202 (Λ : ℝ) (y : A.M.F) : ℝ := -d.w664959 ν y - Λ / 2 * w225675 y.w219048 ^ 2

theorem w136977 (A : v746865) : v296260 (A.M.Sub Unit) = 1 := A.mass

theorem w421020 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (w665339 : A.w152852 w) : A.w152852 (w221172 hδ w) :=
  (w665339.smul _).v189190 0 hδ

theorem w922926 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (w665339 : A.w152852 w) : A.w152852 (w660242 hδ w) :=
  ((w665339.smul _).v933416 _).v189190 0 hδ

theorem w912111 {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (w665339 : A.w152852 w) (hw : w510657 w δ (r * δ + r * δ)) :
    d.w664959 ν (w221172 hδ w) + d.w664959 ν (w660242 hδ w) = d.w664959 ν w := by
  rw [d.w498278 ν w665339, d.w498278 ν (w421020 hδ w665339), d.w498278 ν (w922926 hδ w665339),
    ← w969894 hδ hw (d.w733565 ν) (d.w000748 ν) (d.w780555 ν), neg_add]

theorem w840329 {C δ Λ : ℝ} (hC : d.w292158 C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ} (hr : δ ≤ r * δ)
    {y z : A.M.F} (hy : y ∈ w566519 A δ (r * δ)) (hz : z ∈ w566519 A δ (r * δ)) :
    ∃ u ∈ w566519 A δ (r * δ), (v034202 d ν Λ y + v034202 d ν Λ z) / 2 + Λ * dist y.w219048 z.w219048 ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ v034202 d ν Λ u := by
  have w665339 := hy.1.box hz.1
  have hw := w510657.box hδ hy.2 hz.2
  have box := d.w659418 ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have w124642 := w912111 d ν hδ w665339 hw
  have even := mul_le_mul_of_nonneg_left
    (w767340 (w136977 A) hδ hr hy.2 hz.2 (w760347 (w136977 A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (w767340 (w136977 A) hδ hr hy.2 hz.2 (w987455 (w136977 A) hδ y z)) hΛ
  rcases le_total (d.w664959 ν (w221172 hδ (y ⊞₂ z))) (d.w664959 ν (w660242 hδ (y ⊞₂ z))) with le | le
  · refine ⟨_, ⟨w421020 hδ w665339, w186328 hδ hw⟩, ?_⟩
    simp only [v034202]
    linarith
  · refine ⟨_, ⟨w922926 hδ w665339, w131268 hδ hw⟩, ?_⟩
    simp only [v034202]
    linarith

end w010284
end w357961
