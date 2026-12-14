import P.M76082

noncomputable section
namespace w439130.v648205.w540248
open MvPolynomial w439130.v648205.w626428 w439130.v648205.w519749 w782721
open scoped Polynomial

namespace w215422

theorem w109397 (w415848 : w576023) (T : ℕ → ℕ → ℤ × ℤ) (r₁ r₂ r₃ r₄ : ℚ)
    (hT : ∀ x y : ℕ, r₁ * ((T x y).1 : ℚ) + r₂ * ((T x y).2 : ℚ) = x ∧
      r₃ * ((T x y).1 : ℚ) + r₄ * ((T x y).2 : ℚ) = y)
    (L : Finset (ℚ[X] × ℚ[X])) : ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
      (l.1.eval r, l.2.eval r) ≠ (((T x y).1 : ℚ), ((T x y).2 : ℚ)) := by
  classical
  obtain ⟨x, y, hxy⟩ := w415848 (L.image fun l =>
    (Polynomial.C r₁ * l.1 + Polynomial.C r₂ * l.2, Polynomial.C r₃ * l.1 + Polynomial.C r₄ * l.2))
  refine ⟨x, y, fun l hl r h => hxy _ (Finset.mem_image_of_mem _ hl) r ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [h1, h2]
  exact Prod.ext (hT x y).1 (hT x y).2

theorem w642851 {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ w165602 α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

def w623496 (p : w558414) (k x y : ℕ) : ℤ × ℤ := w029842 p ((x : ℤ) + k * y, (y : ℤ))

theorem w296665 {p : w558414} {k : ℕ} (hk : 1 ≤ (k : ℝ) * p.α) (x y : ℕ) :
    (((w623496 p k x y).1 : ℚ), ((w623496 p k x y).2 : ℚ)) ∈ p.set :=
  w220955 (w642851 p.pos hk x y)

theorem w461664 (p : w558414) (k x y : ℕ) :
    ((p.a : ℚ) - k * p.c) * ((w623496 p k x y).1 : ℚ) + ((p.b : ℚ) - k * p.d) * ((w623496 p k x y).2 : ℚ) = x ∧
      (p.c : ℚ) * ((w623496 p k x y).1 : ℚ) + p.d * ((w623496 p k x y).2 : ℚ) = y := by
  obtain ⟨h1, h2⟩ := w827616 p ((x : ℤ) + k * y, (y : ℤ))
  dsimp only at h1 h2
  have e1 : (p.a : ℚ) * ((w623496 p k x y).1 : ℚ) + p.b * ((w623496 p k x y).2 : ℚ) = x + k * y := by
    simp only [w623496]
    exact_mod_cast h1
  have e2 : (p.c : ℚ) * ((w623496 p k x y).1 : ℚ) + p.d * ((w623496 p k x y).2 : ℚ) = y := by
    simp only [w623496]
    exact_mod_cast h2
  exact ⟨by linear_combination e1 - (k : ℚ) * e2, e2⟩

theorem w223428 {f : w260135} (h : f.totalDegree ≤ 1) :
    ∃ c₀ c₁ c₂ : ℚ, ∀ z : ℤ × ℤ, val f z = c₀ + c₁ * z.1 + c₂ * z.2 := by
  refine ⟨∑ d ∈ f.support, f.coeff d * (1 - (d 0 : ℚ) - (d 1 : ℚ)),
    ∑ d ∈ f.support, f.coeff d * (d 0 : ℚ), ∑ d ∈ f.support, f.coeff d * (d 1 : ℚ), fun z => ?_⟩
  rw [val, ev, eval_eq', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hs := (le_totalDegree hd).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hs
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc : d 0 = 0 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 0 ∨ d 0 = 0 ∧ d 1 = 1 := by omega
  rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> push_cast <;> ring

theorem w701961 (c₁ c₂ : ℚ) : ∃ u : ℤ × ℤ, u ≠ 0 ∧ c₁ * u.1 + c₂ * u.2 = 0 := by
  by_cases h2 : c₂ = 0
  · exact ⟨(0, 1), by simp, by simp [h2]⟩
  refine ⟨(c₂.num * c₁.den, -(c₁.num * c₂.den)), fun h => ?_, ?_⟩
  · have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    rcases mul_eq_zero.1 h1 with h' | h'
    · exact h2 (Rat.num_eq_zero.1 h')
    · exact c₁.den_nz (by exact_mod_cast h')
  · push_cast
    rw [← Rat.mul_den_eq_num c₁, ← Rat.mul_den_eq_num c₂]
    ring

theorem w696381 {α : ℝ} (hα : 0 < α) (m : ℤ × ℤ) : ∃ W : ℤ × ℤ,
    ((W.1 : ℚ), (W.2 : ℚ)) ∈ w165602 α ∧ ((((W.1 + m.1 : ℤ) : ℚ)), (((W.2 + m.2 : ℤ) : ℚ))) ∈ w165602 α := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * |(m.2 : ℝ)|) / α + |(m.1 : ℝ)|)
  have hN' : 2 * |(m.2 : ℝ)| + α * |(m.1 : ℝ)| ≤ α * N := by
    have := mul_le_mul_of_nonneg_left hN hα.le
    rwa [mul_add, mul_div_cancel₀ _ hα.ne'] at this
  have a1 := abs_nonneg (m.2 : ℝ)
  have a2 := le_abs_self (m.2 : ℝ)
  have a3 := neg_abs_le (m.2 : ℝ)
  have w560602 := neg_abs_le (m.1 : ℝ)
  have w531508 := abs_nonneg (m.1 : ℝ)
  refine ⟨((N : ℤ), |m.2|), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast
  · exact abs_nonneg _
  · nlinarith [mul_nonneg hα.le w531508]
  · have := neg_abs_le (m.2 : ℚ)
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left w560602 hα.le]

theorem w433671 {f : w260135} {S : Set (ℚ × ℚ)} (hP : w406773 f S) (p : w558414)
    (hp : p.set ⊆ S) : 2 ≤ f.totalDegree := by
  by_contra hlt
  obtain ⟨c₀, c₁, c₂, hf⟩ := w223428 (by omega : f.totalDegree ≤ 1)
  obtain ⟨u, hu0, hu⟩ := w701961 c₁ c₂
  obtain ⟨W, hW, hW'⟩ := w696381 p.pos (p.a * u.1 + p.b * u.2, p.c * u.1 + p.d * u.2)
  have hz : (((w029842 p W).1 : ℚ), ((w029842 p W).2 : ℚ)) ∈ S := hp (w220955 hW)
  have hz' : (((w029842 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).1 : ℚ),
      ((w029842 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).2 : ℚ)) ∈ S :=
    hp (w220955 (w := (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) hW')
  have e : w029842 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2)) =
      ((w029842 p W).1 + u.1, (w029842 p W).2 + u.2) :=
    Prod.ext (by simp only [w029842]; linear_combination u.1 * w256461 p)
      (by simp only [w029842]; linear_combination u.2 * w256461 p)
  have h1 : val f (w029842 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) =
      val f (w029842 p W) := by
    rw [e, hf, hf]
    push_cast
    linear_combination hu
  have w573381 := hP.injOn hz' hz h1
  rw [e] at w573381
  have a := congrArg Prod.fst w573381
  have b := congrArg Prod.snd w573381
  dsimp only at a b
  exact hu0 (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))

end w215422

open w215422 in
theorem w476483 : w781260 := by
  intro w415848 hSp w316529 f S hS hP
  obtain ⟨P, w713276, w572634⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P w713276
  have hp : p.set ⊆ S := fun z hz => (w572634 z).2 ⟨p, hpP, hz⟩
  have h2 := w433671 hP p hp
  by_contra hne2
  have h3 : 3 ≤ f.totalDegree := by omega
  obtain ⟨L, n₀, hL⟩ := w316529 f S hS hP (hSp f S hS hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have w593438 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have hTS : ∀ x y, (((w623496 p k x y).1 : ℚ), ((w623496 p k x y).2 : ℚ)) ∈ S :=
    fun x y => hp (w296665 w593438 x y)
  choose g w044020 w247319 using fun m : ℕ => hP.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := w109397 w415848 (w623496 p k) _ _ _ _ (w461664 p k)
    (L ∪ (Finset.range n₀).image fun m => (Polynomial.C ((g m).1 : ℚ), Polynomial.C ((g m).2 : ℚ)))
  obtain ⟨n, hn⟩ := hP.mapsTo (hTS x y)
  by_cases hlt : n < n₀
  · have hg : g n = w623496 p k x y := hP.injOn (w044020 n) (hTS x y) (by rw [w247319 n, hn])
    exact hxy _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0
      (by simp [hg])
  · obtain ⟨l, hl, z, hz, w107972, w475613⟩ := hL n (not_lt.1 hlt)
    have w042980 : z = w623496 p k x y := hP.injOn hz (hTS x y) (by rw [w107972, hn])
    exact hxy l (Finset.mem_union_left _ hl) n (by rw [← w042980]; exact w475613)

end w439130.v648205.w540248
