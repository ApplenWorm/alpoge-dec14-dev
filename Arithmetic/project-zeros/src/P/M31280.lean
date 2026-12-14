module

public import P.M65761
public import P.M09036
public import P.M56326
public import P.M69489
public import P.M18843
public import P.M87397
public import P.M07387
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w732280 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q), E.w323743 m a q → w369767 X →
      E.S.w907786 (E.S.v885041 (E.A • E.ℛ.w293067 a q X)) = 0 ∧ dist (E.S.v885041 (E.A • E.ℛ.w293067 a q X)) v887503.o ≤ E.A * E.Z ^ 2 := by
  obtain ⟨c, hc⟩ := w776504 (L := L)
  refine ⟨c, fun E hE m q _ a X w604799 hX => ⟨(E.S.v485645.w453492 (E.A • E.ℛ.w293067 a q X) 0).2.1, ?_⟩⟩
  have h1 := hc E hE m q a X w604799 hX
  have w512847 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have h0 := w603083 (E.ℛ.w293067 a q X)
  have hn : w225675 (E.ℛ.w293067 a q X) ≤ E.Z := by nlinarith
  have hc' : w225675 (E.ℛ.w293067 a q X).w219048 ≤ w225675 (E.ℛ.w293067 a q X) := by
    have h2 := w560912.w643623 (by rw [w322504.w948958]; exact E.w.W.mass) (E.ℛ.w293067 a q X)
    have h3 := w603083 (E.ℛ.w293067 a q X).w219048
    nlinarith [sq_nonneg (E.ℛ.w293067 a q X).v463997]
  calc dist (E.S.v885041 (E.A • E.ℛ.w293067 a q X)) v887503.o = w225675 (E.A • E.ℛ.w293067 a q X).w219048 :=
        E.S.v485645.w128974 _
    _ = E.A * w225675 (E.ℛ.w293067 a q X).w219048 := by rw [w560912.w500733, w889675]
    _ ≤ E.A * E.Z := mul_le_mul_of_nonneg_left (hc'.trans hn) E.A.2
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) E.A.2

theorem w385952 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r₀ q : ℕ) [NeZero q] (g : w263970 L) (X : w131897 → w778835 E.w.D q) (n : E.S.X), 1 ≤ m → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, g τ j ≤ m) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, g x.1 x.2 ≠ 0 → g y.1 y.2 ≠ 0 → E.w889942 x = E.w889942 y → x = y) →
      (∀ V, E.w454603 g V ≤ r₀) → E.w323743 m (E.v500975 g) q → E.v886155 m r₀ q → w369767 X → E.S.w907786 n = 0 →
      dist n v887503.o ≤ E.A * E.Z ^ 2 →
      ∑ τ, ∑ j ∈ Finset.range E.w646443, E.S.b (E.ℛ.w293067 (E.v500975 (w637528 τ j (g τ j))) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 (E.v500975 g) q X) n := by
  intro k
  obtain ⟨c, hc⟩ := w825291 hH k
  refine ⟨c, fun E hE m r₀ q _ g X n hm hr hg huniq w730263 w604799 w910240 hX hvol hdist => ?_⟩
  classical
  have w931418 : ∀ f : w263970 L, E.w740982 (fun τ j k => if k < f τ j then 1 else 0) = E.v500975 f := by
    intro f
    funext τ k μ
    simp only [w541013.w740982, w541013.v500975]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have w579418 : ∀ f : w263970 L, (∀ τ, ∀ j < E.w646443, f τ j = 0) → E.S.b (E.ℛ.w293067 (E.v500975 f) q X) n = 0 := by
    intro f hf
    have e : E.v500975 f = 0 := by
      funext τ k μ
      simp only [w541013.v500975, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hf τ j (Finset.mem_range.1 hj)]
      simp
    rw [e, E.ℛ.zero]
    exact E.S.v485645.w384365 n
  set v : w556548 L := fun τ j k => if k < g τ j then 1 else 0 with w573381
  have w710571 : E.w740982 v = E.v500975 g := w931418 g
  have hu := hc E hE m r₀ q v g X n hm w604799.2.2.1 w604799.2.1 hr hg (by rw [w710571]; exact w604799.2.2.2.1)
    (fun τ j μ => by rw [w710571]) w730263 w604799.2.2.2.2 w910240 hX hvol hdist
  rw [w710571] at hu
  refine le_trans (sub_le_sub_right ?_ _) hu
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := E.w889942) (t := E.v908082)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_le_sum fun V _ => ?_
  set w769639 : w263970 L := fun τ j => if E.w889942 (τ, j) = V then g τ j else 0 with hgV
  have hres : E.w336639 v V = fun τ j k => if k < w769639 τ j then 1 else 0 := by
    funext τ j k
    simp only [w541013.w336639, w573381, hgV]
    by_cases hV : E.w889942 (τ, j) = V
    · rw [if_pos hV, if_pos hV]
    · rw [if_neg hV, if_neg hV, if_neg (Nat.not_lt_zero k)]
  rw [hres, w931418]
  by_cases hex : ∃ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = V), g x.1 x.2 ≠ 0
  · obtain ⟨x₀, hx₀, w553681⟩ := hex
    have w342418 : E.w889942 x₀ = V := (Finset.mem_filter.1 hx₀).2
    have w313712 : w769639 = w637528 x₀.1 x₀.2 (g x₀.1 x₀.2) := by
      funext τ j
      simp only [hgV, w637528]
      by_cases w918447 : (τ, j) = x₀
      · subst w918447
        simp [w342418]
      · have hn : ¬ (τ = x₀.1 ∧ j = x₀.2) := fun h => w918447 (Prod.ext h.1 h.2)
        rw [if_neg hn]
        split_ifs with hV
        · by_contra w713276
          exact w918447 (huniq (τ, j) x₀ w713276 w553681 (hV.trans w342418.symm))
        · rfl
    rw [Finset.sum_eq_single x₀, w313712]
    · intro x hx w713276
      have hgx : g x.1 x.2 = 0 := by
        by_contra h
        exact w713276 (huniq x x₀ h w553681 ((Finset.mem_filter.1 hx).2.trans w342418.symm))
      rw [hgx]
      exact w579418 _ fun τ j _ => by simp [w637528]
    · intro h
      exact absurd hx₀ h
  · push_neg at hex
    rw [w579418 w769639 ?_]
    · refine Finset.sum_nonpos fun x hx => ?_
      rw [hex x hx]
      exact (w579418 _ fun τ j _ => by simp [w637528]).le
    · intro τ j hj
      simp only [hgV]
      split_ifs with hV
      · exact hex (τ, j) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, hV⟩)
      · rfl

end w920300.w541013

end
