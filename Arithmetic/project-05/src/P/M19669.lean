module
public import P.M07681
public import P.M11042
public import P.M59413
public import P.M83746

@[expose] public section

noncomputable section
namespace w439130.v875870
open w351061 NumberField Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w564828
open w439130.v875870.w182755

namespace w182755

theorem w221808 {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F] (z : v294081 K F) (c : ℚ)
    (hc : (c : K) ∈ z.A) : z.val (c : K) = (c : F) := by
  have hden : ((c.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hnum : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have key : z.val (c : K) * (c.den : F) = (c.num : F) := by
    have h1 : (c : K) * (c.den : K) = (c.num : K) := by
      rw [← Rat.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_mul, Rat.mul_den_eq_num]
    have h2 : z.val ((c.den : ℕ) : K) = (c.den : F) := by
      rw [w439130.w056610.w637777.w557432 z hden]
      exact map_natCast z.φ c.den
    have h3 : z.val ((c.num : ℤ) : K) = (c.num : F) := by
      rw [w439130.w056610.w637777.w557432 z hnum]
      exact map_intCast z.φ c.num
    rw [← h2, ← w439130.w056610.w637777.v939105 z hc hden, h1, h3]
  have hd : (c.den : F) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  rw [eq_div_of_mul_eq hd key]
  exact_mod_cast (Rat.num_div_den c)

theorem w268106 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {M M' : ℝ} (h : M ≤ M') :
    w542240 v M ≤ w542240 v M' := by
  unfold w542240
  split_ifs <;> first | exact le_rfl | exact h

end w182755

theorem w731884 : w182755 := by
  intro _ G G' w922230 w080602 w778637 E g α β _ _ a b ha hb hO F _ _ z w hz hw
  have hG := w922230.1
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    (w439130.w056610.w637777.w496146 hG hi g).trans (w922230.2 g)
  set c : ℚ := v563462 g w with w215133
  have hc0 : c ≠ 0 := by
    rcases w248539 g w with h | h <;> rw [w215133, h] <;> positivity
  obtain ⟨w887369, w579075⟩ := w217800 hG w080602.1 E g a ha c (w248539 g w)
  have hg₁ : g ≤ G^[4] g := w439130.w056610.w637777.w496146 hG (Nat.zero_le 4) g
  have hb₁ : E.w889322 (G^[4] g) b := w590140 E hg₁ hb
  have h5 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hz₁ : w845992 (G (G^[4] g)) E.y z := w961805 (h5 ▸ hle 5 (by norm_num)) hz
  have w942640 : (c : E.K) ∈ z.A := hz _ (w968506 (hle 4 (by norm_num)) w579075)
  have w370378 : ∀ i, a i ∈ z.A := fun i => hz _ (w968506 ((hle 0 (by norm_num)).trans' le_rfl) (ha.2.2 i))
  have w740289 : ∀ i, w775983 w (z.val (a i * c)) ≤ 1 := by
    intro i
    rw [w439130.w056610.w637777.v939105 z (w370378 i) w942640, w221808 z c w942640]
    exact w440355 w g _ (hw i)
  obtain ⟨N, hN, w595136, k, hk⟩ := w778637 E (G^[4] g) α β (fun i => a i * c) b w887369 hb₁
    (fun O w005080 ha' => w976990 a b c hc0 hO O w005080 ha') F z (w775983 w) hz₁
    w740289
  have hM : G (G^[4] g) ≤ G' g := h5 ▸ hle 5 (by norm_num)
  refine ⟨k, w737425 w w595136 (hN.trans hM) _ (hk.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (w268106 _ (by exact_mod_cast hM)) (AbsoluteValue.nonneg _ _)

end w439130.v875870
