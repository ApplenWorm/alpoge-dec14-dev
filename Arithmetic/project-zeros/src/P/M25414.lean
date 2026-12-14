module

public import P.M44821
public import P.M28386
public import P.M30520
public import P.M52372
public import P.M75220

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace v232698

theorem v815277 (U : v232698 h p ℓ A ρ o) (hρ : 1 ≤ ρ) {γ : ℝ}
    (hγ : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ w038703 h.toExt ℓ o → ∀ z w : h.W.M.F, v721114 h.toExt ρ z →
      v721114 h.toExt ρ w → w355524 h.toExt {y} {z, w} → ∀ o' : ℝ, 0 ≤ o' → w682062 h.toExt ρ o' w →
        w530770 (U.s.v963957.v040221 (y ⊞₂ z)) (U.s.v963957.v040221 w) ≤ w530770 (U.s.v963957.v040221 z) (U.s.v963957.v040221 w) + γ + 3 * ρ * o' := by
  intro y u w003997 z w hz hw hap o' ho' w840286
  have w104622 := w003997
  obtain ⟨w049452, -, i, g, w696842, -⟩ := w104622
  have hy0 : y.v463997 = 0 := w049452
  have hyg : dist y (g • (ℓ i).1) ≤ o := w696842
  have hθ : 0 < U.θ := U.w890118
  have hmM : v296260 (h.W.M.Sub Unit) = 1 := U.s.v963957.v485645.w136977
  have hΛ : U.s.v749107 ∈ (v640539.w435195 (h.w683382 p)).w003193 (w094200 h.toExt U.r') U.s.v749107 2 := by
    simp [w907395.w003193]
  have he : 0 ≤ U.e := by
    have := U.w050415.w152924 _ hΛ _ (U.mem i).1
    simpa only [w907395.w464261, sub_self] using this
  have hε : 0 ≤ U.ε := (abs_nonneg _).trans (U.w050415.w369029 _ hΛ _ (U.mem i).2.2.2)
  have hr : 0 ≤ U.r := (w603083 _).trans (U.w439389.1 _ (U.mem i).1).2
  have hκ := U.w963999
  have ht : (0 : ℝ) < U.t := by exact_mod_cast U.w162176
  have hpos : 0 < ρ + U.θ := by linarith
  have w713276 : ρ + U.θ ≠ 0 := hpos.ne'
  set B : ℝ := (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) with hB
  have hB0 : 0 ≤ B := by
    have t1 : 0 ≤ (ρ + U.θ + U.r) ^ 2 / (2 * U.t) := by positivity
    have w823203 : 0 ≤ 5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by linarith) _)
    have w874698 : 0 ≤ (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [hB]; linarith
  have w004267 : 0 ≤ 9 * U.θ * (ρ + U.θ + 1) := mul_nonneg (mul_nonneg (by norm_num) hθ.le) (by linarith)
  set c : ℝ := B + 9 * U.θ * (ρ + U.θ + 1) with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  try rw [← hB] at hγ
  clear_value c B
  have hny : w225675 y ≤ ρ + U.θ := by
    have h1 : w225675 y ≤ dist y (g • (ℓ i).1) + w225675 (g • (ℓ i).1) := by unfold w225675; exact dist_triangle _ _ _
    have h2 : w225675 (g • (ℓ i).1) = w225675 (ℓ i).1 := w920300.w379801.w052195.w960837 (h := h.toExt) g _
    have h3 : w225675 (ℓ i).1 ≤ dist (ℓ i).1 (U.w336998 i).1 + w225675 (U.w336998 i).1 := by
      unfold w225675; exact dist_triangle _ _ _
    have h4 := (U.w305471 i).1
    have h5 := (U.norm_le i).1
    rw [dist_comm] at h4
    linarith
  set t : ℝ≥0 := ⟨ρ / (ρ + U.θ), div_nonneg (by linarith) hpos.le⟩ with w709570
  set s : ℝ≥0 := ⟨U.θ / (ρ + U.θ), div_nonneg hθ.le hpos.le⟩ with w039754
  have w082701 : t + s = 1 := by
    apply NNReal.eq
    show ρ / (ρ + U.θ) + U.θ / (ρ + U.θ) = (1 : ℝ)
    rw [← add_div, div_self w713276]
  set y' : h.W.M.F := t • y with hy'
  have w315725 : y' ⊞₂ s • y = y := by rw [hy', w224828, w082701, one_smul]
  have hdy : dist y y' ≤ U.θ := by
    have e := w809199 y' (s • y)
    rw [w315725, w889675] at e
    rw [dist_comm, e]
    show U.θ / (ρ + U.θ) * w225675 y ≤ U.θ
    calc U.θ / (ρ + U.θ) * w225675 y ≤ U.θ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg hθ.le hpos.le)
      _ = U.θ := by field_simp
  have w166715 : w225675 y' ≤ ρ := by
    rw [hy', w889675]
    show ρ / (ρ + U.θ) * w225675 y ≤ ρ
    calc ρ / (ρ + U.θ) * w225675 y ≤ ρ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg (by linarith) hpos.le)
      _ = ρ := by field_simp
  set A' : ℝ≥0 := ρ.toNNReal with hA'
  have hA : (A' : ℝ) = ρ := Real.coe_toNNReal _ (by linarith)
  set w821038 : h.W.M.F := w.v311397 A' with w008933
  have hwb : w560912.v804745 w821038 ρ := by have := w560912.w750666 w A'; rwa [hA] at this
  obtain ⟨z', w382807, w888151⟩ := w840286
  have w959680 : dist w w821038 ≤ o' := (w851739 A' w z' (by rwa [hA])).trans w888151
  have w304933 : w225675 w821038 ≤ ρ := hwb.w847700 (by linarith) hmM.le
  have w850081 : (y ⊞₂ z).v463997 = z.v463997 := by rw [w560912.w115079, hy0, hz.1, zero_add]
  have w764827 := w706345.w776518 U.s.v963957 (x := y ⊞₂ z) (z := z) (w := w821038) (by linarith) hwb w850081 hc0
    (fun a => by
      have e : w821038.step a = if a ≤ -(A' : ℝ) then ⊤ else if a ≤ (A' : ℝ) then w.step a else ⊥ := rfl
      rw [e]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (w706345.v791119 U hρ (le_of_eq (by rw [hc, hB])) y u w003997 z w hz hap a))
      · exact Or.inr (Or.inl rfl))
  have w753319 : ∀ x, w225675 (U.s.v963957.v040221 x) = w225675 x := fun x => (U.s.v963957.res.w194888 x).2
  have w148876 : ∀ x x', dist (U.s.v963957.v040221 x) (U.s.v963957.v040221 x') ≤ dist x x' :=
    fun x x' => U.s.v963957.res.w429674 x x'
  have w110546 : dist (U.s.v963957.v040221 (y ⊞₂ z)) (U.s.v963957.v040221 (y' ⊞₂ z)) ≤ U.θ := by
    refine (w148876 _ _).trans ((w933315 _ _ _ _).trans ?_)
    rw [dist_self, add_zero]; exact hdy
  have w163277 : dist (U.s.v963957.v040221 w) (U.s.v963957.v040221 w821038) ≤ o' := (w148876 _ _).trans w959680
  have w453462 : w225675 (y' ⊞₂ z) ≤ 2 * ρ := by
    have hb : w225675 (y' ⊞₂ z) ≤ w225675 y' + w225675 z := by
      have := w933315 y' z 0 0
      rwa [w360789] at this
    linarith [hz.2]
  have l1 := w883580.w000746 (U.s.v963957.v040221 (y ⊞₂ z)) (U.s.v963957.v040221 (y' ⊞₂ z)) (U.s.v963957.v040221 w)
  have w079641 := w883580.w000746 (U.s.v963957.v040221 w) (U.s.v963957.v040221 w821038) (U.s.v963957.v040221 (y' ⊞₂ z))
  have w166225 := w883580.w000746 (U.s.v963957.v040221 (y' ⊞₂ z)) (U.s.v963957.v040221 (y ⊞₂ z)) (U.s.v963957.v040221 w821038)
  have w924829 := w883580.w000746 (U.s.v963957.v040221 w821038) (U.s.v963957.v040221 w) (U.s.v963957.v040221 z)
  rw [w753319] at l1 w079641 w166225 w924829
  rw [w044525 (U.s.v963957.v040221 w) (U.s.v963957.v040221 (y' ⊞₂ z)),
    w044525 (U.s.v963957.v040221 w821038) (U.s.v963957.v040221 (y' ⊞₂ z))] at w079641
  rw [w044525 (U.s.v963957.v040221 w821038) (U.s.v963957.v040221 z), w044525 (U.s.v963957.v040221 w) (U.s.v963957.v040221 z)] at w924829
  have p1 : dist (U.s.v963957.v040221 (y ⊞₂ z)) (U.s.v963957.v040221 (y' ⊞₂ z)) * w225675 w ≤ U.θ * ρ :=
    mul_le_mul w110546 hw.2 (w603083 _) hθ.le
  have p2 : dist (U.s.v963957.v040221 w) (U.s.v963957.v040221 w821038) * w225675 (y' ⊞₂ z) ≤ o' * (2 * ρ) :=
    mul_le_mul w163277 w453462 (w603083 _) ho'
  have w042049 : dist (U.s.v963957.v040221 (y' ⊞₂ z)) (U.s.v963957.v040221 (y ⊞₂ z)) * w225675 w821038 ≤ U.θ * ρ := by
    rw [dist_comm]; exact mul_le_mul w110546 w304933 (w603083 _) hθ.le
  have w682313 : dist (U.s.v963957.v040221 w821038) (U.s.v963957.v040221 w) * w225675 z ≤ o' * ρ := by
    rw [dist_comm]; exact mul_le_mul w163277 hz.2 (w603083 _) ho'
  have w002545 : U.θ * ρ ≤ ρ * U.θ * (ρ + U.θ + 1) := by nlinarith
  have hγ' : 2 * ρ * c + 2 * (U.θ * ρ) ≤ γ := by
    have : 2 * ρ * c = 2 * ρ * (B + 10 * U.θ * (ρ + U.θ + 1)) - 2 * (ρ * U.θ * (ρ + U.θ + 1)) := by
      rw [hc]; ring
    linarith only [this, hγ, w002545]
  linarith only [l1, w079641, w166225, w924829, p1, p2, w042049, w682313, w764827, hγ']

end v232698

end w920300.w196431
