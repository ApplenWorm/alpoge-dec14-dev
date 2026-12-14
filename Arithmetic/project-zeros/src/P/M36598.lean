module

public import P.M44821
public import P.M66723
public import P.M35548
public import P.M52372
public import P.M21962
public import P.M75220
public import P.M93060
public import P.M56492
public import P.M27479

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace v232698

theorem w775305 (U : v232698 h p ℓ A ρ o) {γ : ℝ} (hγ : 2 * ρ * (U.e + 2 * U.θ) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ w038703 h.toExt ℓ o → ∀ z : h.W.M.F, v721114 h.toExt ρ z →
      w355524 h.toExt {y} {z} → ∀ o' : ℝ, 0 ≤ o' → w682062 h.toExt ρ o' z →
        w530770 (U.s.v963957.v040221 y) (U.s.v963957.v040221 z) ≤ γ + ρ * o' := by
  intro y u w003997 z hz hap o' ho' w840286
  simp only [w038703, Set.mem_setOf_eq] at w003997
  obtain ⟨-, -, i, g, w590547, -⟩ := w003997
  obtain ⟨z', w382807, w888151⟩ := w840286
  have hρ : 0 ≤ ρ := dist_nonneg.trans hz.2
  obtain ⟨k, I, J, w632629, -, hA, hB⟩ := w945056 h.toExt hap g⁻¹ U.I₀
  obtain ⟨w026327, -⟩ := hA y rfl
  have w881811 : w964890 J (k • z) := hB z rfl
  have hnr : ∀ w : h.W.M.F, w225675 (U.s.v963957.v040221 w) = w225675 w := fun w => (U.s.v963957.res.w194888 w).2
  have hip : ∀ a b : h.W.M.F,
      w530770 (U.s.v963957.v040221 (k • a)) (U.s.v963957.v040221 (k • b)) = w530770 (U.s.v963957.v040221 a) (U.s.v963957.v040221 b) := by
    intro a b
    have hn : ∀ w : h.W.M.F, w225675 (U.s.v963957.v040221 (k • w)) = w225675 (U.s.v963957.v040221 w) := fun w => by
      rw [hnr, hnr, w920300.w379801.w052195.w960837]
    unfold w530770
    rw [hn, hn, U.s.v963957.w136935, U.s.v963957.w136935, _root_.dist_smul]
  have w827143 : dist (k • y) (U.w336998 i).1 ≤ U.θ := by
    rw [w026327]
    have h1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have h2 := (U.w305471 i).1
    calc dist (g⁻¹ • y) (U.w336998 i).1 ≤ dist (g⁻¹ • y) (ℓ i).1 + dist (ℓ i).1 (U.w336998 i).1 :=
          dist_triangle _ _ _
      _ ≤ U.θ := by rw [h1, dist_comm (ℓ i).1]; linarith
  have hnz : w225675 (k • z) ≤ ρ := by rw [w920300.w379801.w052195.w960837]; exact hz.2
  have w204339 : w530770 (U.s.v963957.v040221 (k • y)) (U.s.v963957.v040221 (k • z)) ≤
      w530770 (U.s.v963957.v040221 (U.w336998 i).1) (U.s.v963957.v040221 (k • z)) + ρ * U.θ := by
    have h1 := w366186 (U.s.v963957.v040221 (k • z)) (U.s.v963957.v040221 (k • y)) (U.s.v963957.v040221 (U.w336998 i).1)
    rw [w044525 (U.s.v963957.v040221 (k • z)) (U.s.v963957.v040221 (k • y)),
      w044525 (U.s.v963957.v040221 (k • z)) (U.s.v963957.v040221 (U.w336998 i).1), hnr] at h1
    have hd := U.s.v963957.res.w429674 (k • y) (U.w336998 i).1
    have h3 : w225675 (k • z) * dist (U.s.v963957.v040221 (k • y)) (U.s.v963957.v040221 (U.w336998 i).1) ≤ ρ * U.θ :=
      mul_le_mul hnz (hd.trans w827143) dist_nonneg hρ
    linarith [le_abs_self (w530770 (U.s.v963957.v040221 (k • y)) (U.s.v963957.v040221 (k • z)) -
      w530770 (U.s.v963957.v040221 (U.w336998 i).1) (U.s.v963957.v040221 (k • z)))]
  have hR' : w032032 (k • z') ((ρ.toNNReal : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hρ]
    exact w883580.Field.w553956.w714998 h.toExt k w382807
  have w469865 : dist (k • z) ((k • z).v311397 ρ.toNNReal) ≤ o' :=
    calc dist (k • z) ((k • z).v311397 ρ.toNNReal) ≤ dist (k • z) (k • z') := w851739 _ _ _ hR'
      _ = dist z z' := _root_.dist_smul k z z'
      _ ≤ o' := w888151
  have w789401 : w530770 (U.s.v963957.v040221 (U.w336998 i).1) (U.s.v963957.v040221 (k • z)) ≤
      w530770 (U.s.v963957.v040221 (U.w336998 i).1) (U.s.v963957.v040221 ((k • z).v311397 ρ.toNNReal)) + ρ * o' := by
    have h1 := w000746 (U.s.v963957.v040221 (U.w336998 i).1) (U.s.v963957.v040221 (k • z))
      (U.s.v963957.v040221 ((k • z).v311397 ρ.toNNReal))
    rw [hnr] at h1
    have hd := U.s.v963957.res.w429674 (k • z) ((k • z).v311397 ρ.toNNReal)
    have h3 : w225675 (U.w336998 i).1 * dist (U.s.v963957.v040221 (k • z)) (U.s.v963957.v040221 ((k • z).v311397 ρ.toNNReal)) ≤
        ρ * o' := mul_le_mul (U.norm_le i).1 (hd.trans w469865) dist_nonneg hρ
    linarith
  have w850081 : (U.s.v963957.v040221 (U.w336998 i).1).v463997 = 0 := by
    rw [(U.s.v963957.res.w194888 _).1]
    exact w543356.w129604 U i
  have w552017 : w964890 J ((k • z).v311397 ρ.toNNReal) := w355429 w881811 _
  have w077243 : w530770 (U.s.v963957.v040221 (U.w336998 i).1) (U.s.v963957.v040221 ((k • z).v311397 ρ.toNNReal)) ≤
      2 * ρ * U.e := by
    refine w543356.w715216 hρ ?_ w850081 fun a => ?_
    · show w032032 (U.s.v963957.res.w420401 ((k • z).v311397 ρ.toNNReal)) ρ
      rw [U.s.v963957.res.w757567]
      have h1 := w199992 ρ.toNNReal (U.s.v963957.res.w420401 (k • z))
      rwa [Real.coe_toNNReal _ hρ] at h1
    · show w530770 _ (w560912.v777704 ((U.s.v963957.res.w420401 ((k • z).v311397 ρ.toNNReal)).step a)).w219048 ≤ _
      rw [U.s.v963957.res.w345391]
      have h1 := w543356.w130879 U i w632629.symm w552017 a
      rwa [w560912.w219048, w560912.w129695, w850081, neg_zero, zero_mul, add_zero] at h1
  have hθ : 0 ≤ ρ * U.θ := mul_nonneg hρ U.w890118.le
  calc w530770 (U.s.v963957.v040221 y) (U.s.v963957.v040221 z) = w530770 (U.s.v963957.v040221 (k • y)) (U.s.v963957.v040221 (k • z)) :=
        (hip y z).symm
    _ ≤ 2 * ρ * U.e + ρ * U.θ + ρ * o' := by linarith
    _ ≤ γ + ρ * o' := by nlinarith

end v232698

end w920300.w196431
