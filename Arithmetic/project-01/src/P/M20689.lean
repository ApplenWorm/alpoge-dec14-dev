module
public import P.M65650

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module

section w930170

variable {L : Type} [Field L] [NumberField L]

private theorem w273439 (w : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    w316878 w (x * y) = w316878 w x + w316878 w y := by
  unfold w316878
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem w603117 (w : HeightOneSpectrum (𝓞 L)) (x : L) (n : ℤ) :
    w316878 w (x ^ n) = n * w316878 w x := by
  unfold w316878
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem w821658 (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    w316878 w x⁻¹ = -w316878 w x := by
  unfold w316878
  rw [map_inv₀, WithZero.log_inv]

private theorem w978828 (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < w316878 w x ↔ w.valuation L x < 1 := by
  unfold w316878
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 hx), WithZero.exp_zero]

private theorem w367958 (w : HeightOneSpectrum (𝓞 L)) :
    (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

private theorem w271583 (w : HeightOneSpectrum (𝓞 L)) :
    0 < w316878 w (Ideal.absNorm w.asIdeal : L) := by
  rw [w978828 w (w367958 w), ← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)

variable {L' : Type} [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

private theorem w317328 (h : w886516 w w') {x : L} (hx : x ≠ 0) :
    0 < w316878 w' (algebraMap L L' x) ↔ 0 < w316878 w x := by
  rw [w978828 _ ((map_ne_zero _).2 hx), w978828 _ hx, h]

private theorem w600104 (h : w886516 w w') {x : L} (hx : x ≠ 0)
    (h0 : w316878 w x = 0) : w316878 w' (algebraMap L L' x) = 0 := by
  rcases lt_trichotomy (w316878 w' (algebraMap L L' x)) 0 with hlt | heq | hgt
  · have hinv : 0 < w316878 w' (algebraMap L L' x⁻¹) := by
      rw [map_inv₀, w821658]
      omega
    rw [w317328 h (inv_ne_zero hx), w821658] at hinv
    omega
  · exact heq
  · rw [w317328 h hx] at hgt
    omega

private theorem w337340 (h : w886516 w w') {x N : L} (hx : x ≠ 0)
    (hN : N ≠ 0) :
    w316878 w' (algebraMap L L' x) * w316878 w N =
      w316878 w x * w316878 w' (algebraMap L L' N) := by
  have hx' : algebraMap L L' x ≠ 0 := (map_ne_zero _).2 hx
  have hN' : algebraMap L L' N ≠ 0 := (map_ne_zero _).2 hN
  have hy : x ^ w316878 w N * N ^ (-w316878 w x) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hN)
  have h0 : w316878 w (x ^ w316878 w N * N ^ (-w316878 w x)) = 0 := by
    rw [w273439 w (zpow_ne_zero _ hx) (zpow_ne_zero _ hN), w603117, w603117]
    ring
  have h1 := w600104 (L' := L') h hy h0
  rw [map_mul, map_zpow₀, map_zpow₀, w273439 w' (zpow_ne_zero _ hx') (zpow_ne_zero _ hN'),
    w603117, w603117] at h1
  linear_combination h1

private theorem w512413 {x y : L'} (hx : x ≠ 0) (hy : y ≠ 0) :
    w823236 w w' (x * y) = w823236 w w' x + w823236 w w' y := by
  unfold w823236
  rw [w273439 w' hx hy]
  push_cast
  ring

private theorem w838899 (h : w886516 w w') {c : L} (hc : c ≠ 0) :
    w823236 w w' (algebraMap L L' c) =
      -((w316878 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have hN := w367958 w
  have w842435 : 0 < w316878 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) :=
    (w317328 h hN).2 (w271583 w)
  have key : (w316878 w' (algebraMap L L' c) : ℝ) * w316878 w (Ideal.absNorm w.asIdeal : L) =
      w316878 w c * w316878 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) := by
    exact_mod_cast w337340 h hc hN
  have w713276 : (w316878 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) : ℝ) ≠ 0 := by
    exact_mod_cast w842435.ne'
  unfold w823236
  rw [key, mul_div_assoc, div_self w713276, mul_one, neg_mul]

end w930170

private theorem w223242 {g : ℕ} {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') {b : K'} (hb : b ≠ 0) (x : K') (ω : ⋀[K']^g Ω[K'⁄L']) :
    w052957 O x (b • ω) ↔ w052957 O (x * b⁻¹) ω := by
  constructor
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    calc ω = b⁻¹ • (b • ω) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = _ := by rw [hω, smul_smul, mul_comm]
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    rw [hω, smul_smul, mul_comm x, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private theorem w332644 (hF : w543717) {g : ℕ} {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (m : w219925 L K g) {c : L} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 L)) {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L']
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K') :
    (m.smul c hc).w588572 w w' O =
      (fun t => t + w823236 w w' (algebraMap L L' c)) '' m.w588572 w w' O := by
  have w365541 := hF g L K m c hc L' K'
  have ha : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have hb : algebraMap L K' c = algebraMap L' K' (algebraMap L L' c) :=
    IsScalarTower.algebraMap_apply L L' K' c
  have w055743 : algebraMap L' K' (algebraMap L L' c) ≠ 0 := (map_ne_zero _).2 ha
  ext t
  simp only [w219925.w588572, Set.mem_ofPred_eq, Set.mem_image]
  rw [w365541, hb]
  constructor
  · rintro ⟨c', hc', w119982, rfl⟩
    have w120835 : c' * (algebraMap L L' c)⁻¹ ≠ 0 := mul_ne_zero hc' (inv_ne_zero ha)
    refine ⟨w823236 w w' (c' * (algebraMap L L' c)⁻¹), ⟨_, w120835, ?_, rfl⟩, ?_⟩
    · rw [w223242 O w055743] at w119982
      rwa [map_mul, map_inv₀]
    · rw [← w512413 w120835 ha, inv_mul_cancel_right₀ ha]
  · rintro ⟨s, ⟨c'', w120835, w119982, rfl⟩, rfl⟩
    refine ⟨c'' * algebraMap L L' c, mul_ne_zero w120835 ha, ?_, (w512413 w120835 ha).symm⟩
    rw [w223242 O w055743, map_mul, mul_inv_cancel_right₀ w055743]
    exact w119982

private def w947210 (r : ℝ) : EReal ≃o EReal where
  toFun x := x + r
  invFun x := x - r
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' := (EReal.addLECancellable_coe r).add_le_add_iff_right

private theorem w878975 (r : ℝ) (x : EReal) : w947210 r x = x + r := rfl

theorem w057781 : w525088 := by
  intro hF g L K _ _ _ _ m c hc w
  rw [← w878975]
  unfold w219925.w229363
  simp only [OrderIso.map_iInf, OrderIso.map_iSup]
  refine iInf_congr fun L' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun K' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun w' =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun hw => iSup_congr fun O =>
    iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [w332644 hF m hc w w' O, w838899 hw hc, OrderIso.map_sInf,
    ← sInf_image, Set.image_image, Set.image_image]
  congr 1

end w439130.w611278
