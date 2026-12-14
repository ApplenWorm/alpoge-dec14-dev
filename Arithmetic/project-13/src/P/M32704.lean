import P.M54950

section

open scoped NNReal
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466

namespace w918896

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w772878 (x y : X) : w530770 x (x ⊞₂ y) = w225675 x ^ 2 + w530770 x y := by
  rw [w530770, w909958, w809199, w530770]; ring

theorem w300818 (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [v758105, v758105 x y, w909958, w889675, w659468, w044525 (x ⊞₂ y) x,
      w772878]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type}

theorem v171923 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : w521195 a)
    (hb : w521195 b)
    (hab : w521195 (a ⊞₂ b)) (fa : v050344 Z a) (fb : v050344 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : v050344 Z' y) (hy' : v050344 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ w530770 (x ⊞₂ y) (x' ⊞₂ y') =
        w530770 x x' + w530770 y y' := by
  obtain ⟨B, hB, hB'⟩ := h.w503276
  have flat := w717349 a b
  refine (w280000 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.v187697 hB')
      (hy'.v187697 hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨w038301 ha hb hab (fun q hq =>
      ⟨ha.w520991 (fa.w590214 h.1) hq, hb.w520991 (fb.w590214 h.1) hq⟩) c d,
    (w607628 B).1.box _ ((w607628 B).1.smul c _ (fa.on hB)) _ ((w607628 B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem w701019 {E₁ E₂ : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 E₁ E₂)) :
    w369767 (v908891 (fun ω => -E₂ ω) (v642264 E₁ E₂ 0)) := by
  have := w063112.w523873 h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [v642264, v908891]

theorem w830413 {E₁ E₂ : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 E₁ E₂)) :
    w369767 (v908891 E₂ (v642264 E₁ E₂ (-1))) ∧ w369767 (v908891 (v642264 E₁ E₂ 0) (v642264 E₁ E₂ (-1))) := by
  obtain ⟨w918499, w188269, ind⟩ := w250976.1 (w502244.w926828 h (-1))
  obtain ⟨w871664, indA⟩ := w894829.shift w188269 ind.symm fun c => c
  have e : (fun ω => E₂ ω + v642264 E₁ E₂ (-1) ω) = v642264 E₁ E₂ 0 := funext fun ω => by simp [v642264]
  rw [e] at w871664 indA
  exact ⟨w250976.2 ⟨w188269, w918499, ind.symm⟩, w250976.2 ⟨w871664, w918499, indA⟩⟩

variable (T : v298554 W n l η)

theorem w889404 (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : w762319 fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (w492985 : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (σ : ℤ) :
    v532100 T j E₁ E₂ 0 ⊞₂ v532100 T j E₁ E₂ (-1) =
      w170394 η l • ((T.G (j + 1) (v642264 E₁ E₂ σ) ⊞₂ T.G j (v642264 E₁ E₂ σ)) ⊞₂
              (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (w131897 → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := v642264 E₁ E₂ 0
  set B := v642264 E₁ E₂ (-1)
  obtain ⟨w374189, hAB⟩ := w830413 hE
  obtain ⟨u₁, w188269, -⟩ := w250976.1 hE
  obtain ⟨w871664, w918499, w773620⟩ := w250976.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (w701019 hE)
    rw [T.w279611 j hj.le E₂ w188269] at this
    rw [w661912, ← this, w661912]
    congr 2
    funext ω
    simp [B, v642264]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ w374189
    rw [w661912, ← this, w661912]
    congr 2
    funext ω
    simp [A, v642264]
  have h₂ := (w986775 w773620 ((T.w907751 (j + 1) hj).w252960 A w871664) ((T.w907751 j hj.le).w252960 A w871664)
      (hU.w252960 A w871664)
    ((T.w907751 (j + 1) hj).eqv.v062926 w871664) ((T.w907751 j hj.le).eqv.v062926 w871664) ((T.w907751 j hj.le).eqv.v062926 w918499)
    ((T.w907751 (j + 1) hj).eqv.v062926 w918499)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← w492985 _ _ w374189]
    congr 2
    funext ω
    simp [A, v642264]
  have step : ∀ t : ℤ, U (v642264 E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (v642264 E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← w492985 _ _ (w502244.w926828 hE t)]
    congr 2
    funext ω
    simp [v642264]; ring
  have shift : ∀ m : ℤ, U (v642264 E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (v642264 E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [v532100, v645675.w501155, v645675.w917709]
  rw [← w658576, h₀, h₁, w661912 (T.G (j + 1) B), h₂, w661912 (T.G j B)]
  change w170394 η l • (U A ⊞₂ U B) = w170394 η l • (U (v642264 E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, w661912, hσ]
end Tower

end w918896

theorem w935276 : w918896 := by
  unfold w918896 w267597
  intro cons p _ _ w103826 n j η l S E₁ E₂ σ w484628 w723267 hj hE
  obtain ⟨hle, hU, w492985⟩ := cons S w484628 w723267 hj
  obtain ⟨w977210, w188269, iL⟩ := w250976.1 (w502244.w926828 hE σ)
  rw [w918896.w889404 S.T hj hle hU w492985 hE σ]
  simp only [v532100, v645675.w501155, v645675.w917709]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [w484628.w173977, w484628.w079641, w484628.w512593]
  have hw : 0 ≤ v489123 η := by linarith [w484628.w433810.1, w484628.w512593]
  have hN : ((w170394 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have w173738 := (S.T.w804817 (j + 1) hj _ w977210).1
  have nb := (S.T.w804817 j hj.le _ w977210).1
  have n₀ := (S.T.w804817 j hj.le _ w188269).1
  have n₁ := (S.T.w804817 (j + 1) hj _ w188269).1
  have w583928 : dist (S.T.G j (v642264 E₁ E₂ σ)) (S.T.G (j + 1) (v642264 E₁ E₂ σ)) ^ 2 = v489123 η := by
    simpa [w213991] using (S.T.w793428 j hj 0 ⟨le_rfl, zero_le_one⟩ _ w977210).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = v489123 η := by
    simpa [w213991] using (S.T.w793428 j hj 0 ⟨le_rfl, zero_le_one⟩ _ w188269).2.2
  have span := fun x x' y y' : S.W.M.F => w918896.v171923 (x := x) (x' := x') (y := y)
      (y' := y') iL ((S.T.w907751 (j + 1) hj).w252960 _ w977210) ((S.T.w907751 j hj.le).w252960 _ w977210)
    (hU.w252960 _ w977210) ((S.T.w907751 (j + 1) hj).eqv.v062926 w977210) ((S.T.w907751 j hj.le).eqv.v062926 w977210)
  have f₀ := (S.T.w907751 j hj.le).eqv.v062926 w188269
  have fU := hU.eqv.v062926 w188269
  have hq : w771743 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * v489123 η) := by
    rw [w771743, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [w335579, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, w918896.w772878,
      w661912 (S.T.G (j + 1) E₂), w918896.w772878, w530770, w530770, hN, hq, w173738, nb, n₀, n₁, dist_comm,
          w583928, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (w170394 η l), mul_comm (2 : ℝ≥0), ← smul_smul, w903466.v039638, w658576,
        mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((w140289 E₂).1.smul 2 _ f₀)).1,
          w918896.w300818,
      w661912 (S.T.G (j + 1) E₂), w918896.w300818, hN, dist_comm, w583928, d₀]
    ring
end w439130.E.w969710

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779)

namespace w625785

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X]

theorem w572884 (x y : X) : w225675 x ≤ w225675 y + dist x y := by
  unfold w225675
  linarith [dist_triangle x y 0]

variable [v767560 X]

theorem w284132 (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * w530770 h q + W ^ 2 * w225675 q ^ 2 + 2 * W * w530770
        q V := by
  have h₁ := w828581 h (W • q) V
  rw [w659468] at h₁
  have h₂ := w909958 (W • q) V
  rw [w889675, w126598, mul_pow] at h₂
  rw [v758105, v758105, h₂]
  linarith

theorem w342624 (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : w225675 x = ν) (hy : w225675 y = ν) : w225675 (x ⊞₂ y) ≤
    2 * ν := by
  have h₁ := w909958 x y
  have h₂ := (le_abs_self _).trans (w248048 x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [w603083 (x ⊞₂ y)]

end Cone

theorem w986281 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem v818318 {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K)
    (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧
        44 * K ≤ L * u := by
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ w038255 (show 1 ≤ 7 by norm_num)
  have w754179 : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ w038255 (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have w643367 : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have w299581 : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have w262360 : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, w643367, w643367.trans (mul_le_mul_of_nonneg_left hu3 w262360)⟩

theorem w988570 {u L K ν D μ S w178033 w164460 w902915 : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (w305938 : L * u / 2 ≤ ν) (w988019 : ν ≤ L)
    (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ w178033) (hq : w178033 - w164460 ≤ w902915 * (3 * u)) (w240097 : w902915 ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ w164460 := by
  set M := L * u with w357003
  set δ := D / (ν - 1) with hδ
  have w678936 : 2 ≤ ν := by nlinarith
  have w516283 : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have w522544 : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have w571141 : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have w421561 : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ w178033 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have w694113 : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left w421561 (by linarith)
  have w033666 : w902915 * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right w240097 (by linarith)
  have w574061 : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L :=
      mul_le_mul_of_nonneg_left w988019 (by positivity)
  have w727708 : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left w988019 (by positivity)
  have w586233 : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have w734877 : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [w357003]; ring
  have w089285 : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, w357003]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← w516283, hB]; ring
  nlinarith

theorem w575994 {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4)) 
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have w527015 : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have w547309 : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine w986281 (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left w527015 (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine w986281 (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem v563462 {p n j : ℕ} {t η l : ℝ} (hR : w111917 p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (w124642 t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (w124642 t : ℝ) ∧
    44 * (w124642 t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (w124642 t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ w771743 η l j ∧ w771743 η l j ≤ lo η l ∧ 0 ≤ w469999 η l ∧
    w469999 η l ≤ lo η l ^ 2 * v489123 η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ w469999 η l ≤
        2 * (lo η l * t⁻¹) ^ 2 ∧
    v489123 η ≤ t⁻¹ ^ 2 ∧ w124642 t + 2 ≤ p := by
  have w247121 : v645675.w875043 η l := v645675.w247121 hR.par.w512593 hR.par.w173977 (by linarith [hR.par.w079641])
  have w217079 : (0 : ℝ) < t := by linarith [hR.w641148]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ w217079.ne'
  have w679507 : t ^ 7 ≤ (w124642 t : ℝ) := Nat.le_ceil _
  have w563712 : (w124642 t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have w039229 : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) w247121.w406919
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := v818318 hR.w641148 htu w679507 w563712 w039229
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.w641148]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ v489123 η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ v489123 η := w247121.w622578
  have hw1 : v489123 η ≤ t⁻¹ ^ 2 := by
    calc v489123 η ≤ η := w247121.w433810
      _ = t⁻¹ ^ 2 := hR.width
  have w262360 : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have w880876 : t⁻¹ / 2 ≤ √((2 * j + 1) * v489123 η) :=
      Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have w735056 : √((2 * j + 1) * v489123 η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have w268762 : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul w268762 hw1 (by linarith) (by linarith)
    nlinarith
  have w305938 : lo η l * t⁻¹ / 2 ≤ w771743 η l j := by
    have := mul_le_mul_of_nonneg_left w880876 w262360
    rw [w771743]
    linarith
  have w988019 : w771743 η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left w735056 w262360
    rw [w771743]
    linarith
  have hD0 : 0 ≤ w469999 η l := by
    have : 0 ≤ v579514 η l - lo η l := by unfold v579514 lo; nlinarith [hR.par.w512593, hR.par.w079641]
    exact mul_nonneg w262360 this
  have w188873 : w469999 η l ≤ lo η l ^ 2 * v489123 η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left w247121.len w262360
    have h₂ : η * v489123 η ≤ t⁻¹ ^ 4 := by
      have e : η * v489123 η = t⁻¹ ^ 2 * v489123 η := congrArg (· * v489123 η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [w469999]
    nlinarith
  have hD : w469999 η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * v489123 η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have w344882 : w124642 t + 2 ≤ p := by
    have w739633 : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.w641148]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (w124642 t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, w262360, w305938, w988019, hD0, w188873, hD, hw1, w344882⟩

end w625785

open w625785 in
theorem w440293 : w625785 := by
  intro hT hH w210011 w088221 w254772 p _ _ w103826 n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, w262360, w305938, w988019, hD0, w188873, hD, hw1, w344882⟩ := v563462 hR hj
  have w217079 : (0 : ℝ) < t := by linarith [hR.w641148]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := w771743 η l j with hν
  have w678936 : 2 ≤ ν := by nlinarith
  set q := v532100 S.T j E₁ E₂ with hq
  have w002935 := (w088221 S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR w678936 w002935
  have w482674 : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := w572884 (q σ) (γ σ)
    rw [(w002935 σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (w124642 t + 2) → S.W.M.F := fun v => v467792 v • q (v272779 _ v) with ha
  have w850081 : ∀ v, (a v).v463997 = 0 := fun v => by
    simp only [ha]
    rw [w560912.w064075, (w002935 _).2.1, mul_zero]
  have w220495 : ∀ v : Fin (w124642 t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (v272779 _ v)) := by
    intro v
    have w630788 := hγ (v272779 _ v)
    have hqv := (w002935 (v272779 _ v)).1
    simp only [ha, v467792]
    split_ifs with w573381
    · rw [one_smul, dist_comm]
      linarith [w630788.2.1]
    · have hh := hH (γ (v272779 _ v)) (q (v272779 _ v)) (3 / t) ν (by rw [dist_comm]; exact w630788.2.1)
          (by linarith)
        (by rw [w630788.1]; linarith)
      rw [hqv, w630788.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), w482674]
        nlinarith
      linarith
  have hsum : (2 + (w124642 t : ℝ) / 2) * ν - ((w124642 t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (v272779 _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => w220495 v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := w210011 a (ν / 2) σ w344882 fun v w573381 => by
    simp only [ha, v467792, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [w889675, (w002935 _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, v467792, v272779]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with w885043
  obtain ⟨w161318, w553822⟩ := w254772 S σ hR.par hF hj hE
  have w869904 : w225675 V ≤ 2 * ν := w342624 _ _ (by linarith) (w002935 0).1 (w002935 (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = w512847 p (v272779 (w124642 t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have w240097 : w225675 h ≤ (2 + (w124642 t : ℝ) / 2) * ν := by
    have := w572884 h V
    linarith
  have hIq : w530770 h (γ σ) - w530770 h (q σ) ≤ w225675 h * (3 * t⁻¹) :=
    (w000746 h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (w482674 ▸ (hγ σ).2.1) (w603083 h))
  have w132038 := (hγ σ).2.2 a w850081
  rw [← hh] at w132038
  have hip := w988570 hu0 hu1 hK hM3 hM w305938 w988019 hD0 hD hμ hsum w132038 hIq w240097
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (w124642 t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (w124642 t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have w602375 : v333875 t = W + 2 := by rw [hW, v333875, add_comm]
  have hA := w284132 h (q σ) V W
  rw [(w002935 σ).1, w161318, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((w124642 t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (w124642 t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((w124642 t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have w694113 := mul_le_mul_of_nonneg_left w188873 (show 0 ≤ (w124642 t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [w553822]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have w404670 : (0 : ℝ) < v333875 t := by rw [w602375]; push_cast; positivity
  have w236722 : ((v333875 t : ℝ≥0) : ℝ) = 2 + (w124642 t : ℝ) / 2 := by
    rw [w602375]; push_cast; rw [hWr]; ring
  have hdist : dist h (v333875 t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [w602375, ← w224828]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using w933315 (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((v333875 t)⁻¹ • h) (q σ) = ((v333875 t)⁻¹ : ℝ≥0) * dist h (v333875 t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 w404670).ne' (q σ)]
        rw [w903466.v039638]
    _ ≤ ((v333875 t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (w349483 t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, w236722, w349483]
        exact w575994 w217079 rfl hKu (by positivity) w262360 hA' hB

end w439130.E.w969710

end

end
