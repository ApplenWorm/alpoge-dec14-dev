import P.M54950
import P.M36795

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
  rw [v758105, v758105 x y, w909958, w889675, w659468, w044525 (x ⊞₂ y) x, w772878]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type}

theorem v171923 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : w521195 a) (hb : w521195 b)
    (hab : w521195 (a ⊞₂ b)) (fa : v050344 Z a) (fb : v050344 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : v050344 Z' y) (hy' : v050344 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' := by
  obtain ⟨B, hB, hB'⟩ := h.w503276
  have flat := w717349 a b
  refine (w280000 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.v187697 hB') (hy'.v187697 hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨w038301 ha hb hab (fun q hq => ⟨ha.w520991 (fa.w590214 h.1) hq, hb.w520991 (fb.w590214 h.1) hq⟩) c d,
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
      w170394 η l • ((T.G (j + 1) (v642264 E₁ E₂ σ) ⊞₂ T.G j (v642264 E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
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
  have h₂ := (w986775 w773620 ((T.w907751 (j + 1) hj).w252960 A w871664) ((T.w907751 j hj.le).w252960 A w871664) (hU.w252960 A w871664)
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
  have span := fun x x' y y' : S.W.M.F => w918896.v171923 (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.w907751 (j + 1) hj).w252960 _ w977210) ((S.T.w907751 j hj.le).w252960 _ w977210)
    (hU.w252960 _ w977210) ((S.T.w907751 (j + 1) hj).eqv.v062926 w977210) ((S.T.w907751 j hj.le).eqv.v062926 w977210)
  have f₀ := (S.T.w907751 j hj.le).eqv.v062926 w188269
  have fU := hU.eqv.v062926 w188269
  have hq : w771743 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * v489123 η) := by
    rw [w771743, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [w335579, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, w918896.w772878,
      w661912 (S.T.G (j + 1) E₂), w918896.w772878, w530770, w530770, hN, hq, w173738, nb, n₀, n₁, dist_comm, w583928, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (w170394 η l), mul_comm (2 : ℝ≥0), ← smul_smul, w903466.v039638, w658576, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((w140289 E₂).1.smul 2 _ f₀)).1, w918896.w300818,
      w661912 (S.T.G (j + 1) E₂), w918896.w300818, hN, dist_comm, w583928, d₀]
    ring
end w439130.E.w969710
