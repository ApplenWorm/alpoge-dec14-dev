module
public import P.M68006
public import P.M26059
public import P.M55108
public import P.M80824
public import P.M05650
public import P.M63018

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w916805

theorem w824821 (sc : w816080) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (w032288 : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : w178017.w085601 sc (w178017.w140335 pos σ w032288) γ = w604244 sc.n (Function.extend pos w032288 0 γ) := by
  unfold w178017.w085601
  rw [Finset.sum_eq_single σ]
  · simp [w178017.w140335]
  · intro τ' _ h
    simp [w178017.w140335, h, w604244]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem w674053 (n : ℕ) : w604244 n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [w604244]

theorem w739906 (sc : w816080) {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν] {pos : κ → ν}
    (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L) (w032288 : κ → ℕ → ℝ → ℝ≥0) :
    ∑ γ, w178017.w085601 sc (w178017.w140335 pos σ w032288) γ = ∑ α, w604244 sc.n (w032288 α) := by
  simp only [w824821]
  have hz : ∀ γ ∈ (Finset.univ : Finset ν), γ ∉ Finset.univ.image pos →
      w604244 sc.n (Function.extend pos w032288 0 γ) = 0 := by
    intro γ _ hγ
    have h : ¬ ∃ α, pos α = γ := by simpa using hγ
    rw [Function.extend_apply' _ _ _ h]
    exact w674053 sc.n
  rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_image fun a _ b _ h => hpos h]
  simp [hpos.extend_apply]

theorem w916561 {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (g : w566519) (iA : κ → ℕ) (Q : ℝ) (i : ν × (L ≃ₐ[ℚ] L)) (m : ℕ) (μ : ℝ) :
    w178017.w140335 pos σ (fun α => w564402 g (iA α) Q) i m μ = 0 ∨
      w178017.w140335 pos σ (fun α => w564402 g (iA α) Q) i m μ = 1 := by
  unfold w178017.w140335
  split_ifs
  · by_cases h : ∃ α, pos α = i.1
    · obtain ⟨α, hα⟩ := h
      rw [← hα, hpos.extend_apply]
      exact w441077 g (iA α) Q m μ
    · rw [Function.extend_apply' _ _ _ h]
      left
      rfl
  · left
    rfl

theorem v708393 {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem w595755 {w465045 T N : ℝ} (hT : T = w465045 ^ 30) (w132871 : 100 ≤ w465045) (hN : N ≤ w465045 ^ 4) :
    N * (T ^ 5)⁻¹ ≤ w465045 ^ (-146 : ℤ) := by
  have h0 : 0 < w465045 := by linarith
  subst hT
  have e : w465045 ^ (-146 : ℤ) = w465045 ^ 4 * ((w465045 ^ 30) ^ 5)⁻¹ := by
    rw [zpow_neg, show (146 : ℤ) = ((146 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

theorem small {w465045 : ℝ} (w132871 : 100 ≤ w465045) :
    0 ≤ w465045 ^ (-146 : ℤ) ∧ 2 * w465045 ^ (-146 : ℤ) ≤ w465045 ^ (-145 : ℤ) ∧ w465045 ^ (-146 : ℤ) ≤ 1 := by
  have h0 : 0 < w465045 := by linarith
  have hp : 0 < w465045 ^ (-146 : ℤ) := zpow_pos h0 _
  have e : w465045 ^ (-145 : ℤ) = w465045 * w465045 ^ (-146 : ℤ) := by
    rw [← zpow_one_add₀ h0.ne']
    norm_num
  refine ⟨hp.le, by rw [e]; nlinarith, ?_⟩
  exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)

theorem w511369 {w465045 : ℝ} (w132871 : 100 ≤ w465045) : w465045 ^ 2 + 1 ≤ w465045 ^ 6 := by
  have a2 : 1 ≤ w465045 ^ 2 := by nlinarith
  have a3 : w465045 ^ 6 = w465045 ^ 2 * w465045 ^ 4 := by ring
  have w560602 : 2 ≤ w465045 ^ 4 := by nlinarith
  nlinarith

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} (w488775 : w022412 I w788604)

theorem w308522 : ∑ α, w604244 sc.n (w178363 K α) ≤ w465045 ^ 2 := by
  calc ∑ α, w604244 sc.n (w178363 K α) ≤ ∑ _α : κ, w465045 := Finset.sum_le_sum fun α _ => w874365 K α
    _ = Fintype.card κ * w465045 := by simp
    _ ≤ w465045 * w465045 := mul_le_mul_of_nonneg_right K.card (by linarith [K.w509209])
    _ = w465045 ^ 2 := by ring

theorem w095057 {pos' : κ → ν} (Λ' : w.w889322 sc ν w340002 (w178017.w140335 pos' σ (w178363 K)) (sc.T ^ 5)⁻¹)
    (w842435 : Function.Injective pos') (hX : w369767 fun t γ => X γ t) (hc : (Fintype.card ν : ℝ) ≤ w465045 ^ 4) :
    |w225675 (Λ'.v749107 X) ^ 2 - ∑ α, w604244 sc.n (w178363 K α)| ≤ w465045 ^ (-146 : ℤ) := by
  have h := Λ'.w704492 σ (fun γ τ' h => by simp [w178017.w140335, h])
    (fun γ m μ => w916561 w842435 σ g K.iA (w998438 p) (γ, σ) m μ) hX
  rw [w739906 sc w842435] at h
  exact h.trans (w595755 K.T_eq K.w509209 hc)

theorem w242587 : w488775.E.w125775 + w488775.E.w117776 = ∑ α, w604244 sc.n (w178363 K α) ∧ w488775.E.w117776 = 0 ∧
    w488775.E.w340011 = w604244 sc.n (w178363 K α₀) := by
  have hx := w323032.w778820 w488775.hE
  have hy := w323032.w920160 w488775.hE
  have hr := w323032.w411763 w488775.hE
  have hy0 : w178017.w085601 sc (w178017.w140335 pos σ (w178363 K)) y = 0 := by
    rw [w824821, Function.extend_apply' _ _ _ fun h => I.w293381 h]
    exact w674053 sc.n
  have hx0 : w178017.w085601 sc (w178017.w140335 pos σ (w178363 K)) x = w604244 sc.n (w178363 K α₀) := by
    rw [w824821, ← I.w358937, I.w585944.extend_apply]
  have hsum := w739906 sc I.w585944 σ (w178363 K)
  have h1 := Finset.add_sum_erase Finset.univ (w178017.w085601 sc (w178017.w140335 pos σ (w178363 K)))
    (Finset.mem_univ x)
  have h2 := Finset.add_sum_erase (Finset.univ.erase x) (w178017.w085601 sc (w178017.w140335 pos σ (w178363 K)))
    (Finset.mem_erase.mpr ⟨I.hxy.symm, Finset.mem_univ y⟩)
  have w904298 : w488775.E.w117776 = 0 := by
    simp only [w196957.w117776]
    rw [hy, hy0]
  have w678230 : w488775.E.w340011 = w604244 sc.n (w178363 K α₀) := by
    simp only [w196957.w340011]
    rw [hx, hx0]
  refine ⟨?_, w904298, w678230⟩
  simp only [w196957.w125775, w196957.w340011, w196957.w117776]
  rw [hx, hr, hy, ← hsum]
  linarith

end w916805

namespace w022412

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} (w488775 : w022412 I w788604)

theorem w024251 : w225675 (w.w420401 p (w488775.v756376 w488775.D.c₀)) ^ 2 ≤ w465045 ^ 6 := by
  rw [(v166225.w194888 w.tov166225 p _).2, w488775.w010023]
  exact I.w246620

theorem w558046 : w225675 (w.w420401 p (w488775.v184954 w488775.D.c₀)) ^ 2 ≤ w465045 ^ 6 := by
  rw [(v166225.w194888 w.tov166225 p _).2, w916805.w160123 w488775]
  have h := (abs_le.mp (w916805.w095057 w488775.w910697 I.w585944 I.w405995 I.card)).2
  have hS := w916805.w308522 (K := K)
  have hs := w916805.small K.w509209
  linarith [w916805.w511369 K.w509209]

theorem w691713 : w225675 (w.w420401 p w488775.u') ^ 2 ≤ w465045 ^ 6 := by
  rw [(v166225.w194888 w.tov166225 p _).2]
  have h := (abs_le.mp (w916805.w095057 w488775.w457508
    (w916805.v708393 I.w585944 α₀ I.w293381) I.w405995 I.card)).2
  have hS := w916805.w308522 (K := K)
  have hs := w916805.small K.w509209
  have e : w488775.u' = w488775.w457508.v749107 X := rfl
  rw [e]
  linarith [w916805.w511369 K.w509209]

theorem w975431 :
    |w225675 (w.w420401 p w488775.u') ^ 2 - w225675 (w.w420401 p (w488775.v184954 w488775.D.c₀)) ^ 2| ≤ w465045 ^ (-145 : ℤ) := by
  rw [(v166225.w194888 w.tov166225 p _).2, (v166225.w194888 w.tov166225 p _).2, w916805.w160123 w488775]
  have h1 := abs_le.mp (w916805.w095057 w488775.w457508
    (w916805.v708393 I.w585944 α₀ I.w293381) I.w405995 I.card)
  have h2 := abs_le.mp (w916805.w095057 w488775.w910697 I.w585944 I.w405995 I.card)
  have hs := w916805.small K.w509209
  have e : w488775.u' = w488775.w457508.v749107 X := rfl
  rw [e, abs_le]
  constructor <;> linarith

theorem w120621 : w225675 (w.w420401 p (w488775.v184954 w488775.D.c₀)) ^ 2 ≤ w488775.E.w125775 + w465045 ^ (-145 : ℤ) := by
  rw [(v166225.w194888 w.tov166225 p _).2, w916805.w160123 w488775]
  have h := (abs_le.mp (w916805.w095057 w488775.w910697 I.w585944 I.w405995 I.card)).2
  have hm := w916805.w242587 w488775
  have hs := w916805.small K.w509209
  linarith [hm.1, hm.2.1]

theorem w421748 : w488775.E.w125775 + w488775.E.w117776 ≤ w225675 (w.w420401 p (w488775.v184954 w488775.D.c₀)) ^ 2 + w465045 ^ (-145 : ℤ) := by
  rw [(v166225.w194888 w.tov166225 p _).2, w916805.w160123 w488775]
  have h := (abs_le.mp (w916805.w095057 w488775.w910697 I.w585944 I.w405995 I.card)).1
  have hm := w916805.w242587 w488775
  have hs := w916805.small K.w509209
  linarith [hm.1]

theorem w973076 : w530770 (w.w420401 p (w488775.v756376 w488775.D.c₀)) (w488775.D.w664428 w488775.D.w696289.X) ≤ w488775.D.w340011 + w465045 ^ (-145 : ℤ) :=
  w916805.w692501 w488775

theorem w958783 : w530770 (w.w420401 p w488775.u') (w488775.D.w664428 w488775.D.Y) ≤ w488775.E.w340011 + w465045 ^ (-145 : ℤ) :=
  w916805.w696791 w488775

theorem w645752 : w488775.E.w340011 ≤ w465045 := by
  rw [(w916805.w242587 w488775).2.2]
  exact w916805.w874365 K α₀

theorem w150620 : w225675 (w488775.D.w664428 w488775.D.w696289.X) ^ 2 ≤ w465045 := by
  have hX : w369767 (X x) := (w834876.mp I.w405995).1 x
  show w225675 (w851296 (w.A.res p.1.P) w488775.D.w696289.X) ^ 2 ≤ w465045
  rw [w488775.hD.2.2.1, w761826 hX.1, hX.H]
  simp only [w778835, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.w201451.2.2.2

theorem w655958 : w225675 (w488775.D.w664428 w488775.D.Y) ^ 2 ≤ w465045 := by
  have hY : w369767 (X y) := (w834876.mp I.w405995).1 y
  show w225675 (w851296 (w.A.res p.1.P) (w488775.D.w696289.U (.inr ()))) ^ 2 ≤ w465045
  rw [w488775.hD.2.2.2.2.2.1]
  show w225675 (w851296 (w.A.res p.1.P) (X y)) ^ 2 ≤ w465045
  rw [w761826 hY.1, hY.H]
  simp only [w778835, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.w638066.2.2.2

end w022412

end w883580.Field.v690086.w993584
