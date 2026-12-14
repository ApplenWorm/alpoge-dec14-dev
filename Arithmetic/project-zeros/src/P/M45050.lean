module

public import P.M27293
public import P.M02404
public import P.M77517
public import P.M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w777362
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w884776 (E : w541013 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.w646443) :
    E.w889942 (τ, j) = (τ, j) ↔ E.w646443 - E.m₁ ≤ j := by
  have hm := E.w132638
  have w895501 := E.w940696
  constructor
  · intro h
    have h2 : j + (E.w646443 - 1 - j) / E.m₁ * E.m₁ = j := congrArg Prod.snd h
    by_contra hc
    push_neg at hc
    have hpos : 0 < (E.w646443 - 1 - j) / E.m₁ := Nat.div_pos (by omega) (by omega)
    have h3 : 0 < (E.w646443 - 1 - j) / E.m₁ * E.m₁ := Nat.mul_pos hpos (by omega)
    omega
  · intro h
    have hk : (E.w646443 - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by omega)
    show (E.w196953⁻¹ ^ ((E.w646443 - 1 - j) / E.m₁) * τ, j + (E.w646443 - 1 - j) / E.m₁ * E.m₁) = (τ, j)
    rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem w632527 (E : w541013 L) : (E.v908082.card : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) * E.m₁ := by
  classical
  have hm := E.w132638
  have w895501 := E.w940696
  have ht : E.v908082 = Finset.univ ×ˢ Finset.Ico (E.w646443 - E.m₁) E.w646443 := by
    ext ⟨τ, j⟩
    simp only [w541013.v908082, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨τ', j'⟩, hj', he⟩
      have h2 : j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁ = j := congrArg Prod.snd he
      have h1 := Nat.mod_add_div (E.w646443 - 1 - j') E.m₁
      have h3 := Nat.mod_lt (E.w646443 - 1 - j') (by omega : 0 < E.m₁)
      rw [mul_comm] at h1
      simp only at hj'
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨(τ, j), by simpa using h2, (w884776 E τ h2).2 h1⟩
  rw [ht, Finset.card_product, Finset.card_univ, Nat.card_Ico, Nat.cast_mul,
    show E.w646443 - (E.w646443 - E.m₁) = E.m₁ by omega]

theorem w587573 (E : w541013 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
  have h := IsGalois.card_aut_eq_finrank ℚ L
  rw [← Module.finrank_eq_card_basis E.w.b, ← h]
  try simp [Nat.card_eq_fintype_card]

theorem w394909 (E : w541013 L) :
    (E.N₁ : ℝ) * (E.w348346 * (E.v908082.card : ℝ)) =
      ((E.N₁ : ℝ) - 1) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  have hD : (Fintype.card E.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
    exact_mod_cast (w587573 E).symm
  have w113729 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.w484530
  rw [w632527, hD, ← w113729, w541013.w348346]
  ring

theorem w249335 (E : w541013 L) (k : ℕ) :
    4 * (E.Z ^ (2 * k + 2))⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
  have w512847 := E.w472339
  have w247349 : 0 < E.Z := by linarith
  rw [inv_pow, ← pow_mul, pow_add, mul_inv, mul_comm k 2]
  have h1 : 0 ≤ (E.Z ^ (2 * k))⁻¹ := by positivity
  have h2 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  nlinarith

end w920300.w541013.w777362

namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v779970 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : w131897 → w778835 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.w368455 (E.w646443 - E.m₁)) →
      w668408 E.w E.sc m q → E.w450967 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
      dist (E.S.v885041 (E.A • E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X)) (E.S.v885041 (E.v911147 σ r X)) ≤
        (Real.sqrt E.N₁)⁻¹ * w225675 (E.v911147 σ r X) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, h₁⟩ := w777362.v388482 hH (2 * k + 2)
  obtain ⟨c₂, h₂⟩ := w777362.w629638 (L := L) (2 * k + 2)
  obtain ⟨c₃, h₃⟩ := w777362.w091319 (L := L) (2 * k + 2)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE m r q _ σ X hm hrm w677183 hmn hσ w492202 hr w424931 w800715 hq hs w221290 hX
  have w371426 := hE.mono (le_max_left _ _)
  have w463963 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w530396 := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo := h₁ E w371426 m r q σ X hm hrm w677183 hmn hσ w492202 hr w424931 w800715 hq hs w221290 hX
  have hrd := h₂ E w463963 m r q σ X hm hrm w677183 hmn hσ w492202 hr hq hX
  have hpi := h₃ E w530396 m r q σ X hσ w492202 hr hq hs hX
  have w068227 := w777362.w394909 E
  have w808970 := w777362.w249335 E k
  set w430761 := E.A • E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X with w509380
  set w719490 := E.v911147 σ r X with hPc
  set e := E.g.β ^ 2 * (E.Z ^ (2 * k + 2))⁻¹ with he
  set S := ∑ j ∈ Finset.range r, σ j ^ 2 with hS
  set w764856 := (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) with hDL
  set Q := E.w348346 * (E.v908082.card : ℝ) with hQ
  have hvol : E.S.w907786 (E.S.v885041 w719490) = 0 := (E.S.v485645.w453492 w719490 w719490).2.1
  have w227239 : dist (E.S.v885041 w719490) v887503.o = w225675 w719490.w219048 := E.S.v485645.w128974 w719490
  have w355028 : dist (E.S.v885041 w719490) (E.S.v885041 w430761) ^ 2 ≤ w225675 w719490.w219048 ^ 2 + w225675 w430761.w219048 ^ 2 - 2 * E.S.b w430761 (E.S.v885041 w719490) := by
    have h := (E.S.v485645.w429547 w430761 w719490).2 (E.S.v485645.v885041 w719490) hvol
    first
      | (rw [E.S.v485645.w128974 w719490] at h; exact h)
      | (erw [E.S.place.w128974 w719490] at h; exact h)
      | (erw [w227239] at h; exact h)
  have w877202 : w225675 w719490.w219048 ^ 2 ≤ w225675 w719490 ^ 2 :=
    pow_le_pow_left₀ (w603083 _) (w560912.w257955 E.S.v485645.w136977 w719490) 2
  have w654895 : w225675 w430761.w219048 ^ 2 ≤ w225675 w430761 ^ 2 :=
    pow_le_pow_left₀ (w603083 _) (w560912.w257955 E.S.v485645.w136977 w430761) 2
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  have w128625 : (0 : ℝ) < E.N₁ := by linarith
  have w247349 : 0 < E.Z := by linarith [E.w472339]
  have he0 : 0 ≤ e := by
    rw [he]; exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg w247349.le _))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (σ j)
  have w469865 : dist (E.S.v885041 w719490) (E.S.v885041 w430761) ^ 2 ≤ w225675 w719490 ^ 2 - Q * S + 3 * e := by linarith
  have h1 : ((E.N₁ : ℝ) - 1) * (w225675 w719490 ^ 2 - e) ≤ ((E.N₁ : ℝ) - 1) * (w764856 * S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w070265 := mul_le_mul_of_nonneg_left w469865 w128625.le
  have w597813 : (E.N₁ : ℝ) * (Q * S) = ((E.N₁ : ℝ) - 1) * (w764856 * S) := by
    rw [← mul_assoc, w068227]; ring
  have key : (E.N₁ : ℝ) * dist (E.S.v885041 w719490) (E.S.v885041 w430761) ^ 2 ≤ w225675 w719490 ^ 2 + 4 * E.N₁ * e := by
    linarith
  have w362322 : dist (E.S.v885041 w719490) (E.S.v885041 w430761) ^ 2 ≤ w225675 w719490 ^ 2 / E.N₁ + 4 * e := by
    rw [← sub_nonneg]
    have hx : w225675 w719490 ^ 2 / E.N₁ + 4 * e - dist (E.S.v885041 w719490) (E.S.v885041 w430761) ^ 2 =
        (w225675 w719490 ^ 2 + 4 * E.N₁ * e - E.N₁ * dist (E.S.v885041 w719490) (E.S.v885041 w430761) ^ 2) / E.N₁ := by
      field_simp
    rw [hx]
    exact div_nonneg (by linarith) w128625.le
  rw [dist_comm]
  have w055743 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_nonneg E.g.w751549.le (inv_nonneg.2 (pow_nonneg w247349.le _))
  have ha0 : 0 ≤ (Real.sqrt E.N₁)⁻¹ * w225675 w719490 := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (w603083 _)
  refine (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg ha0 w055743) two_ne_zero).1 ?_
  have w158765 : ((Real.sqrt E.N₁)⁻¹ * w225675 w719490) ^ 2 = w225675 w719490 ^ 2 / E.N₁ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt w128625.le]
    ring
  have hb2 : 4 * e ≤ (E.g.β * (E.Z ^ k)⁻¹) ^ 2 := by
    rw [he, mul_pow]
    linarith [mul_le_mul_of_nonneg_left w808970 (sq_nonneg E.g.β)]
  have hab := mul_nonneg ha0 w055743
  rw [add_sq]
  linarith

end w920300.w541013

end
