import P.M14673
import P.M98738
import P.M53846

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w982958

open w357961 w357961.w075803 w903466

def w695516 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    w660772 S Z a y e p m → w660772 S Z a y.w219048 e p m

theorem w758836 : w695516 := by
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := w986075 S Z _ y e p m h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  have hc : (S.w515110 P E a).w219048 = S.w515110 P E a := by
    simp [w560912.w219048, (S.w026591 P hP).mean E a hE.1]
  simpa only [hc] using hq P hP w982678 E hE

def w922123 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → w226370) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    w660772 S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m →
        (∀ x, x.1 ∉ Set.range i → a x = 0) → w660772 S Z a y e p m

theorem w196613 : w922123 := by
  intro A d n S σ _ _ τ _ _ i Z a y e p m ⟨B, hB, hq⟩ ha
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  dsimp only
  rw [(S.w026591 P hP).sub E i a hE.1 ha]
  exact hq P hP w982678 (E ∘ i) (w378540 _ Z E p hE i)

def w864876 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    w660772 S Z a y e p m → w660772 S Z (ξ • a) (ξ • y) (ξ * e) p m

theorem w851480 : w864876 := by
  intro A d n S σ _ _ Z a y e p m ξ ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  dsimp only
  rw [v746865.w817772, (S.w026591 P hP).smul E ξ a hE.1, w903466.v039638]
  exact mul_le_mul_of_nonneg_left (hq P hP w982678 E hE) ξ.coe_nonneg

def w229303 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    w660772 S Z a y e p m →
        w122264 S Z (fun P E => S.w530544 P E a) y (e + S.w199728 * ∑ x, (a x : ℝ)) p m

theorem w932437 : w229303 := by
  intro A d n S σ _ _ Z a y e p m ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  calc dist (A.w420401 P y) (S.w530544 P E a)
      ≤ dist (A.w420401 P y) (S.w515110 P E a) + dist (S.w515110 P E a) (S.w530544 P E a) := dist_triangle
          _ _ _
    _ ≤ e + S.w199728 * ∑ x, (a x : ℝ) := add_le_add (hq P hP w982678 E hE)
        ((dist_comm _ _).le.trans (S.w716270 P hP E a hE.1))

def w237716 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T :
          ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, w499190 (fun j => a (α, j)) l ≤ w499190 (fun j => a (γ, j)) l) →
    (w660772 S Z a y e p m → w660772 S (w626543 Z α γ β χ) a y e p (m + 2 *
        T)) ∧
      (w660772 S (w626543 Z α γ β χ) a y e p m → w660772 S Z a y e p (m + 2 *
          T))

theorem w906847 : w237716 := by
  intro A d n S σ _ _ Z a y e p m α γ β χ T w713276 hβ hT w378092
  have hunit := w155634 S β T hβ (by simpa [Int.cast_abs] using hT)
  refine ⟨fun h => w845546 S _ _ _ _ (w159718 S _ _ _ _ h hunit) le_rfl ?_,
    fun h => w845546 S _ _ _ _ (w159718 S _ _ _ _ h hunit) le_rfl ?_⟩
  · rintro P hP ⟨h, -, hu⟩ E' w745764
    obtain ⟨E, hE, rfl⟩ := w943663 _ Z E' p α γ β χ w713276 hu w745764
    dsimp only
    rw [(S.w026591 P hP).w381272 E a α γ _ _ w713276 hu hE.1 w378092]
    exact h E hE
  · rintro P hP ⟨h, -, hu⟩ E hE
    dsimp only
    rw [← (S.w026591 P hP).w381272 E a α γ _ _ w713276 hu hE.1 w378092]
    exact h _ (w638604 _ Z E p α γ β χ hE w713276 hu)

def w949842 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    w660772 S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    w660772 S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

theorem w217787 : w949842 := by
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have hunit := w155634 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine w845546 S _ _ _ _ (w159718 S _ _ _ _ h hunit) le_rfl ?_
  rintro P hP ⟨h, -, hu⟩ E' w745764
  have hu' (α : σ) : IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (Finset.dvd_prod_of_mem β
      (Finset.mem_univ α))) hu
  let u (α : σ) : (ZMod ((P : ℕ) ^ n))ˣ := (hu' α).unit
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => ((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) * v α
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun v w => by funext α; simp [mul_add] }
  have hE := w173900 _ (fun α ω => β α * Z α ω) E' p Z Φ w745764
    (fun w => ⟨fun α => u α * w α, funext fun α => (u α).inv_mul_cancel_left (w α)⟩)
    (fun ω => funext fun α => by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
      rw [← (hu' α).unit_spec]
      exact (u α).inv_mul_cancel_left _)
  have w214820 : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' :=
    funext fun α => funext fun ω => (u α).mul_inv_cancel_left (E' α ω)
  dsimp only
  rw [← w214820, S.w934632 P hP _ a u hE.1]
  exact h _ hE

end w403962.w982958
