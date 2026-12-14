module

public import P.M91504
public import P.M99929
public import P.M01237
public import P.M13864
public import P.M49432
public import P.M86260
public import P.M09036
public import P.M80671
public import P.M14346
public import P.M82776
public import P.M90611
public import P.M66157
public import P.M54941

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w611853
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w629546 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r₁ F → E.v524605 m r₂ F' → E.w431501 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.v886155 m (r₁ + r₂) Q →
      E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, w668408 E.w E.sc m (q z)) → E.w295295 X → j₁ < E.w646443 → j₂ < E.w646443 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q (Function.update X x (E.w.w425505 1 (X x) fun o => (1 : 𝓞 L) * E.w.w623945 1 (X y) o)))) (E.S.w664428 (X x)) ≤ w850857 m (E.v500975 (F' j)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := w362694.w922694 (L := L) κ k
  obtain ⟨c₂, w911481⟩ := w962152 (L := L) hH k'
  obtain ⟨c₃, hN⟩ := w297015 (L := L) hH κ 0
  obtain ⟨c₄, hA⟩ := w983074.w644046 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 w677183 hmn hr hch w374706 w630299 hxy htx w722735 hle hQ
    hS hS2 w224482 w255491 hqz hadm w513829 hj₁ hj₂ hFi w504469 w441061
  have w371426 : E.v364617 c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have w530396 : E.v364617 c₃ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have w486294 : E.v364617 c₄ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have w374197 := (hN E w530396 m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hι hm1 w677183 hmn hr hch w374706 w630299 hxy htx w722735 hle hQ
    hS hS2 w224482 w255491 hqz hadm w513829 hj₁ hj₂ hFi w504469 w441061).2.2.2.2.1
  obtain ⟨e, rfl⟩ := hQ
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hyx : y ≠ x := hxy.symm
  have hP : 1 < E.P := by
    have := E.w982104
    show 1 < (E.p.1.P : ℕ)
    omega
  have w795422 : r₁ + r₂ ≤ e := by
    by_contra hc
    push_neg at hc
    have h1 : E.P ^ e < E.P ^ (r₁ + r₂) := Nat.pow_lt_pow_right hP hc
    have h2 : E.P ^ (r₁ + r₂) ≤ E.P ^ (r₁ + r₂) * E.Υ ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)
    exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans hS.2.1))
  have hchain : ∀ l, l ≤ r₂ → E.v887503 m l (F' l) := fun l hl =>
    ⟨F', ⟨w374706.1, fun i' hi' => w374706.2.1 i' (by omega), fun i' hi' => w374706.2.2 i' (by omega)⟩, rfl⟩
  have w561876 : ∀ l, l ≤ r₂ → E.w328791 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.v500975 (F' l)) := fun l hl =>
    w328791.mono le_rfl (by omega) le_rfl (w911481 E w463963 m l (F' l) hm1 w677183 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hchain l hl))
  have w604799 : ∀ l, l ≤ r₂ → ∀ n, w668408 E.w E.sc m n → E.w323743 m (E.v500975 (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, w677183, w094313.w918175 E (hchain l hl), hn⟩
  have hj1 : j + 1 ≤ r₂ := by
    have := (hle x).2
    rw [htx] at this
    exact this
  have hAx : w668408 E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← w255491]
    exact hadm x
  have w771466 : w668408 E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have w848249 : w668408 E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E w486294 m (r₁ + r₂) _ hm1 w677183 hmn hr w224482
  have w222996 : ∀ z, E.w323743 m (E.v500975 (F' (t z).2)) (q z) := fun z => w604799 _ (hle z).2 _ (hadm z)
  have key := w362694.w299198 E hxy (fun z => E.v500975 (F' (t z).2)) m q X
    (Function.update X x (E.w.w425505 1 (X x) fun o => (1 : 𝓞 L) * E.w.w623945 1 (X y) o)) w255491 hqz w513829 w222996
    (by
      rw [Function.update_self]
      exact w362694.w791607 E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  rw [key, w362694.w936481 E w255491 (X x)]
  rw [w362694.w936481 E w255491 (X x)] at w374197
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [w722735]
  simp only [hax, hay]
  have hs : ∀ τ₀ k₀ μ, E.v500975 (F' j) τ₀ k₀ μ ≤ E.v500975 (F' (j + 1)) τ₀ k₀ μ := fun τ₀ k₀ μ =>
    w362694.w566827 E (fun τ₁ j₃ => by
      rw [w504469]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E w371426 m (r₁ + r₂) e (E.v500975 (F' j)) (E.v500975 (F' (j + 1))) (fun z => E.v500975 (F' (t z.1).2))
    (w362694.w919042 w255491 (X x)) (w362694.w919042 (hqz y hxy.symm) (X y))
    (fun z => w362694.w919042 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr w795422 hs
    (w604799 j (by omega) _ w771466) (w604799 j (by omega) _ hAx) (w604799 (j + 1) hj1 _ hAx) (w604799 (j + 1) hj1 _ w848249)
    (fun z => w604799 _ (hle z.1).2 _ (by
      rw [← hqz z.1 z.2.1]
      exact hadm z.1))
    (w561876 j (by omega)) (w561876 (j + 1) hj1) (fun z => w561876 _ (hle z.1).2) hS w224482
    (w362694.w263571 E hxy q X w255491 hqz w513829) w374197
  convert hfin using 5

end w920300.w541013.w611853

end
