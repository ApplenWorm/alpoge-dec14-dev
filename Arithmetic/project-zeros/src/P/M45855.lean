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
public import P.M66157
public import P.M21851
public import P.M45470

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w155638
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem v815277 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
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
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q (Function.update X x (E.w.w425505 1 (X x) fun o => (1 : 𝓞 L) * E.w.w623945 1 (X y) o)))) ≤
      w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) (E.S.v040221 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := w692382.v537254 (L := L) κ k
  obtain ⟨c₂, w911481⟩ := w962152 (L := L) hH k'
  obtain ⟨c₄, hA⟩ := w983074.w644046 (L := L)
  refine ⟨max (max c₁ c₂) c₄, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 w677183 hmn hr hch w374706 _ hxy htx w722735 hle hQ
    hS hS2 w224482 w255491 hqz hadm w513829 _ _ _ w504469 _
  have w371426 : E.v364617 c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have w486294 : E.v364617 c₄ := hE.mono (le_max_right _ _)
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
  have w249575 : ∀ l, l ≤ r₁ → E.v887503 m l (F l) := fun l hl =>
    ⟨F, ⟨hch.1, fun i' hi' => hch.2.1 i' (by omega), fun i' hi' => hch.2.2 i' (by omega)⟩, rfl⟩
  have w879386 : ∀ l, l ≤ r₂ → E.v887503 m l (F' l) := fun l hl =>
    ⟨F', ⟨w374706.1, fun i' hi' => w374706.2.1 i' (by omega), fun i' hi' => w374706.2.2 i' (by omega)⟩, rfl⟩
  have w887541 : ∀ l, l ≤ r₁ → E.w328791 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.v500975 (F l)) := fun l hl =>
    w328791.mono le_rfl (by omega) le_rfl (w911481 E w463963 m l (F l) hm1 w677183 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (w249575 l hl))
  have w717709 : ∀ l, l ≤ r₂ → E.w328791 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.v500975 (F' l)) := fun l hl =>
    w328791.mono le_rfl (by omega) le_rfl (w911481 E w463963 m l (F' l) hm1 w677183 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (w879386 l hl))
  have w140142 : ∀ l, l ≤ r₁ → ∀ n, w668408 E.w E.sc m n → E.w323743 m (E.v500975 (F l)) n := fun l hl n hn =>
    ⟨hm1, hmn, w677183, w094313.w918175 E (w249575 l hl), hn⟩
  have w026311 : ∀ l, l ≤ r₂ → ∀ n, w668408 E.w E.sc m n → E.w323743 m (E.v500975 (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, w677183, w094313.w918175 E (w879386 l hl), hn⟩
  have hAx : w668408 E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← w255491]
    exact hadm x
  have w771466 : w668408 E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have w279884 : ∀ z : w176697 x y, w668408 E.w E.sc m (E.P ^ e) := fun z => by
    rw [← hqz z.1 z.2.1]
    exact hadm z.1
  have w848249 : w668408 E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E w486294 m (r₁ + r₂) _ hm1 w677183 hmn hr w224482
  have w336877 : ∀ z, E.w323743 m (E.v500975 (F (t z).1)) (q z) := fun z => w140142 _ (hle z).1 _ (hadm z)
  have w157140 : ∀ z, E.w323743 m (E.v500975 (F' (t z).2)) (q z) := fun z => w026311 _ (hle z).2 _ (hadm z)
  have w516136 : ∀ z, E.w323743 m (v776592 (fun z => E.v500975 (F' (t z).2)) x y z) (q z) := by
    intro z
    simp only [v776592]
    split_ifs
    · exact w026311 _ (hle y).2 _ (hadm z)
    · exact w026311 _ (hle x).2 _ (hadm z)
    · exact w026311 _ (hle z).2 _ (hadm z)
  have w593734 := w532881.w195702 E hxy (fun z => E.v500975 (F (t z).1)) m q X w255491 hqz w513829 w336877
  have w362322 := w362694.w299198 E hxy (fun z => E.v500975 (F' (t z).2)) m q X
    (Function.update X x (E.w.w425505 1 (X x) fun o => (1 : 𝓞 L) * E.w.w623945 1 (X y) o)) w255491 hqz w513829 w157140
    (by
      rw [Function.update_self]
      exact w362694.w791607 E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  have w058641 := w532881.w195702 E hxy (v776592 (fun z => E.v500975 (F' (t z).2)) x y) m q X w255491 hqz w513829
    w516136
  have hsx : v776592 (fun z => E.v500975 (F' (t z).2)) x y x = E.v500975 (F' (t y).2) := by simp [v776592]
  have hsy : v776592 (fun z => E.v500975 (F' (t z).2)) x y y = E.v500975 (F' (t x).2) := by simp [v776592, hyx]
  have w240261 : (fun z : w176697 x y => v776592 (fun z => E.v500975 (F' (t z).2)) x y z.1) =
      fun z => E.v500975 (F' (t z.1).2) := by
    funext z
    simp [v776592, z.2.1, z.2.2]
  rw [hsx, hsy, w240261] at w058641
  rw [w593734, w362322, w058641]
  beta_reduce
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [w722735]
  have hs : ∀ τ₀ k₀ μ, E.v500975 (F' (t y).2) τ₀ k₀ μ ≤ E.v500975 (F' (t x).2) τ₀ k₀ μ := by
    rw [hax, hay]
    exact fun τ₀ k₀ μ => w362694.w566827 E (fun τ₁ j₃ => by
      rw [w504469]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E w371426 m (r₁ + r₂) e (E.v500975 (F (t x).1)) (E.v500975 (F (t y).1)) (E.v500975 (F' (t x).2))
    (E.v500975 (F' (t y).2)) (fun z => E.v500975 (F (t z.1).1)) (fun z => E.v500975 (F' (t z.1).2)) (w362694.w919042 w255491 (X x))
    (w362694.w919042 (hqz y hxy.symm) (X y)) (fun z => w362694.w919042 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr w795422 hs
    (w140142 _ (hle x).1 _ hAx) (w140142 _ (hle y).1 _ w771466) (w140142 _ (hle y).1 _ w848249)
    (w026311 _ (hle y).2 _ w771466) (w026311 _ (hle y).2 _ hAx) (w026311 _ (hle x).2 _ w771466)
    (w026311 _ (hle x).2 _ hAx) (w026311 _ (hle x).2 _ w848249)
    (fun z => w140142 _ (hle z.1).1 _ (w279884 z)) (fun z => w026311 _ (hle z.1).2 _ (w279884 z))
    (w887541 _ (hle x).1) (w887541 _ (hle y).1) (w717709 _ (hle y).2) (w717709 _ (hle x).2)
    (fun z => w887541 _ (hle z.1).1) (fun z => w717709 _ (hle z.1).2) hS hS2 w224482
    (w362694.w263571 E hxy q X w255491 hqz w513829)
  exact hfin

end w920300.w541013.w155638

end
