module
public import P.M63944
public import P.M98836

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w973670
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w696642

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem w522214 {s M : ℕ} [NeZero M] (hs : s ∣ M) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne M (Nat.eq_zero_of_zero_dvd (h ▸ hs))

private theorem w352327 {s N N₁ : ℕ} [NeZero N₁] [NeZero (N₁ / s)] (hs₁ : s ∣ N₁) (x : w778835 D N)
    (r : w778835 D (N₁ / s)) (j : D) : (w888436 s x r j).val = (x j).val % s + s * (r j).val := by
  have hs0 : 0 < s := w522214 hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by omega)

private theorem w007506 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : w778835 D N × w778835 D (N₁ / s) => (w888436 s p.1 p.2, w839420 s p.1 p.2) := by
  have hs0 : 0 < s := w522214 hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have em : ∀ j, (x j).val % s = (x' j).val % s := by
      intro j
      have e1 := congrArg (fun y => (y j).val % s) h1
      simpa only [w352327 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using e1
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      simp only [w352327 hs₁, em j] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have w227885 : r = r' := funext hr
    subst w227885
    have hx : ∀ j, x j = x' j := by
      intro j
      have e2 := congrFun h2 j
      simp only [w839420, sub_left_inj] at e2
      have hb : ∀ y : w778835 D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have w644468 := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at w644468
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em j, w644468]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [w778835, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem w776918 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)]
    (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i) :
    Function.Bijective fun p : (∀ i, w778835 D (N i)) × (∀ i, w778835 D (N₁ i / s)) =>
      ((fun i => (w888436 s (p.1 i) (p.2 i) : w778835 D (N₁ i))),
        (fun i => (w839420 s (p.1 i) (p.2 i) : w778835 D (N i / s)))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨t, r⟩ ⟨t', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hi : ∀ i, (t i, r i) = (t' i, r' i) := fun i =>
      (w007506 (D := D) (hs i).1 (hs i).2).1
        (Prod.ext (congrFun h1 i) (congrFun h2 i))
    exact Prod.ext (funext fun i => (Prod.mk.inj (hi i)).1) (funext fun i => (Prod.mk.inj (hi i)).2)
  · have hc : ∀ i, Fintype.card (w778835 D (N i)) * Fintype.card (w778835 D (N₁ i / s)) =
        Fintype.card (w778835 D (N₁ i)) * Fintype.card (w778835 D (N i / s)) := fun i => by
      rw [← Fintype.card_prod, ← Fintype.card_prod]
      exact Fintype.card_of_bijective (w007506 (D := D) (hs i).1 (hs i).2)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
      Fintype.card_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hc i

theorem w916012 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, w131897 → w778835 D (N i)} {R : ∀ i, w131897 → w778835 D (N₁ i / s)}
    (h : w369767 (v908891 (fun o i => T i o) (fun o i => R i o))) :
    w369767 (v908891 (fun o i => (w888436 s (T i o) (R i o) : w778835 D (N₁ i)))
      (fun o i => (w839420 s (T i o) (R i o) : w778835 D (N i / s)))) := by
  exact w063112.w523873 h (Equiv.ofBijective _ (w776918 (D := D) s N N₁ hs))

theorem w533177 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, w131897 → w778835 D (N i)} {R : ∀ i, w131897 → w778835 D (N₁ i / s)} {Θ : Type} [Fintype Θ] (V : w131897 → Θ)
    (h : w369767 (v908891 V (v908891 (fun o i => T i o) (fun o i => R i o)))) :
    w369767 (v908891 V (v908891 (fun o i => (w888436 s (T i o) (R i o) : w778835 D (N₁ i)))
      (fun o i => (w839420 s (T i o) (R i o) : w778835 D (N i / s))))) := by
  exact w063112.w523873 h
    (Equiv.prodCongr (Equiv.refl Θ) (Equiv.ofBijective _ (w776918 (D := D) s N N₁ hs)))

end w883580.Field.v690086.w993584.w973670
