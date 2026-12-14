module

public import P.M84343

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.w163961
open w357961 w357961.w080701 w883580.Field w004462

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q w166199 n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (w166199 α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

private theorem w470672 {m a b x y : ℕ} (hm : 0 < m) (hx : x < m) (hy : y < m)
    (he : a * m + x = b * m + y) : a = b ∧ x = y := by
  have h1 : (a * m + x) / m = (b * m + y) / m := by rw [he]
  have h2 : (a * m + x) % m = (b * m + y) % m := by rw [he]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * m), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

private theorem w254211 {m k a x : ℕ} (ha : a < k) (hx : x < m) : a * m + x < k * m := by
  have h1 : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
  nlinarith

private theorem w085571 {N a b : ℕ} (ha : a < N) (hb : b < N)
    (he : (a : ZMod N) = (b : ZMod N)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he

private theorem w878480 {k m N : ℕ} [NeZero k] [NeZero m] (hN : k * m ≤ N) {a a' : ZMod k}
    {l l' : ZMod m} (he : ((a.val * m + l.val : ℕ) : ZMod N) = ((a'.val * m + l'.val : ℕ) : ZMod N)) :
    a = a' ∧ l = l' := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have := w085571 (lt_of_lt_of_le (w254211 a.val_lt l.val_lt) hN)
    (lt_of_lt_of_le (w254211 a'.val_lt l'.val_lt) hN) he
  obtain ⟨h1, h2⟩ := w470672 hm l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem w930982 (X : w131897 → ∀ α, w778835 D (q α)) (Rx : w131897 → ∀ α, Γ α)
    (U : w131897 → ∀ α, w778835 D (w166199 α)) (V₀ : w131897 → ∀ _ : ι, w778835 D (h ^ 2)) (H : w131897 → ∀ _ : ι, w778835 D h)
    (Lt : w131897 → ∀ α, w778835 D (n α)) (Y₀ : w131897 → ∀ α, w778835 D (n α))
    (w573381 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H Lt))) Y₀))) :
    w369767 (fun ω α => (X ω α, w205727 (fun _ => h) n H Lt Y₀ ω α)) := by
  let f : ((∀ α, w778835 D (q α)) × (∀ α, Γ α)) × (((∀ α, w778835 D (w166199 α)) × ((∀ _ : ι, w778835 D (h ^ 2)) ×
      ((∀ _ : ι, w778835 D h) × (∀ α, w778835 D (n α))))) × (∀ α, w778835 D (n α))) →
      (∀ α, w778835 D (q α) × w778835 D (h * n α)) × ((∀ α, Γ α) × ((∀ α, w778835 D (w166199 α)) ×
        ((∀ _ : ι, w778835 D (h ^ 2)) × (∀ α, w778835 D (n α))))) := fun p =>
    (fun α => (p.1.1 α, fun j => (((p.2.1.2.2.1 α j).val * n α + (p.2.1.2.2.2 α j).val : ℕ) :
        ZMod (h * n α)) - (((p.2.2 α j).val : ℕ) : ZMod (h * n α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, w340883, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', w483201, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, w920957, hy⟩ := he
      subst hr hu w920957 hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        have w766485 : ∀ j, hh α j = hh' α j ∧ l α j = l' α j := fun j =>
          w878480 le_rfl (sub_left_inj.1 (congrFun e.2 j))
        exact ⟨e.1, funext fun j => (w766485 j).1, funext fun j => (w766485 j).2⟩
      have hx : x = x' := funext fun α => (k α).1
      have w502788 : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx w502788 hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact w063112.w812984 (w063112.w523873 w573381 (Equiv.ofBijective f hf))

theorem w160575 {U : w131897 → ∀ α, w778835 D (w166199 α)} {V₀ : w131897 → ∀ _ : ι, w778835 D (h ^ 2)}
    {H : w131897 → ∀ _ : ι, w778835 D h} {Lt : w131897 → ∀ α, w778835 D (n α)} (hG : w369767 (v908891 U (v908891 V₀ (v908891 H Lt)))) :
    w369767 fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (h ^ 2))).val * n α + (Lt ω α j).val : ℕ) :
      ZMod (n α * h ^ 2)) := by
  let f : ((∀ α, w778835 D (w166199 α)) × ((∀ _ : ι, w778835 D (h ^ 2)) × ((∀ _ : ι, w778835 D h) ×
      (∀ α, w778835 D (n α))))) → (∀ α, w778835 D (n α * h ^ 2)) × ((∀ α, w778835 D (w166199 α)) × (∀ _ : ι, w778835 D h)) :=
    fun p => (fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (h ^ 2))).val * n α +
      (p.2.2.2 α j).val : ℕ) : ZMod (n α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, w502788⟩ := he
      subst hu w502788
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        obtain ⟨h1, h2⟩ := w878480 (mul_comm (h ^ 2) (n α)).le e1
        exact ⟨add_right_cancel h1, h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => funext fun j => (key α j).1, trivial,
        funext fun α => funext fun j => (key α j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact w063112.w812984 (w063112.w523873 hG (Equiv.ofBijective f hf))

end w883580.Field.w163961
