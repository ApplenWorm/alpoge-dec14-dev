import P.M94889

namespace w439130.w705092.w494574.w459383
open v256363

section Circular

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma w551348 (hW : Order.w984691 W δ) (a b : Γ) : Order.w939607 W b a = -Order.w939607 W a b := by
  have h := hW.inv (a⁻¹ * b)
  rw [mul_inv_rev, inv_inv] at h
  unfold Order.w939607
  linarith

private lemma w480048 (hW : Order.w984691 W δ) {a b c : Γ} (hab : Order.w939607 W a b = 1)
    (hbc : Order.w939607 W b c = 1) : Order.w939607 W a c = 1 := by
  have h1 : W 1 = 0 := by
    have h := hW.inv 1
    rw [inv_one] at h
    omega
  have ha : a ≠ 1 := by
    rintro rfl
    simp [Order.w939607, h1] at hab
  have hb : b ≠ 1 := by
    rintro rfl
    simp [Order.w939607, h1] at hbc
  have hc : c ≠ 1 := by
    rintro rfl
    simp [Order.w939607, h1, hW.inv] at hbc
  have hab' : a ≠ b := by
    rintro rfl
    simp [Order.w939607, h1] at hab
  have hbc' : b ≠ c := by
    rintro rfl
    simp [Order.w939607, h1] at hbc
  have hac : a ≠ c := by
    rintro rfl
    have := w551348 hW a b
    omega
  have key : Order.w939607 W a c = Order.w939607 W a b + Order.w939607 W b c - Order.w939607 W (a⁻¹ * b) (a⁻¹ * c) := by
    have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
    unfold Order.w939607
    rw [e]
    ring
  have h2 := hW.unit (a⁻¹ * b) (a⁻¹ * c) (fun e => hab' (inv_mul_eq_one.mp e))
    (fun e => hac (inv_mul_eq_one.mp e)) (fun e => hbc' (mul_left_cancel e))
  have h3 := hW.unit a c ha hc hac
  omega

private lemma w233170 (hW : Order.w984691 W δ) {a b c : Γ} (h1 : a = b ∨ Order.w939607 W a b = 1)
    (h2 : b = c ∨ Order.w939607 W b c = 1) : a = c ∨ Order.w939607 W a c = 1 := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact Or.inl rfl
  · exact Or.inr h2
  · exact Or.inr h1
  · exact Or.inr (w480048 hW h1 h2)

private lemma w205128 {G : Type} [Group G] (hW : Order.w984691 W δ) (f : G → Γ)
    (l : List (MulAut G)) (hl : ∀ ψ ∈ l, ∀ g, f g = f (ψ g) ∨ Order.w939607 W (f g) (f (ψ g)) = 1)
    (g : G) : f g = f (l.prod g) ∨ Order.w939607 W (f g) (f (l.prod g)) = 1 := by
  induction l generalizing g with
  | nil => exact Or.inl (by simp)
  | cons ψ t ih =>
    rw [List.prod_cons, MulAut.mul_apply]
    exact w233170 hW (ih (fun ψ' hψ' => hl ψ' (List.mem_cons_of_mem _ hψ')) g)
      (hl ψ (by simp) (t.prod g))

end Circular

theorem w804585 : w969295 := by
  intro w395860 hO d V _ _ ε m col φ l hm hdvd hmono hφ hl hfix i v
  have hC := w395860.w957958
  have hW := w395860.w631696
  have hN := w395860.w499007
  have hF := w395860.w231779
  by_contra w005232
  obtain ⟨h, w659220, hoff⟩ := hO d V ε (v108763 col i) v w005232
  have step : ∀ ψ : MulAut (Order.v895175 (d + 2)), (∃ col', Monotone col' ∧ w670651 col' m ψ) → ∀ g,
      v809484 ε v g = v809484 ε v (ψ g) ∨ Order.w939607 Order.w077945 (v809484 ε v g) (v809484 ε v (ψ g)) = 1 := by
    rintro ψ ⟨col', w464507, hψ⟩ g
    rcases (hF d V ε m col' ψ hdvd w464507 hψ v g).2 with e | e
    · exact Or.inl e.symm
    · exact Or.inr e
  have w569650 : v809484 ε v (φ h) = v809484 ε v h := by
    have e := hfix v h
    rw [MulAut.mul_apply] at e
    rcases step φ ⟨col, hmono, hφ⟩ h with e1 | e1
    · exact e1.symm
    · rcases w205128 (hC d) (v809484 ε v) l (fun ψ hψ => step ψ (hl ψ hψ)) (φ h) with e2 | e2
      · rw [e] at e2
        exact e2
      · rw [e] at e2
        have := w551348 (hC d) (v809484 ε v h) (v809484 ε v (φ h))
        omega
  have hconj : ∀ g ∈ v121055 (v108763 col i),
      φ g = (Order.v394181 (v108763 col i) ^ m)⁻¹ * g * Order.v394181 (v108763 col i) ^ m := by
    intro g hg
    unfold v121055 at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hb : v108763 col j = v108763 col i := by
        simp only [v108763, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
        ext k
        simp [v108763, hj]
      rw [hφ j, hb]
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]; group
    | inv x _ hx => rw [map_inv, hx]; group
  have w462571 : ∀ (y : Order.v895175 (d + 2)) (n : ℕ), v380217 ε v y = v → v380217 ε v (y ^ n) = v := by
    intro y n hy
    induction n with
    | zero => simpa using (hW d V ε v).2.1
    | succ n ih => rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 y).1, ih, hy]
  have hx : v380217 ε v (Order.v394181 (v108763 col i) ^ m) = v := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul]
    exact w462571 _ k ((hW d V ε v).2.2.2.2 _).2.2.2.2.1
  have w758933 : ∀ g, v809484 ε v (Order.v394181 (v108763 col i) ^ m * g) =
      v809484 ε v (Order.v394181 (v108763 col i) ^ m) * v809484 ε v g := by
    intro g
    rw [(((hW d V ε v).2.2.2.2 _).1 g).2, hx]
  refine hN d V ε (v108763 col i) v h w659220 hoff m m hm hx ?_
  rw [w758933, ← w569650, hconj h w659220, ← w758933]
  congr 1
  group

end w439130.w705092.w494574.w459383
