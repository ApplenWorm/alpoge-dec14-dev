import P.M72197

namespace w439130.w705092.v256363.w978615
open w439130.w705092.Order

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk

variable (hW : w014962) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma w535778 (v : V) (g h : Order.v895175 (d + 2)) :
    v380217 ε v (g * h) = v380217 ε (v380217 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

lemma w109467 (v : V) (g h : Order.v895175 (d + 2)) :
    v809484 ε v (g * h) = v809484 ε v g * v809484 ε (v380217 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

lemma w883942 (v : V) : v380217 ε v 1 = v := (hW d V ε v).2.1

lemma w329541 (v : V) : v809484 ε v 1 = 1 := (hW d V ε v).2.2.1

lemma w148151 (v : V) (g : Order.v895175 (d + 2)) : v380217 ε v (v809484 ε v g) = v380217 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

lemma w736733 (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V) (g : Order.v895175 (d + 2)) :
    v380217 ε v (g ^ m) = v := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul]
  induction k with
  | zero => simp [w883942 hW ε]
  | succ k ih => rw [pow_succ, w535778 hW ε, ih, ((hW d V ε v).2.2.2.2 g).2.2.2.2.1]

lemma w151490 (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V)
    (g : Order.v895175 (d + 2)) : v380217 ε v (g ^ m)⁻¹ = v := by
  have h := w535778 hW ε v (g ^ m)⁻¹ (g ^ m)
  rw [inv_mul_cancel, w883942 hW ε, w736733 hW ε m hm] at h
  exact h.symm

lemma w728856 (u : V) (z x y w : Order.v895175 (d + 2)) (hz : v380217 ε u z = u)
    (h : v809484 ε u x = v809484 ε u y) : v809484 ε u (z * x * w) = v809484 ε u (z * y * w) := by
  have he : v380217 ε u x = v380217 ε u y := by
    rw [← w148151 hW ε u x, h, w148151 hW ε u y]
  rw [mul_assoc, mul_assoc, w109467 hW ε u z (x * w), w109467 hW ε u z (y * w), hz,
    w109467 hW ε u x, w109467 hW ε u y, h, he]

end Walk

lemma w481939 (S : Finset (Fin (d + 2))) : v394181 S ∈ v121055 S := by
  unfold v394181 v333374 v121055
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

section w722607

variable (hC : v635669)
include hC

lemma w722404 (a b : Order.v895175 (d + 2)) (h : w939607 w077945 a b = 1) :
    a ≠ 1 ∧ b ≠ 1 := by
  have h1 : w077945 (1 : Order.v895175 (d + 2)) = 0 := by
    have := (hC d).inv 1
    rw [inv_one] at this
    omega
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · subst ha
    simp [w939607, h1] at h
  · subst hb
    simp only [w939607, mul_one, h1, (hC d).inv] at h
    omega

end w722607

section w868061

variable (hC : v635669)
include hC

lemma w329971 : w077945 (1 : Order.v895175 (d + 2)) = 0 := by
  have h := (hC d).inv 1
  rw [inv_one] at h
  linarith

lemma w018722 (a b : Order.v895175 (d + 2)) : w939607 w077945 a b = -w939607 w077945 b a := by
  have h := (hC d).inv (b⁻¹ * a)
  rw [mul_inv_rev, inv_inv] at h
  unfold w939607
  linarith

lemma w097058 (a : Order.v895175 (d + 2)) : w939607 w077945 a a = 0 := by
  unfold w939607
  rw [inv_mul_cancel, w329971 hC]
  ring

lemma w887416 (b : Order.v895175 (d + 2)) : w939607 w077945 1 b = 0 := by
  unfold w939607
  rw [inv_one, one_mul, w329971 hC]
  ring

lemma w355863 (a : Order.v895175 (d + 2)) : w939607 w077945 a 1 = 0 := by
  rw [w018722 hC, w887416 hC, neg_zero]

lemma w998887 (a b : Order.v895175 (d + 2)) :
    w939607 w077945 a b ≤ 1 ∧ -1 ≤ w939607 w077945 a b := by
  by_cases ha : a = 1
  · subst ha; rw [w887416 hC]; omega
  by_cases hb : b = 1
  · subst hb; rw [w355863 hC]; omega
  by_cases hab : a = b
  · subst hab; rw [w097058 hC]; omega
  rcases (hC d).unit a b ha hb hab with h | h <;> omega

omit hC in
lemma w651435 (x y z : Order.v895175 (d + 2)) :
    w939607 w077945 x y + w939607 w077945 y z = w939607 w077945 x z + w939607 w077945 (x⁻¹ * y) (x⁻¹ * z) := by
  unfold w939607
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]
  ring

lemma w480048 {x y z : Order.v895175 (d + 2)} (h₁ : w939607 w077945 x y = 1)
    (h₂ : w939607 w077945 y z = 1) : w939607 w077945 x z = 1 := by
  have h := w651435 x y z
  have b₁ := w998887 hC x z
  have b₂ := w998887 hC (x⁻¹ * y) (x⁻¹ * z)
  omega

end w868061

section Boundary

variable (hW : w014962) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma w498426 (u : V) (x : Order.v895175 (d + 2)) (h : v380217 ε u x = u) :
    v380217 ε u x⁻¹ = u := by
  have := w535778 hW ε u x x⁻¹
  rw [mul_inv_cancel, w883942 hW ε, h] at this
  exact this.symm

lemma w212061 (S : Finset (Fin (d + 2))) (u : V) (j : ℤ) (y : Order.v895175 (d + 2))
    (hz : v380217 ε u (v394181 S ^ j) = u) (hy : w932892 ε S u y) : w932892 ε S u (v394181 S ^ j * y) := by
  intro n hn
  apply hy (n - j)
  have hz' := w498426 hW ε u _ hz
  have := w728856 hW ε u (v394181 S ^ j)⁻¹ _ _ 1 hz' hn
  rw [mul_one, mul_one, inv_mul_cancel_left, ← zpow_neg, ← zpow_add] at this
  rw [this, neg_add_eq_sub]

lemma w603214 {m : ℕ} (hm : (Fintype.card V).factorial ∣ m) (S : Finset (Fin (d + 2)))
    (u : V) (y : Order.v895175 (d + 2)) (hy : w932892 ε S u y) : w932892 ε S u (y * v394181 S ^ m) := by
  intro n hn
  apply hy (n - m)
  have hE : v380217 ε u (y * v394181 S ^ m) = v380217 ε u (v394181 S ^ n) := by
    rw [← w148151 hW ε u, hn, w148151 hW ε u]
  have hsplit : v394181 S ^ n = v394181 S ^ (n - m) * v394181 S ^ m := by
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel]
  rw [hsplit, w109467 hW ε, w109467 hW ε] at hn
  rw [hsplit, w535778 hW ε, w535778 hW ε, w736733 hW ε m hm,
    w736733 hW ε m hm] at hE
  rw [hE] at hn
  exact mul_right_cancel hn

end Boundary

lemma w966122 (hC : v635669) (hW : w014962) (w436837 : v887503)
    (ε : Fin (d + 2) → Sym2 V) (m : ℕ) (hm : (Fintype.card V).factorial ∣ m)
    (S : Finset (Fin (d + 2))) (u : V) (r : Order.v895175 (d + 2)) (hr : r ∈ v121055 S) :
    v809484 ε u ((v394181 S ^ m)⁻¹ * r * v394181 S ^ m) = v809484 ε u r ∨
      w939607 w077945 (v809484 ε u r) (v809484 ε u ((v394181 S ^ m)⁻¹ * r * v394181 S ^ m)) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · left
    simp
  have hcu : v380217 ε u (v394181 S ^ m) = u := w736733 hW ε m hm u _
  have w904270 : v380217 ε u (v394181 S ^ m)⁻¹ = u := w151490 hW ε m hm u _
  have w234599 : v394181 S ∈ v121055 S := w481939 S
  have w351207 : ∀ k : ℕ, v394181 S ^ k ∈ v121055 S := fun k => pow_mem w234599 k
  by_cases hoff : w932892 ε S u r
  swap
  · left
    simp only [w932892, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    rw [w728856 hW ε u _ _ _ _ w904270 hn]
    have : (v394181 S ^ m)⁻¹ * v394181 S ^ n * v394181 S ^ m = v394181 S ^ n := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      ring
    rw [this, hn]
  right
  have w616528 : v380217 ε u (v394181 S ^ (m : ℤ)) = u := by rw [zpow_natCast]; exact hcu
  have w317017 : ∀ y, w932892 ε S u y → w932892 ε S u (v394181 S ^ m * y) := fun y hy => by
    have := w212061 hW ε S u (m : ℤ) y w616528 hy
    rwa [zpow_natCast] at this
  have w007716 : w932892 ε S u (r * v394181 S ^ m) := w603214 hW ε hm S u r hoff
  have w453135 : ∀ k : ℕ, w932892 ε S u (v394181 S ^ (m * k) * r) ∧ v394181 S ^ (m * k) * r ∈ v121055 S := by
    intro k
    induction k with
    | zero => simpa using ⟨hoff, hr⟩
    | succ k ih =>
      rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
      exact ⟨w317017 _ ih.1, mul_mem (w351207 m) ih.2⟩
  have hchain := (w436837 d V ε S u).2 r hr hoff
  have hconj : ∀ g h, g ∈ v121055 S → w932892 ε S u g → h ∈ v121055 S → w932892 ε S u h → ∀ n : ℤ,
      v380217 ε u (v394181 S ^ n) = u → w939607 w077945 (v809484 ε u (v394181 S ^ n * g))
        (v809484 ε u (v394181 S ^ n * h)) = w939607 w077945 (v809484 ε u g) (v809484 ε u h) :=
    fun g h hg w730512 hh w638113 n hn => ((w436837 d V ε S u).2 h hh w638113).2.2.2.2 g hg w730512 n u hn
  have w462571 : ∀ k : ℕ, v394181 S ^ (m * (k + 1)) * r = v394181 S ^ (m : ℤ) * (v394181 S ^ (m * k) * r) := by
    intro k
    rw [zpow_natCast, ← mul_assoc, ← pow_add, show m + m * k = m * (k + 1) by ring]
  have w424931 : ∀ k : ℕ, w939607 w077945 (v809484 ε u (v394181 S ^ (m * k) * r))
      (v809484 ε u (v394181 S ^ (m * (k + 1)) * r)) = w939607 w077945 (v809484 ε u r) (v809484 ε u (v394181 S ^ m * r)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [w462571 k, w462571 (k + 1), hconj _ _ (w453135 k).2 (w453135 k).1 (w453135 (k + 1)).2 (w453135 (k + 1)).1 _ w616528, ih]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hchain.2.2.2.1 r)
  have w965006 := hN (m * (N + 1)) (by nlinarith)
  have hr1 : v809484 ε u r ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, w329541 hW ε] at this
  have w204769 : v809484 ε u (v394181 S ^ m * r) ≠ 1 := by
    have := w317017 r hoff 0
    rwa [zpow_zero, w329541 hW ε] at this
  have w266882 : w939607 w077945 (v809484 ε u (v394181 S ^ m * r)) (v809484 ε u r) = 1 := by
    rcases (w998887 hC (v809484 ε u r) (v809484 ε u (v394181 S ^ m * r))) with ⟨hb1, hb2⟩
    by_cases hs1 : w939607 w077945 (v809484 ε u r) (v809484 ε u (v394181 S ^ m * r)) = 1
    · exfalso
      have w264725 : ∀ k : ℕ, w939607 w077945 (v809484 ε u r) (v809484 ε u (v394181 S ^ (m * (k + 1)) * r)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hs1
        | succ k ih => exact w480048 hC ih ((w424931 (k + 1)).trans hs1)
      have := w264725 N
      rw [w018722 hC, w965006] at this
      omega
    by_cases hs0 : w939607 w077945 (v809484 ε u r) (v809484 ε u (v394181 S ^ m * r)) = 0
    · exfalso
      have heq : v809484 ε u r = v809484 ε u (v394181 S ^ m * r) := by
        by_contra w713276
        rcases (hC d).unit _ _ hr1 w204769 w713276 with h | h <;> omega
      have w264725 : ∀ k : ℕ, v809484 ε u (v394181 S ^ (m * k) * r) = v809484 ε u r := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
          have := w728856 hW ε u (v394181 S ^ m) _ _ 1 hcu ih
          rw [mul_one, mul_one] at this
          rw [this, heq]
      rw [w264725, w097058 hC] at w965006
      omega
    rw [w018722 hC]
    omega
  have w319936 := (hchain.2.2.1 m hm0).2
  have w208364 := w480048 hC w266882 w319936
  have hfin := hconj (v394181 S ^ m * r) (r * v394181 S ^ m) (mul_mem (w351207 m) hr) (w317017 r hoff)
    (mul_mem hr (w351207 m)) w007716 (-(m : ℤ)) (by rw [zpow_neg, zpow_natCast]; exact w904270)
  rw [zpow_neg, zpow_natCast, inv_mul_cancel_left, ← mul_assoc] at hfin
  rw [hfin]
  exact w208364

end w439130.w705092.v256363.w978615
