import P.M72197

open Filter

namespace w439130.w705092.v256363
open w439130.w705092.Order

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma w225261 (hW : w984691 W δ) (g : Γ) : w939607 W g g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [w939607, inv_mul_cancel]
  omega

private lemma w887416 (hW : w984691 W δ) (g : Γ) : w939607 W 1 g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [w939607, inv_one, one_mul]
  omega

private lemma w355863 (hW : w984691 W δ) (g : Γ) : w939607 W g 1 = 0 := by
  have h1 := hW.inv 1
  have h2 := hW.inv g
  simp only [inv_one] at h1
  simp only [w939607, mul_one]
  omega

private lemma w355808 (hW : w984691 W δ) (g h : Γ) : w939607 W h g = -w939607 W g h := by
  have h1 := hW.inv (g⁻¹ * h)
  simp only [mul_inv_rev, inv_inv] at h1
  simp only [w939607]
  omega

private lemma w480048 (hW : w984691 W δ) {a b c : Γ} (hab : w939607 W a b = 1)
    (hbc : w939607 W b c = 1) : w939607 W a c = 1 := by
  have ha : a ≠ 1 := by rintro rfl; rw [w887416 hW] at hab; omega
  have hc : c ≠ 1 := by rintro rfl; rw [w355863 hW] at hbc; omega
  have hab' : a ≠ b := by rintro rfl; rw [w225261 hW] at hab; omega
  have hbc' : b ≠ c := by rintro rfl; rw [w225261 hW] at hbc; omega
  have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
  have key : w939607 W a c = w939607 W a b + w939607 W b c - w939607 W (a⁻¹ * b) (a⁻¹ * c) := by
    simp only [w939607, e]
    ring
  by_cases hac : a = c
  · subst hac
    rw [w225261 hW, inv_mul_cancel, w355863 hW] at key
    omega
  · have hne1 : a⁻¹ * b ≠ 1 := fun h => hab' (inv_mul_eq_one.mp h)
    have hne2 : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
    have w350953 : a⁻¹ * b ≠ a⁻¹ * c := fun h => hbc' (mul_left_cancel h)
    rcases hW.unit a c ha hc hac with h | h
    · exact h
    · rcases hW.unit _ _ hne1 hne2 w350953 with h' | h' <;> omega

end Orientation

private lemma w481939 {d : ℕ} (S : Finset (Fin d)) : v394181 S ∈ v121055 S := by
  unfold v394181 v333374 v121055
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem w333227 : w822912 := by
  intro w645889 w338499 hchain d V _ _ ε S v h hS hoff r r' hr w519863
  have hW := w645889 d
  obtain ⟨-, w110546, w362492, -, hmul⟩ := w338499 d V ε v
  have w234599 := w481939 S
  obtain ⟨-, hch⟩ := hchain d V ε S v
  obtain ⟨hnc, -, w059894, w000881, -⟩ := hch h hS hoff
  have hD : ∀ g, v809484 ε v (v394181 S ^ r * g) = v809484 ε v (v394181 S ^ r) * v809484 ε v g := by
    intro g
    rw [(hmul _).1 g |>.2, w519863]
  have w939898 : ∀ k : ℕ, v380217 ε v (v394181 S ^ (r * k)) = v := by
    intro k
    induction k with
    | zero => simpa using w110546
    | succ k ih => rw [Nat.mul_succ, pow_add, ((hmul _).1 _).1, ih, w519863]
  have hS' : v394181 S ^ r * h ∈ v121055 S := mul_mem (pow_mem w234599 r) hS
  have w325487 : w932892 ε S v (v394181 S ^ r * h) := by
    intro n heq
    have e : v394181 S ^ n = v394181 S ^ r * v394181 S ^ (n - r) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      ring
    rw [e, hD, hD] at heq
    exact hoff (n - r) (mul_left_cancel heq)
  obtain ⟨-, -, -, -, w592256⟩ := hch _ hS' w325487
  have hx0 : v809484 ε v h ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, w362492] at this
  have hx1 : v809484 ε v (v394181 S ^ r * h) ≠ 1 := by
    have := w325487 0
    rwa [zpow_zero, w362492] at this
  have w721737 : v809484 ε v (v394181 S ^ r * h) ≠ v809484 ε v h := by
    intro heq
    rw [hD] at heq
    exact hnc ⟨r, hr, by simpa using heq⟩
  have step : ∀ k : ℕ, w939607 w077945 (v809484 ε v (v394181 S ^ (r * k) * h))
      (v809484 ε v (v394181 S ^ (r * (k + 1)) * h)) = w939607 w077945 (v809484 ε v h) (v809484 ε v (v394181 S ^ r * h)) := by
    intro k
    have := w592256 h hS hoff ((r * k : ℕ) : ℤ) v (by rw [zpow_natCast]; exact w939898 k)
    rwa [zpow_natCast, ← mul_assoc, ← pow_add, ← Nat.mul_succ] at this
  have w592514 : w939607 w077945 (v809484 ε v (v394181 S ^ r * h)) (v809484 ε v h) = 1 := by
    rcases hW.unit _ _ hx1 hx0 w721737 with h1 | h1
    · exact h1
    · exfalso
      have hlt : w939607 w077945 (v809484 ε v h) (v809484 ε v (v394181 S ^ r * h)) = 1 := by
        rw [w355808 hW] at h1; omega
      have w264725 : ∀ k : ℕ, w939607 w077945 (v809484 ε v h) (v809484 ε v (v394181 S ^ (r * (k + 1)) * h)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hlt
        | succ k ih => exact w480048 hW ih ((step (k + 1)).trans hlt)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (w000881 h)
      have h2 := hN (r * (N + 1)) (by nlinarith)
      have h3 := w264725 N
      rw [w355808 hW] at h2
      omega
  intro heq
  rcases Nat.eq_zero_or_pos r' with rfl | hr'
  · rw [pow_zero, mul_one] at heq
    rw [heq, w225261 hW] at w592514
    omega
  · have h2 := (w059894 r' hr').2
    rw [← heq, w355808 hW] at h2
    omega

end w439130.w705092.v256363
