import P.M33612

set_option autoImplicit false

namespace w018216.w052580
open Finset

variable {r m : ℕ}

theorem w364823 {f g : Fin r → ℝ} {k l : Fin r} (w794563 : k ≠ l) (h : ∀ x, x ≠ k → x ≠ l → f x = g x)
    (hle : ∑ x, f x ≤ ∑ x, g x) : f k + f l ≤ g k + g l := by
  have := Fintype.sum_eq_add (f := fun x => g x - f x) k l w794563 fun x hx => by rw [h x hx.1 hx.2, sub_self]
  rw [sum_sub_distrib] at this
  linarith

theorem v225764 {τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)} {D : Fin (m + 3) → Fin (m + 3) → ℝ}
    (w159613 : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), w174429 τ₀ D ≤ w174429 τ D) {k l : Fin r} (w794563 : k ≠ l) :
    D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inr l)) + D (τ₀ (.inl l)) (τ₀ (.inr k)) ∧
      D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inl l)) + D (τ₀ (.inr k)) (τ₀ (.inr l)) := by
  constructor
  · have := w364823 w794563 (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (w159613 ((Equiv.swap (.inr k) (.inr l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne] using this
  · have := w364823 w794563 (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (w159613 ((Equiv.swap (.inr k) (.inl l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne, w794563, w794563.symm] using this

theorem w866205 (hr : 5 ≤ r) (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) (D : Fin (m + 3) → Fin (m + 3) → ℝ) {κ Λ : ℝ} (hκ : 0 ≤ κ)
    (symm : ∀ i j, D i j = D j i) (diag : ∀ i j k, D i i ≤ D j k) (top : ∀ i j, D i j ≤ Λ)
    (w278090 : ∀ j, j ≠ 0 → D 0 j = Λ) (w664113 : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ)
    (w159613 : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), w174429 τ₀ D ≤ w174429 τ D)
    (w305471 : ∀ (k : Fin (m + 2)) j, j < k.succ → D k.succ (p k) ≤ D k.succ j)
    (hlo : lo.1 ≠ lo.2) (hhi : hi.1 ≠ 0 ∧ hi.2 ≠ 0) :
    -(32 * r ^ 4 * κ) ≤ v489398 τ₀ τ p hi lo D := by
  classical
  have hcard : (Fintype.card (Fin (m + 3) × Fin (m + 3)) : ℝ) * (2 * κ * (4 * r ^ 2)) = 32 * r ^ 4 * κ := by
    rw [Fintype.card_prod, Fintype.card_fin, ← v547014 τ]
    push_cast
    ring
  rw [← hcard]
  refine w721853 _ D (by linarith) (by positivity) (w800783 τ₀ τ p hi lo) top
    (fun t => w000174 (by omega) τ₀ τ p hi lo _ (fun _ _ => w397762 _ _) fun _ _ => w657864 _ _) ?_
  rintro t ht ⟨a, b, hab⟩ w938749
  have trans : ∀ {i j k}, D i j ≤ t → D j k ≤ t → D i k ≤ t := fun {i j k} h1 h2 =>
    (w938749 i k).resolve_right fun h => by linarith [w664113 i j k, max_le h1 h2]
  let s : Setoid (Fin (m + 3)) := ⟨fun i j => D i j ≤ t, fun i => (diag i a b).trans hab, fun h => by rwa [symm], trans⟩
  let S : Quotient s → Finset (Fin (m + 3)) := fun β => univ.filter fun i => Quotient.mk s i = β
  have hS : ∀ β i, i ∈ S β ↔ Quotient.mk s i = β := fun β i => by simp [S]
  have w660186 : ∀ {β i j}, i ∈ S β → j ∈ S β → D i j ≤ t := fun {β i j} hi hj =>
    Quotient.exact (s := s) (((hS β i).1 hi).trans ((hS β j).1 hj).symm)
  have w005232 : ∀ {β i j}, i ∈ S β → D i j ≤ t → j ∈ S β := fun {β i j} hi h =>
    (hS β j).2 ((Quotient.sound (s := s) h).symm.trans ((hS β i).1 hi))
  have hsum : (fun i j => v777704 t (D i j)) =
      ∑ β, fun i j => (if i ∈ S β then (1 : ℝ) else 0) * (if j ∈ S β then 1 else 0) := by
    funext i j
    simp only [Finset.sum_apply, hS, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, v777704]
    exact if_congr ⟨fun h => (Quotient.sound (s := s) h).symm, fun h => Quotient.exact (s := s) h.symm⟩ rfl rfl
  rw [hsum, map_sum]
  refine sum_nonpos fun β _ => w643238 hr τ₀ τ p hi lo (S β) (fun k l hk hl => ?_)
    (fun k hk j hj hlt => w005232 hk ((w305471 k j hlt).trans (w660186 hk hj))) (fun h0 j hj => ?_) hlo hhi
  · by_contra w794563
    have key : ∀ u u' v v', u ∈ S β → u' ∉ S β → v ∈ S β → v' ∉ S β → D u v + D u' v' < D u u' + D v v' := by
      intro u u' v v' hu hu' w573381 hv'
      have h1 := (w938749 u u').resolve_left fun h => hu' (w005232 hu h)
      have h2 := (w938749 v v').resolve_left fun h => hv' (w005232 w573381 h)
      have h3 := w660186 hu w573381
      have h4 := w664113 u' u v'
      have h5 := w664113 u v v'
      rw [symm u' u] at h4
      rw [max_eq_right (by linarith)] at h5
      rcases le_total (D u u') (D u v') with h | h
      · rw [max_eq_right h] at h4; linarith
      · rw [max_eq_left h] at h4; linarith
    obtain ⟨e1, e2⟩ := v225764 w159613 w794563
    by_cases h1 : τ₀ (.inl k) ∈ S β <;> by_cases h2 : τ₀ (.inl l) ∈ S β
    · linarith [key _ (τ₀ (.inr k)) _ (τ₀ (.inr l)) h1 (by tauto) h2 (by tauto)]
    · linarith [key _ (τ₀ (.inr k)) (τ₀ (.inr l)) _ h1 (by tauto) (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
    · linarith [key (τ₀ (.inr k)) _ _ (τ₀ (.inr l)) (by tauto) h1 h2 (by tauto), symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr k)) (τ₀ (.inl k))]
    · linarith [key (τ₀ (.inr k)) _ (τ₀ (.inr l)) _ (by tauto) h1 (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl k)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
  · by_contra hj0
    linarith [w660186 h0 hj, w278090 j hj0]

end w018216.w052580
