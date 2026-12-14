module

public import P.M31302

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)

theorem w120041 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (X v)] {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → v297605} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → v297605),
      G.val (w156992 T y) + c * w844658 k - C * w844658 k ^ 2 ≤
        G.val (w156992 (w598649 T A) fun p => y p.1 + k p.2)) :
    w449557 G T y c := by
  intro A _ _ _ k
  have h0 : G.val (w156992 (w598649 T A) fun p => y p.1) ≤ G.val (w156992 T y) := by
    rw [w901070, w814000]
    exact w820066 G _ fun p => Or.inr ⟨p.1, rfl, le_rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 < C * w844658 k ^ 2 + 1 := by positivity
  obtain ⟨τ, w551961, hτ1, w357381⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (C * w844658 k ^ 2 + 1) ≤ ε :=
    ⟨_, lt_min one_pos (div_pos hε hD), min_le_left _ _, (le_div_iff₀ hD).1 (min_le_right _ _)⟩
  have w144612 := (G.v851777 (w598649 T A)).2 (Set.mem_univ fun p : V × A => y p.1)
    (Set.mem_univ fun p : V × A => y p.1 + k p.2) (sub_nonneg.2 hτ1) w551961.le (sub_add_cancel 1 τ)
  have hy : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
      fun p => y p.1 + τ • k p.2 := by
    funext p; simp only [Pi.add_apply, Pi.smul_apply]; module
  simp only [hy, smul_eq_mul] at w144612
  have hk := h A fun a => τ • k a
  rw [w200280 k w551961.le] at hk
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hτ1)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem w409918 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (w156992 T (w892039 ξ L)) ≤ (L - 1) * w539481 T (.inl true) + w539481 T (.inl false) +
      w740093 T ξ + w539481 T (.inl false) * Y ^ 2 / 4 := by
  have hy : Function.update (w892039 ξ 1) (.inl true) !₂[0, L] = w892039 ξ L := by
    funext v; rcases v with (_ | _) | e <;> simp [w892039]
  classical
  have hm := G.move T (w892039 ξ 1) (.inl true) !₂[0, L]
    {a : X (.inl true) | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
  have hd : dist (w892039 ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [w892039, Fin.sum_univ_two]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hy, G.w749239, hd] at hm
  change _ ≤ _ + w539481 T (.inl true) * (L - 1) at hm
  have w660186 := w431890 h G one_pos
  norm_num at w660186
  linarith

private theorem w379565 (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (w156992 T (w892039 ξ L)) ≤
      η * G.val (w156992 T (w892039 ξ (L / 2))) + L / 2 * G.val (w156992 T (w892039 ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by linarith
  have w144612 := (G.v851777 T).2 (Set.mem_univ (w892039 ξ (L / 2)))
    (Set.mem_univ (w892039 ξ (L + η))) (div_nonneg hη hs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ L / 2) hs.le) (by field_simp <;> ring)
  have hy : (η / (L / 2 + η)) • w892039 ξ (L / 2) +
      (L / 2 / (L / 2 + η)) • w892039 ξ (L + η) = w892039 ξ L := by
    funext v; ext i
    rcases v with (_ | _) | e <;> fin_cases i <;> simp [w892039] <;> field_simp <;> ring
  simp only [hy, smul_eq_mul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at w144612
  linarith

section sum
variable (h : w462933 T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (w152338 : w539481 T (.inl false) ≤ w539481 T (.inl true) + δ) (hQ : ∀ s, w539481 T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * w539481 T (.inl true) + w740093 T ξ - D ≤ G.val (w156992 T (w892039 ξ L)))
include h hL hQ hf

include w152338 in
private theorem w913208 {η : ℝ} (hη : 0 ≤ η) :
    G.val (w156992 T (w892039 ξ L)) + (w539481 T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (w156992 T (w892039 ξ (L + η))) := by
  have hc := w379565 (T := T) (ξ := ξ) (L := L) G (by linarith) hη
  have ho := w409918 h G (L := L / 2) (by linarith)
  have e : L / 2 * (2 * ((D + δ + Q / 4) / L)) * η = (D + δ + Q / 4) * η := by
    field_simp <;> ring
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < L / 2)
  nlinarith [hQ false]

private theorem w765724 (w307765 : 0 ≤ Q) :
    w539481 T (.inl true) - (D + Q / 8) / L ≤ w539481 T (.inl false) := by
  have w262360 : 0 < L := by linarith
  have hi := w431890 h G w262360
  have h1 : w539481 T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [hQ false, mul_nonneg (sub_nonneg.2 hL) w307765]
  by_contra hc
  have := mul_lt_mul_of_pos_left (not_le.1 hc) w262360
  linarith [div_mul_cancel₀ (D + Q / 8) w262360.ne']

include w152338 in
private theorem w614115 (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A]
    {k : A → v297605} {q : A} {ϖ : ℝ} (hk : w225498 k q ϖ) (w800715 : ∃ a, k a 1 = 0) :
    G.val (w156992 T (w892039 ξ L)) + (w539481 T (.inl true) - 4 * (D + δ + Q) / L) * w844658 k -
        w539481 T (.inl true) / L * w844658 k ^ 2 ≤
      G.val (w156992 (w598649 T A) fun p => w892039 ξ L p.1 + k p.2) := by
  obtain ⟨a, ha⟩ := w800715
  obtain ⟨b, hb⟩ := hk.left
  have w262360 : 0 < L := by linarith
  have ho := w783136 T (.inl true)
  have w307765 := (mul_nonneg ho (sq_nonneg Y)).trans (hQ true)
  have hV := w680041 k
  have hd : ∀ i j n, k i n - k j n ≤ w844658 k := fun i j n => by
    rw [w661398]
    exact (le_abs_self _).trans ((PiLp.dist_apply_le _ _ n).trans
      (w976448 (Set.finite_range k).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))
  have w929182 : k q 1 ≤ w844658 k := by linarith [hd q a 1]
  have w233598 : ϖ ≤ w844658 k := by linarith [hd q b 0, hk.right]
  have hwV : w292643 k ≤ w844658 k := by linarith [w762423 k, w445381 k q, (hk.box q).2.2]
  have w931733 : (w528716 k + w292643 k) * w539481 T (.inl true) = w844658 k * w539481 T (.inl true) := by
    rw [w762423]
  have hY : (Y / L) ^ 2 * w539481 T (.inl true) ≤ Q / L / 2 := by
    rw [div_div, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos w262360 2) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (hQ true) (by linarith : (0 : ℝ) ≤ L * 2),
      mul_nonneg (mul_nonneg w262360.le (sub_nonneg.2 hL)) w307765]
  linarith [w091029 h G hk w262360, w913208 h G hL w152338 hQ hf (hk.box q).2.2,
    mul_le_mul_of_nonneg_left (w765724 h G hL hQ hf w307765) (by linarith [w951204 k a] : 0 ≤ w292643 k),
    mul_le_mul_of_nonneg_left hwV (div_nonneg (by linarith : 0 ≤ D + Q / 8) w262360.le),
    mul_le_mul_of_nonneg_left w929182 (div_nonneg (by linarith : 0 ≤ D + δ + Q / 4) w262360.le),
    mul_le_mul_of_nonneg_left hY hV,
    mul_le_mul_of_nonneg_left w233598 (mul_nonneg (div_nonneg ho w262360.le) hV),
    mul_nonneg (div_nonneg (by linarith : 0 ≤ D + 2 * δ + 23 * Q / 8) w262360.le) hV,
    show w844658 k * (ϖ / L) * w539481 T (.inl true) = w539481 T (.inl true) / L * w844658 k * ϖ by ring,
    show 4 * (D + δ + Q) / L * w844658 k = 2 * ((D + δ + Q / 4) / L) * w844658 k + (D + Q / 8) / L * w844658 k +
      w844658 k * (Q / L / 2) + (D + 2 * δ + 23 * Q / 8) / L * w844658 k by ring]

include w152338 in
theorem w675571 (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    w449557 G T (w892039 ξ L) (w539481 T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine w120041 (C := w539481 T (.inl true) / L)
    (div_nonneg (w783136 _ _) (by linarith)) fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨m, hm⟩ := Finite.exists_min fun a => k a 1
  have hs := w614115 h G hL w152338 hQ hf hD hδ (k := fun a => k a + !₂[-k q 0, -k m 1]) (q := q)
    (ϖ := k q 0 - k b 0) ⟨fun a => ⟨by simp; linarith [hb a], by simp; linarith [hq a],
      by simp; linarith [hm a]⟩, ⟨b, by simp; ring⟩, by simp⟩ ⟨m, by simp⟩
  have ht := G.v414582 (w156992 (w598649 T A) fun p => w892039 ξ L p.1 + k p.2) !₂[-k q 0, -k m 1]
  change G.val (w156992 (w598649 T A) fun p => w892039 ξ L p.1 + k p.2 + _) = _ at ht
  simp only [add_assoc] at ht
  rwa [w918952, ht] at hs

end sum

end w357961.v174784.v921000
