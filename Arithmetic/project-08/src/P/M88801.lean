module

public import P.M31302

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)

theorem w120041 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → v297605} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → v297605),
      G.val (w156992 T y) + c * w844658 k - C * w844658 k ^ 2 ≤ G.val (w156992 (w598649 T A) fun p => y p.1 + k p.2)) :
    w449557 G T y c := by
  intro A _ _ _ k
  have start : G.val (w156992 (w598649 T A) fun p => y p.1) ≤ G.val (w156992 T y) := by
    rw [w901070, w814000]
    exact w820066 G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (w156992 T y) + c * w844658 k ≤
      G.val (w156992 (w598649 T A) fun p => y p.1 + k p.2) + τ * (C * w844658 k ^ 2) := fun τ h0 h1 => by
    have conv := (G.v851777 (w598649 T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [w200280 k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * w844658 k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * w844658 k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * w844658 k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem w409918 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (w156992 T (w892039 ξ L)) ≤ (L - 1) * w539481 T (.inl true) + w539481 T (.inl false) + w740093 T ξ +
      w539481 T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (w892039 ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (w892039 ξ 1) (.inl true) !₂[0, L] = w892039 ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [w892039]
  have hd : dist (w892039 ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [w892039, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.w749239, hd] at move
  have w660186 := w431890 h G one_pos
  unfold w539481 at w660186 ⊢
  linarith

private theorem w379565 (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (w156992 T (w892039 ξ L)) ≤
      η * G.val (w156992 T (w892039 ξ (L / 2))) + L / 2 * G.val (w156992 T (w892039 ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.v851777 T).2 (Set.mem_univ (w892039 ξ (L / 2))) (Set.mem_univ (w892039 ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • w892039 ξ (L / 2) + (L / 2 / (L / 2 + η)) • w892039 ξ (L + η) =
      w892039 ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [w892039] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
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
  have w262360 : 0 < L := by linarith
  have w755921 : G.val (w156992 T (w892039 ξ (L / 2))) ≤
      G.val (w156992 T (w892039 ξ L)) - L / 2 * w539481 T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ w262360.ne']
    linarith [w409918 h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos w262360)
  linarith [w379565 (T := T) (ξ := ξ) G w262360 hη, mul_le_mul_of_nonneg_left w755921 hη]

private theorem w765724 (w307765 : 0 ≤ Q) : w539481 T (.inl true) - (D + Q / 8) / L ≤ w539481 T (.inl false) := by
  have w262360 : 0 < L := by linarith
  have h1 : w539481 T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ w307765 (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ w262360]
  linarith [w431890 h G w262360]

include w152338 in
private theorem w614115 (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → v297605} {q : A}
    {ϖ : ℝ} (hk : w225498 k q ϖ) (w800715 : ∃ a, k a 1 = 0) :
    G.val (w156992 T (w892039 ξ L)) + (w539481 T (.inl true) - 4 * (D + δ + Q) / L) * w844658 k -
        w539481 T (.inl true) / L * w844658 k ^ 2 ≤ G.val (w156992 (w598649 T A) fun p => w892039 ξ L p.1 + k p.2) := by
  have w262360 : 0 < L := by linarith
  have hout := w783136 T (.inl true)
  have w307765 : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := w762423 k
  have w974735 := w445381 k q
  have w800715 : 0 ≤ w292643 k := by simpa [w800715.choose_spec] using w951204 k w800715.choose
  have hV := w680041 k
  have hϖ : ϖ ≤ w844658 k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.v479103] at h1
    exact h1.trans (w661398 k ▸ w976448 (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * w844658 k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * w292643 k ≤ (D + Q / 8) / L * w844658 k := by gcongr; linarith
  have w694113 : w844658 k * (Y / L) ^ 2 * w539481 T (.inl true) ≤ Q / 2 / L * w844658 k := by
    have : w539481 T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = w539481 T (.inl true) * Y ^ 2 / L / L * w844658 k := by ring
      _ ≤ _ := by gcongr
  have w033666 : w844658 k * (ϖ / L) * w539481 T (.inl true) ≤ w539481 T (.inl true) / L * w844658 k ^ 2 :=
    calc _ ≤ w844658 k * (w844658 k / L) * w539481 T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * w844658 k ≤ 4 * (D + δ + Q) / L * w844658 k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have w586479 : w844658 k * w539481 T (.inl true) = (w528716 k + w292643 k) * w539481 T (.inl true) := by rw [hsplit]
  linarith [w091029 h G hk w262360, w913208 h G hL w152338 hQ hf hη,
    mul_le_mul_of_nonneg_left (w765724 h G hL hQ hf w307765) w800715]

include w152338 in
theorem w675571 (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    w449557 G T (w892039 ξ L) (w539481 T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine w120041 (C := w539481 T (.inl true) / L) (div_nonneg (w783136 ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : v297605 := !₂[-k q 0, -k b 1]
  have hk : w225498 (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := w614115 h G hL w152338 hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.v414582 (w156992 (w598649 T A) fun p => w892039 ξ L p.1 + k p.2) c
  simp only [w918952, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end w357961.v174784.v921000
