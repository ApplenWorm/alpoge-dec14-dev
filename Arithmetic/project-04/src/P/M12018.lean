import Mathlib
set_option autoImplicit false
open Filter
noncomputable section
namespace w406393.v860171

structure w151962 {G L : Type} [AddCommGroup G] [Field L] (x y : G → L) (a b : L) : Prop where
  two : (2 : L) ≠ 0
  w739387 : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0
  x0 : x 0 = 0
  w253539 : y 0 = 0
  eqn : ∀ P, P ≠ 0 → y P ^ 2 = x P ^ 3 + a * x P + b
  ext : ∀ P Q, P ≠ 0 → Q ≠ 0 → x P = x Q → y P = y Q → P = Q
  ex : ∀ u v, v ^ 2 = u ^ 3 + a * u + b → ∃ P, P ≠ 0 ∧ x P = u ∧ y P = v
  w630714 : ∀ P, x (-P) = x P
  w370384 : ∀ P, y (-P) = -y P
  add : ∀ P Q l, P ≠ 0 → Q ≠ 0 →
    (x P ≠ x Q ∧ l * (x P - x Q) = y P - y Q) ∨ (P = Q ∧ y P ≠ 0 ∧ l * (2 * y P) = 3 * x P ^ 2 + a) →
    P + Q ≠ 0 ∧ x (P + Q) = l ^ 2 - x P - x Q ∧ y (P + Q) = -(l * (x (P + Q) - x P) + y P)

open WeierstrassCurve WeierstrassCurve.Affine in
theorem w418043 {L : Type} [Field L] [DecidableEq L] (W : Affine L) (h2 : (2 : L) ≠ 0) (h1 : W.a₁ = 0) (h2' : W.a₂ = 0)
    (h3 : W.a₃ = 0) (hd : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0) (x y : W.Point → L) (x0 : x 0 = 0) (w253539 : y 0 = 0)
    (hx : ∀ u v h, x (.some u v h) = u) (hy : ∀ u v h, y (.some u v h) = v) : w151962 x y W.a₄ W.a₆ := by
  have hΔ : W.Δ ≠ 0 := by
    have : W.Δ = -(2 ^ 4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by
      simp only [Δ, b₂, b₄, b₆, b₈, h1, h2', h3]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ h2) hd)
  have hn : ∀ u v, W.negY u v = -v := fun u v => by simp [negY, h1, h3]
  have he : ∀ u v, W.Equation u v ↔ v ^ 2 = u ^ 3 + W.a₄ * u + W.a₆ := fun u v => by
    rw [equation_iff, h1, h2', h3]; simp
  refine ⟨h2, hd, x0, w253539, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | ⟨u, v, h⟩) hP
    · exact absurd rfl hP
    · rw [hx, hy]; exact (he u v).1 h.1
  · rintro (_ | ⟨u, v, h⟩) (_ | ⟨u', v', h'⟩) hP hQ e1 e2
    · rfl
    · exact absurd rfl hP
    · exact absurd rfl hQ
    · rw [hx, hx] at e1; rw [hy, hy] at e2; subst e1 e2; rfl
  · intro u v h
    exact ⟨.some u v ((equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 ((he u v).2 h)), Point.some_ne_zero _, hx _ _ _, hy _ _ _⟩
  · rintro (_ | ⟨u, v, h⟩)
    · rfl
    · rw [Point.neg_some, hx, hx]
  · rintro (_ | ⟨u, v, h⟩)
    · change y 0 = -y 0
      rw [w253539, neg_zero]
    · rw [Point.neg_some, hy, hy, hn]
  · rintro (_ | ⟨u, v, h⟩) (_ | ⟨u', v', h'⟩) l hP hQ hl
    · exact absurd rfl hP
    · exact absurd rfl hP
    · exact absurd rfl hQ
    simp only [hx, hy] at hl
    have key : ¬ (u = u' ∧ v = W.negY u' v') ∧ W.slope u u' v v' = l := by
      rcases hl with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩
      · exact ⟨fun c => a1 c.1, by rw [slope_of_X_ne a1, div_eq_iff (sub_ne_zero.2 a1), a2]⟩
      · obtain ⟨rfl, rfl⟩ := Point.some.inj a1
        have w573381 : v - -v ≠ 0 := by
          have : v - -v = 2 * v := by ring
          rw [this]; exact mul_ne_zero h2 a2
        have hv' : v ≠ W.negY u v := by rw [hn]; exact sub_ne_zero.1 w573381
        refine ⟨fun c => hv' c.2, ?_⟩
        rw [slope_of_Y_ne rfl hv', hn, div_eq_iff w573381, h1, h2']
        linear_combination -a3
    rw [Point.add_some key.1]
    refine ⟨Point.some_ne_zero _, ?_, ?_⟩
    · simp only [hx, key.2, addX, h1, h2']; ring
    · simp only [hx, hy, key.2, addY, hn, negAddY]

variable {G L : Type} [AddCommGroup G] [Field L] {x y : G → L} {a b : L}

theorem w939442 {u : L} (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h : u ^ 3 + a * u + b = 0) : 3 * u ^ 2 + a ≠ 0 := fun h' => hd <| by
  have ha : a = -3 * u ^ 2 := by linear_combination h'
  have hb : b = 2 * u ^ 3 := by rw [ha] at h; linear_combination h
  rw [ha, hb]; ring

theorem w151962.pm (C : w151962 x y a b) {P Q : G} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : x P = x Q) : P = Q ∨ P = -Q := by
  have : (y P - y Q) * (y P + y Q) = 0 := by linear_combination C.eqn P hP - C.eqn Q hQ + (x P ^ 2 + x P * x Q + x Q ^ 2 + a) * h
  rcases mul_eq_zero.1 this with e | e
  · exact Or.inl (C.ext _ _ hP hQ h (sub_eq_zero.1 e))
  · exact Or.inr (C.ext _ _ hP (neg_ne_zero.2 hQ) (by rw [C.w630714, h]) (by rw [C.w370384]; linear_combination e))

theorem w151962.cases (C : w151962 x y a b) (P Q : G) : P = 0 ∨ Q = 0 ∨ P = -Q ∨ (P ≠ 0 ∧ Q ≠ 0 ∧ (x P ≠ x Q ∨ (P = Q ∧ y P ≠ 0))) := by
  by_cases hP : P = 0
  · exact Or.inl hP
  by_cases hQ : Q = 0
  · exact Or.inr (Or.inl hQ)
  by_cases hn : P = -Q
  · exact Or.inr (Or.inr (Or.inl hn))
  refine Or.inr (Or.inr (Or.inr ⟨hP, hQ, ?_⟩))
  by_cases hx : x P = x Q
  · obtain rfl := (C.pm hP hQ hx).resolve_right hn
    exact Or.inr ⟨rfl, fun h => hn (C.ext _ _ hP (neg_ne_zero.2 hP) (C.w630714 P).symm (by rw [C.w370384, h, neg_zero]))⟩
  · exact Or.inl hx

theorem w151962.w755921 [IsAlgClosed L] (C : w151962 x y a b) (P : G) : ∃ R : G, 2 • R = P := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 4 + Polynomial.C (-4 * x P) * Polynomial.X ^ 3 +
      Polynomial.C (-2 * a) * Polynomial.X ^ 2 + Polynomial.C (-8 * b - 4 * a * x P) * Polynomial.X +
      Polynomial.C (a ^ 2 - 4 * b * x P)) (by
    have : (Polynomial.X ^ 4 + Polynomial.C (-4 * x P) * Polynomial.X ^ 3 +
      Polynomial.C (-2 * a) * Polynomial.X ^ 2 + Polynomial.C (-8 * b - 4 * a * x P) * Polynomial.X +
      Polynomial.C (a ^ 2 - 4 * b * x P) : Polynomial L).degree = 4 := by compute_degree!
    rw [this]; decide)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hu
  obtain ⟨v, w573381⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 3 + a * u + b) two_pos
  obtain ⟨R, hR, rfl, rfl⟩ := C.ex u v w573381
  have h4 : (3 * x R ^ 2 + a) ^ 2 = (2 * x R + x P) * (2 * y R) ^ 2 := by linear_combination hu - 4 * (2 * x R + x P) * w573381
  have hy : y R ≠ 0 := fun h => by
    rw [h] at h4 w573381
    exact w939442 C.w739387 (u := x R) (by linear_combination -w573381) (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h4))
  have h2 := mul_ne_zero C.two hy
  obtain ⟨n0, e1, -⟩ := C.add R R ((3 * x R ^ 2 + a) / (2 * y R)) hR hR (Or.inr ⟨rfl, hy, div_mul_cancel₀ _ h2⟩)
  rw [div_pow, h4, mul_div_assoc, div_self (pow_ne_zero _ h2)] at e1
  rcases C.pm n0 hP (by linear_combination e1) with e | e
  · exact ⟨R, by rw [two_nsmul, e]⟩
  · exact ⟨-R, by rw [two_nsmul, ← neg_add, e, neg_neg]⟩

theorem w151962.v509008 (C : w151962 x y a b) (E : Subfield L) (ha : a ∈ E) {P Q : G} (h1 : x P ∈ E) (h2 : y P ∈ E) (h3 : x Q ∈ E)
    (h4 : y Q ∈ E) : x (P + Q) ∈ E ∧ y (P + Q) ∈ E := by
  have key : ∀ l ∈ E, (P + Q ≠ 0 ∧ x (P + Q) = l ^ 2 - x P - x Q ∧ y (P + Q) = -(l * (x (P + Q) - x P) + y P)) →
      x (P + Q) ∈ E ∧ y (P + Q) ∈ E := by
    rintro l hl ⟨-, e1, e2⟩
    have : x (P + Q) ∈ E := e1 ▸ sub_mem (sub_mem (pow_mem hl 2) h1) h3
    exact ⟨this, e2 ▸ neg_mem (add_mem (mul_mem hl (sub_mem this h1)) h2)⟩
  rcases C.cases P Q with rfl | rfl | rfl | ⟨hP, hQ, h | ⟨rfl, h⟩⟩
  · rw [zero_add]; exact ⟨h3, h4⟩
  · rw [add_zero]; exact ⟨h1, h2⟩
  · rw [neg_add_cancel, C.x0, C.w253539]; exact ⟨zero_mem _, zero_mem _⟩
  · exact key _ (div_mem (sub_mem h2 h4) (sub_mem h1 h3))
      (C.add P Q _ hP hQ (Or.inl ⟨h, div_mul_cancel₀ _ (sub_ne_zero.2 h)⟩))
  · exact key _ (div_mem (add_mem (mul_mem (ofNat_mem E 3) (pow_mem h1 2)) ha) (mul_mem (ofNat_mem E 2) h2))
      (C.add P P _ hP hP (Or.inr ⟨rfl, h, div_mul_cancel₀ _ (mul_ne_zero C.two h)⟩))

section
variable {k : Type} [CommRing k] [Algebra k L] (δ : Derivation k L L)

theorem w151962.w037612 (C : w151962 x y a b) (ha : δ a = 0) (hb : δ b = 0) {P : G} (hP : P ≠ 0) :
    δ (x P) = 2 * y P * (δ (x P) / (2 * y P)) ∧ δ (y P) = (3 * x P ^ 2 + a) * (δ (x P) / (2 * y P)) := by
  have e := C.eqn P hP
  have e' := congrArg δ e
  simp only [map_add, Derivation.leibniz_pow, Derivation.leibniz, ha, hb, smul_eq_mul, nsmul_eq_mul] at e'
  norm_num at e'
  by_cases hy : y P = 0
  · have h0 : δ (x P) = 0 := by
      rw [hy] at e e'
      exact (mul_eq_zero.1 (by linear_combination -e')).resolve_left (w939442 C.w739387 (u := x P) (by linear_combination -e))
    rw [h0, hy]; simp
  · have h2 := mul_ne_zero C.two hy
    refine ⟨(mul_div_cancel₀ _ h2).symm, ?_⟩
    rw [← mul_div_assoc, eq_div_iff h2]
    linear_combination e'

theorem w151962.w773026 (C : w151962 x y a b) {P : G} (hP : P ≠ 0) {w : L} (h1 : δ (x P) = 2 * y P * w)
    (h2 : δ (y P) = (3 * x P ^ 2 + a) * w) : δ (x P) / (2 * y P) = w := by
  by_cases hy : y P = 0
  · have e := C.eqn P hP
    rw [hy] at e h2
    rw [hy, mul_zero, div_zero]
    rw [map_zero] at h2
    exact ((mul_eq_zero.1 h2.symm).resolve_left (w939442 C.w739387 (u := x P) (by linear_combination -e))).symm
  · rw [h1, mul_div_cancel_left₀ _ (mul_ne_zero C.two hy)]

theorem w151962.v032146 (C : w151962 x y a b) (ha : δ a = 0) (hb : δ b = 0) (P : G) : δ (x P) / (2 * y P) = 0 ↔ δ (x P) = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_div]⟩
  by_cases hP : P = 0
  · rw [hP, C.x0, map_zero]
  · rw [(C.w037612 δ ha hb hP).1, h, mul_zero]

theorem w151962.w058888 (C : w151962 x y a b) (ha : δ a = 0) (hb : δ b = 0) (P Q : G) :
    δ (x (P + Q)) / (2 * y (P + Q)) = δ (x P) / (2 * y P) + δ (x Q) / (2 * y Q) := by
  rcases C.cases P Q with rfl | rfl | rfl | ⟨hP, hQ, h⟩
  · rw [zero_add, C.x0, map_zero, zero_div, zero_add]
  · rw [add_zero, C.x0, map_zero, zero_div, add_zero]
  · rw [neg_add_cancel, C.x0, map_zero, zero_div, C.w630714, C.w370384, mul_neg, div_neg, neg_add_cancel]
  obtain ⟨p1, p2⟩ := C.w037612 δ ha hb hP
  obtain ⟨w087246, w105579⟩ := C.w037612 δ ha hb hQ
  have key : ∀ l w w' : L, δ (x P) = 2 * y P * w → δ (y P) = (3 * x P ^ 2 + a) * w → δ (x Q) = 2 * y Q * w' →
      (P + Q ≠ 0 ∧ x (P + Q) = l ^ 2 - x P - x Q ∧ y (P + Q) = -(l * (x (P + Q) - x P) + y P)) →
      y Q = y P - l * (x P - x Q) → a = 2 * l * y P - 3 * x P ^ 2 + (x P - x Q) * (2 * x P + x Q - l ^ 2) →
      δ l = (2 * x P + x Q - l ^ 2) * w + (x P + 2 * x Q - l ^ 2) * w' → δ (x (P + Q)) / (2 * y (P + Q)) = w + w' := by
    rintro l w w' p1 p2 w087246 ⟨n0, e1, e2⟩ hy hA hl
    rw [e1] at e2
    refine C.w773026 δ n0 ?_ ?_
    · rw [e2, e1]
      simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, p1, w087246, hl]
      rw [hy]; push_cast; ring
    · rw [e2, e1]
      simp only [map_sub, map_add, map_neg, Derivation.leibniz_pow, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul, p1, p2, w087246, hl]
      rw [hy, hA]; push_cast; ring
  have w188036 := C.eqn P hP
  have w137746 := C.eqn Q hQ
  rcases h with h | ⟨rfl, h⟩
  · have h0 := sub_ne_zero.2 h
    obtain ⟨l, hl⟩ : ∃ l, l * (x P - x Q) = y P - y Q := ⟨_, div_mul_cancel₀ _ h0⟩
    have hy : y Q = y P - l * (x P - x Q) := by linear_combination hl
    have hA : a = 2 * l * y P - 3 * x P ^ 2 + (x P - x Q) * (2 * x P + x Q - l ^ 2) := by
      apply mul_left_cancel₀ h0
      rw [hy] at w137746
      linear_combination w137746 - w188036
    refine key l _ _ p1 p2 w087246 (C.add P Q l hP hQ (Or.inl ⟨h, hl⟩)) hy hA ?_
    generalize δ (x P) / (2 * y P) = w at *
    generalize δ (x Q) / (2 * y Q) = w' at *
    have d := congrArg δ hl
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, p1, p2, w087246, w105579] at d
    apply mul_left_cancel₀ h0
    rw [hy] at d
    linear_combination d + (w - w') * hA
  · have h0 := mul_ne_zero C.two h
    obtain ⟨l, hl⟩ : ∃ l, l * (2 * y P) = 3 * x P ^ 2 + a := ⟨_, div_mul_cancel₀ _ h0⟩
    refine key l _ _ p1 p2 p1 (C.add P P l hP hP (Or.inr ⟨rfl, h, hl⟩)) (by ring) (by linear_combination -hl) ?_
    generalize δ (x P) / (2 * y P) = w at *
    have hl' : l * (y P + y P) = x P * x P + x P * x P + x P * x P + a := by linear_combination hl
    have d := congrArg δ hl'
    simp only [map_add, Derivation.leibniz, smul_eq_mul, p1, p2, ha] at d
    apply mul_left_cancel₀ h0
    linear_combination d + 2 * l * w * hl
end

theorem w151962.v951689 {G' M I : Type} [AddCommGroup G'] [Field M] {x' y' : G' → M} (U : Ultrafilter I) (γ : (I → L) →+* M)
    (hγ : ∀ s, γ s = 0 ↔ ∀ᶠ t in U, s t = 0) (C : w151962 x y a b) (C' : w151962 x' y' (γ fun _ => a) (γ fun _ => b)) :
    ∃ g : (I → G) →+ G', ∀ P, x' (g P) = γ (fun t => x (P t)) ∧ y' (g P) = γ (fun t => y (P t)) ∧
      (g P = 0 ↔ ∀ᶠ t in U, P t = 0) := by
  have he : ∀ s s' : I → L, γ s = γ s' ↔ ∀ᶠ t in U, s t = s' t := fun s s' => by
    rw [← sub_eq_zero, ← map_sub, hγ]; simp only [Pi.sub_apply, sub_eq_zero]
  have ex : ∀ P : I → G, ∃ R : G', x' R = γ (fun t => x (P t)) ∧ y' R = γ (fun t => y (P t)) ∧
      (R = 0 ↔ ∀ᶠ t in U, P t = 0) := fun P => by
    by_cases h : ∀ᶠ t in U, P t = 0
    · exact ⟨0, by rw [C'.x0]; exact ((hγ _).2 (h.mono fun t ht => by rw [ht, C.x0])).symm,
        by rw [C'.w253539]; exact ((hγ _).2 (h.mono fun t ht => by rw [ht, C.w253539])).symm, by simp [h]⟩
    · obtain ⟨R, n0, e1, e2⟩ := C'.ex (γ fun t => x (P t)) (γ fun t => y (P t)) (by
        rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add, he]
        exact (Ultrafilter.eventually_not.2 h).mono fun t ht => C.eqn _ ht)
      exact ⟨R, e1, e2, by simp [h, n0]⟩
  choose g hg using ex
  have un : ∀ (P : I → G) (R : G'), x' R = γ (fun t => x (P t)) → y' R = γ (fun t => y (P t)) →
      (R = 0 ↔ ∀ᶠ t in U, P t = 0) → g P = R := fun P R h1 h2 h3 => by
    by_cases h : R = 0
    · rw [h]; exact (hg P).2.2.2 (h3.1 h)
    · exact C'.ext _ _ (fun c => h (h3.2 ((hg P).2.2.1 c))) h ((hg P).1.trans h1.symm) ((hg P).2.1.trans h2.symm)
  have cg : ∀ P Q : I → G, (∀ᶠ t in U, P t = Q t) → g P = g Q := fun P Q h =>
    un P _ ((hg Q).1.trans ((he _ _).2 (h.mono fun t ht => by rw [ht])))
      ((hg Q).2.1.trans ((he _ _).2 (h.mono fun t ht => by rw [ht])))
      ((hg Q).2.2.trans (eventually_congr (h.mono fun t ht => by rw [ht])))
  have w571971 : ∀ P : I → G, g (-P) = -g P := fun P =>
    un _ _ (by rw [C'.w630714, (hg P).1]; simp only [Pi.neg_apply, C.w630714])
      (by rw [C'.w370384, (hg P).2.1, ← map_neg]; simp only [Pi.neg_apply, C.w370384]; rfl)
      (by rw [neg_eq_zero, (hg P).2.2]; simp only [Pi.neg_apply, neg_eq_zero])
  refine ⟨AddMonoidHom.mk' g fun P Q => ?_, hg⟩
  have key : ∀ l : I → L, (∀ᶠ t in U, P t + Q t ≠ 0 ∧ x (P t + Q t) = l t ^ 2 - x (P t) - x (Q t) ∧
        y (P t + Q t) = -(l t * (x (P t + Q t) - x (P t)) + y (P t))) →
      (g P + g Q ≠ 0 ∧ x' (g P + g Q) = γ l ^ 2 - x' (g P) - x' (g Q) ∧
        y' (g P + g Q) = -(γ l * (x' (g P + g Q) - x' (g P)) + y' (g P))) → g (P + Q) = g P + g Q := by
    rintro l h ⟨n0, e1, e2⟩
    have a1 : x' (g P + g Q) = γ fun t => x ((P + Q) t) := by
      rw [e1, (hg P).1, (hg Q).1, ← map_pow, ← map_sub, ← map_sub, he]
      exact h.mono fun t ht => ht.2.1.symm
    refine un _ _ a1 ?_ ⟨fun c => absurd c n0, fun c => ?_⟩
    · rw [e2, a1, (hg P).1, (hg P).2.1, ← map_sub, ← map_mul, ← map_add, ← map_neg, he]
      exact h.mono fun t ht => ht.2.2.symm
    · obtain ⟨t, h1, h2⟩ := (h.and c).exists
      exact absurd h2 h1.1
  have nz : ∀ P : I → G, (∀ᶠ t in U, P t ≠ 0) → g P ≠ 0 := fun P h c =>
    Ultrafilter.eventually_not.1 h ((hg P).2.2.1 c)
  have hc := Eventually.of_forall (f := (U : Filter I)) fun t => C.cases (P t) (Q t)
  simp only [Ultrafilter.eventually_or, eventually_and] at hc
  rcases hc with h | h | h | ⟨hP, hQ, h | ⟨h, h'⟩⟩
  · rw [(hg P).2.2.2 h, zero_add]
    exact cg _ _ (h.mono fun t ht => by rw [Pi.add_apply, ht, zero_add])
  · rw [(hg Q).2.2.2 h, add_zero]
    exact cg _ _ (h.mono fun t ht => by rw [Pi.add_apply, ht, add_zero])
  · rw [cg P (-Q) h, w571971, neg_add_cancel]
    exact (hg _).2.2.2 (h.mono fun t ht => by rw [Pi.add_apply, ht, neg_add_cancel])
  · have hl : ∀ᶠ t in U, (y (P t) - y (Q t)) / (x (P t) - x (Q t)) * (x (P t) - x (Q t)) = y (P t) - y (Q t) :=
      h.mono fun t ht => div_mul_cancel₀ _ (sub_ne_zero.2 ht)
    refine key (fun t => (y (P t) - y (Q t)) / (x (P t) - x (Q t))) ?_ (C'.add _ _ _ (nz P hP) (nz Q hQ) (Or.inl ⟨?_, ?_⟩))
    · filter_upwards [hP, hQ, h, hl] with t h1 h2 h3 h4 using C.add _ _ _ h1 h2 (Or.inl ⟨h3, h4⟩)
    · rw [(hg P).1, (hg Q).1, Ne, he]; exact Ultrafilter.eventually_not.1 h
    · rw [(hg P).1, (hg Q).1, (hg P).2.1, (hg Q).2.1, ← map_sub, ← map_sub, ← map_mul, he]; exact hl
  · have hl : ∀ᶠ t in U, (3 * x (P t) ^ 2 + a) / (2 * y (P t)) * (2 * y (P t)) = 3 * x (P t) ^ 2 + a :=
      h'.mono fun t ht => div_mul_cancel₀ _ (mul_ne_zero C.two ht)
    refine key (fun t => (3 * x (P t) ^ 2 + a) / (2 * y (P t))) ?_
      (C'.add _ _ _ (nz P hP) (nz Q hQ) (Or.inr ⟨cg _ _ h, ?_, ?_⟩))
    · filter_upwards [hP, hQ, h, h', hl] with t h1 h2 h3 h4 h5 using C.add _ _ _ h1 h2 (Or.inr ⟨h3, h4, h5⟩)
    · rw [(hg P).2.1, Ne, hγ]; exact Ultrafilter.eventually_not.1 h'
    · rw [(hg P).1, (hg P).2.1, ← map_ofNat γ 2, ← map_ofNat γ 3, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, he]
      exact hl
end w406393.v860171
