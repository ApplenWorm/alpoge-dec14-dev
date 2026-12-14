import P.M08021
import P.M72570

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H.w226393
open MvPolynomial W V K
open w703024 (w048350)
open w810138.F (w340002)
variable {D : w063846} {M w r Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} {y : w295602 D.n ℝ} {β : Fin (v426578 D) → w295602 D.n ℂ}
  {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {A : Fin (v426578 D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
theorem w074465 (a : ∀ j i, A j i ∈ w340002) (h₁ : d₁ ∈ w340002) (h₂ : d₂ ∈ w340002)
    (h : w245186 D.X (fun x (o : Option _) => o.elim (lam * v778588 D β (w975141 z A) x ^ w) (z x)) y) (h0 : w975141 z A y 0 ≠ 0) :
    w245186 {x ∈ D.X | w975141 z A x 0 ≠ 0} (w438876 w z β A lam d₁ d₂ i) y := by
  let l : Fin (v426578 D + 1) → MvPolynomial (Option (Fin r)) w340002 := fun j => ∑ k, C ⟨A j k, a j k⟩ * X (some k)
  have e : ∀ (G : ℂ) x j, aeval (fun o : Option _ => o.elim G (z x)) (l j) = w975141 z A x j := fun G x j => by
    simp only [l, map_sum, map_mul, aeval_C, aeval_X]; rfl
  refine h.v964276 (l 0) (fun o => o.elim (C ⟨d₂, h₂⟩ * X none) (·.elim (C ⟨d₁, h₁⟩ * X (some i)) (l ·.succ)))
    (·.elim (w * (v426578 D + 1) + 1) fun _ => 1) (by rwa [e]) ⟨h.1, h0⟩ fun x m => ⟨m.1, by rw [e]; exact m.2, ?_⟩
  rintro (_ | _ | j) <;> simp only [Option.elim_none, Option.elim_some, e, map_mul, aeval_C, aeval_X, pow_one] <;> rfl

theorem w477336 {τ : Type} [Fintype τ] {x : τ → ℂ} {a : ℂ} {B : ℝ} {Q : ℕ} (h : w811387 B Q a x) :
    ∃ R : Polynomial (MvPolynomial τ w340002), R ≠ 0 ∧ R.eval₂ (eval₂Hom w340002.subtype x) a = 0 := by
  obtain ⟨P, a, b, -⟩ := h
  let ι : w048350 →+* w340002 := w048350.subtype.codRestrict w340002 w432230
  refine ⟨_, (a.map (map ι)).ne_zero, ?_⟩
  rw [Polynomial.eval₂_map, ← b]
  exact congrArg (P.eval₂ · _) (ringHom_ext (fun r => by simp [ι]) fun k => by simp)

theorem w513605 (bs : w006228) (w807418 : w050716) (pr : w926680.w487890) (w464246 : w787185) (c : w688233 D β cd) (E : v200799 D M w z Δ) (w379032 : w049370 z A)
    {𝒰 : Set (Fin (v426578 D + 1) → ℂ)} (w511153 : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • w975141 z A p.1) 𝒰)
    (w579066 : ∀ y ∈ D.X, ∀ l : ℂ, l • w975141 z A y ∈ 𝒰 → v778588 D β (w975141 z A) y ≠ 0) {q : Fin (v426578 D) → MvPolynomial (Fin (v426578 D)) w048350} {C : ℝ}
    (w731930 : ∀ x, (∀ j, w337609 x (q j) ≠ 0) → ∃ f, ∃ ψ : (Fin (v426578 D) → ℂ) → Fin (v426578 D) → ℂ, w022185 q x f ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) ∧
        ‖∏ j, f j‖ ≤ C * ‖(fderiv ℂ ψ 0).det‖)
    (h : w245186 {x ∈ D.X | w975141 z A x 0 ≠ 0} (w438876 w z β A lam d₁ d₂ i) y) (w586492 : w438876 w z β A lam d₁ d₂ i y none ≠ 0) {B : ℝ} {Q : ℕ}
    (al : ∀ o, w811387 B Q (w438876 w z β A lam d₁ d₂ i y o) (w975834 (w975141 z A y))) :
    ∃ m m' : ℕ, ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ w859874 (w438876 w z β A lam d₁ d₂ i y), v none ≠ 0 →
      (∀ k, w337609 (v ∘ some ∘ some) (q k) ≠ 0) → ∃ f, w022185 q (v ∘ some ∘ some) f ∧
        ‖v (some none) / v none * (∏ k, f k) ^ w‖ ^ N * ‖∏ k, f k‖ ^ m ≤ K * ‖v none‖ ^ m' := by
  refine ⟨w * (v426578 D + 1) + 1, v426578 D + 1, fun N => ⟨N * (v426578 D + 1), Nat.le_mul_of_pos_right N (Nat.succ_pos _), ?_⟩⟩
  obtain ⟨K, K0, k⟩ := w464246 D M w β (w975141 z A) (z · i) 𝒰 N E.pos.2.1 E.pos.2.2.1 c.bs (w549861 E A) (E.w357546 i) w511153 w579066
  refine ⟨(‖d₁‖ / ‖d₂ * lam‖) ^ (N * (v426578 D + 1)) * |C| ^ (w * (N + 1) * (v426578 D + 1) + 1) * K / ‖d₂ * lam‖ ^ (v426578 D + 1),
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      (pow_nonneg (abs_nonneg _) _)) K0) (pow_nonneg (norm_nonneg _) _), fun v m v0 q0 => ?_⟩
  have id := c.v777704 (fun j => (w549861 E A j).1.1) h.1.1 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1
    (right_ne_zero_of_mul (right_ne_zero_of_mul (div_ne_zero_iff.1 w586492).1)))
  obtain ⟨x, a, s0, rfl⟩ := w948658 (lam := lam) (d₁ := d₁) (d₂ := d₂) (i := i) bs w807418 pr c E w379032 (fun P k => w684590.1 (h.v341924 (some ∘ some)
    (fun F k => w223388 id F fun x a b => k x ⟨a, b⟩) (fun o => w477336 (al o)) P fun x a => k x a.1 a.2) v m) v0
  obtain ⟨f, ψ, r1, r2, w080042, w773159, w126696⟩ := w731930 _ q0
  have b := k x a ψ s0 r2 w080042 w773159
  replace v0 : d₂ * lam * v778588 D β (w975141 z A) x ^ w ≠ 0 := (mul_assoc d₂ lam _).trans_ne (div_ne_zero_iff.1 v0).1
  rw [norm_mul, norm_pow] at b
  refine ⟨f, r1, ?_⟩
  have := v952775 (norm_nonneg _) (norm_pos_iff.2 s0) (norm_pos_iff.2 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1 (right_ne_zero_of_mul v0)))
    (norm_nonneg _) (norm_nonneg d₁) (norm_pos_iff.2 (left_ne_zero_of_mul v0)) (abs_nonneg C)
    (w126696.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) b
  simpa only [w438876, v407895, Option.elim_none, Option.elim_some, norm_mul, norm_div, norm_pow, mul_assoc] using this

end w581521.w632733.H.w226393
