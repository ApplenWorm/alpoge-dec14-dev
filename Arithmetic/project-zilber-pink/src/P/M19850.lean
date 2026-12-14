module

public import P.M27731

@[expose] public section

open Finset Filter Topology

namespace w357961

open w043413

namespace Liouville

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]

abbrev w513526 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) : Type :=
  Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊

noncomputable def w891109 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ℓ : ∀ i, (∀ p, A i p) → ℚ)
    (a : ℕ) (ρ : ι → ℝ) : (∀ p, Σ i, (Fin a → A i p) × w513526 E len (ρ i)) → ℚ :=
  w264436 (X := fun i p => (Fin a → A i p) × w513526 E len (ρ i)) fun i =>
    w595371 (w857491 a (ℓ i)) (v386819 E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem w785129 (h : ∀ i, Integral (ℓ i)) : Integral (w891109 E len ℓ a ρ) :=
  Integral.w264436 fun i => ((h i).w857491 a).w595371 w727241

theorem w925221 [Nonempty Λ] (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    w891109 E len ℓ a ρ ≠ 0 :=
  (w356815.w189308 _ i).v163401.v915263 (w085598 (w825182 h a) (w502368 hE))

theorem w332843 [Nonempty Λ] (z) :
    |(w891109 E len ℓ a ρ z : ℝ)| ≤ Real.exp ((∑ i, v596482 (ℓ i)) * a) := by
  by_cases hz : w891109 E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]; positivity
  obtain ⟨i, x, rfl⟩ := w321852 hz
  rw [w891109, w492503, w595371, Rat.cast_mul, abs_mul]
  calc _ ≤ v596482 (w857491 a (ℓ i)) * 1 :=
        mul_le_mul (w995144 _ _) (w121280 _) (abs_nonneg _) (w271042 _)
    _ ≤ _ := (mul_one _).trans_le ((w986462 a _).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => w271042 (ℓ j)) (mem_univ i))
        a.cast_nonneg)))

omit [DecidableEq ι] in
theorem w221222 {l₀ Γ : ℝ} (hl₀ : 0 < l₀) (hlen : ∀ e ∈ E, l₀ ≤ len e) (hΓ : 0 ≤ Γ)
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) (p : Λ) :
    Real.log (Fintype.card (Σ i, (Fin a → A i p) × w513526 E len (ρ i))) ≤
      Fintype.card ι + ((∑ i, (Fintype.card (A i p) : ℝ)) * a + (Real.log #E + Γ / l₀ + 1)) := by
  have hK : 0 ≤ Real.log #E + Γ / l₀ + 1 := by have := div_nonneg hΓ hl₀.le; positivity
  rcases (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (Σ i, (Fin a → A i p) × w513526 E len (ρ i)))).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  rw [Real.log_le_iff_le_exp h0, Real.exp_add, Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (Real.exp ((∑ i, (Fintype.card (A i p) : ℝ)) * a +
    (Real.log #E + Γ / l₀ + 1))) fun i _ => ?_).trans ?_
  · have hG : (Fintype.card (w513526 E len (ρ i)) : ℝ) ≤
        Real.exp (Real.log #E + Γ / l₀ + 1) := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (w513526 E len (ρ i)))).eq_or_lt
        with h1 | h1
      · rw [← h1]; positivity
      rw [← Real.log_le_iff_le_exp h1]
      refine (w612881 (hρ i).1 hl₀ hlen).trans ?_
      gcongr
      exact (hρ i).2
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    rw [Real.exp_add]
    refine mul_le_mul ((w205747 (Nat.cast_nonneg _) a).trans (Real.exp_le_exp.2 ?_)) hG
      (Nat.cast_nonneg _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => (Fintype.card (A j p) : ℝ))
      (fun j _ => Nat.cast_nonneg _) (mem_univ i))
      a.cast_nonneg
  · rw [card_univ, nsmul_eq_mul]
    gcongr
    exact w604309 _

theorem w723270 (F : v412880 Λ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hE : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e)
    (hρ : ∀ i, 0 ≤ ρ i ∧ a * F.val (w156992 (ℓ i) id) + ρ i ≤ Γ) :
    F.val (w156992 (w891109 E len ℓ a ρ) id) ≤
      Γ + (L + F.g (id : Λ → Λ) * Real.log #E + F.g (id : Λ → Λ) * Real.log (Fintype.card ι)) := by
  have hg := mul_nonneg (F.v881741 (id : Λ → Λ)) (Real.log_natCast_nonneg #E)
  refine (F.w044907 _ id (s := Γ + L + F.g id * Real.log #E) (by linarith)
    fun i => (F.v904578 _ _ id).trans ?_).trans_eq (by ring)
  rw [F.pow]
  linarith [F.v212980 (hρ i).1 hL hE, (hρ i).2]

theorem w415953 (f : v412880 Λ) (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    a * f.val (w156992 (ℓ i) id) + f.val (w156992 (v386819 E len (ρ i)) id) ≤
      f.val (w156992 (w891109 E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ id (w825182 h a) (w502368 hE)]
  exact f.w072943 (fun i => w595371 (w857491 a (ℓ i)) (v386819 E len (ρ i))) id i

theorem w778951 [Nonempty Λ] (F : v412880 Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hℓ : ∀ i, Integral (ℓ i)) {i₀ : ι} (h₀ : ℓ i₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℕ) (Γ : ℝ), (∀ i, a * F.val (w156992 (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, Real.log (Fintype.card (Y p)) ≤ c * (Γ + a + 1) ∧
        (∀ z, |(b z : ℝ)| ≤ Real.exp (c * (Γ + a + 1))) ∧
        F.val (w156992 b id) ≤ Γ + c ∧
        ∀ f : v412880 Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (w156992 (ℓ i) id) + (Γ - a * F.val (w156992 (ℓ i) id)) * s ≤
            f.val (w156992 b id) := by
  obtain ⟨e₀, he₀, w159613⟩ := E.exists_min_image len hE
  have hl₀ := hlen e₀ he₀
  have hL : 0 ≤ ∑ e ∈ E, len e := sum_nonneg fun e he => (hlen e he).le
  have hg := F.v881741 (id : Λ → Λ)
  have hc₀ : 0 ≤ ∑ e ∈ E, len e + F.g (id : Λ → Λ) * Real.log #E +
      F.g (id : Λ → Λ) * Real.log (Fintype.card ι) := by positivity
  have hc₁ : 0 ≤ ∑ i, v596482 (ℓ i) := sum_nonneg fun i _ => w271042 (ℓ i)
  have hc₂ : 0 ≤ ∑ p, ∑ i, (Fintype.card (A i p) : ℝ) := by positivity
  have hc₃ : 0 ≤ Fintype.card Λ / len e₀ := div_nonneg (Nat.cast_nonneg _) hl₀.le
  have hc₄ : 0 ≤ Fintype.card Λ * (Fintype.card ι + Real.log #E + 1 : ℝ) := by positivity
  refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hc₀ hc₁) hc₂) hc₃) hc₄,
    fun a Γ w994983 => ?_⟩
  have hΓ : 0 ≤ Γ := (mul_nonneg a.cast_nonneg (F.v479103 _)).trans (w994983 i₀)
  have hρ : ∀ i, 0 ≤ Γ - a * F.val (w156992 (ℓ i) id) ∧ Γ - a * F.val (w156992 (ℓ i) id) ≤ Γ := fun i =>
    ⟨by linarith [w994983 i], by linarith [mul_nonneg a.cast_nonneg (F.v479103 (w156992 (ℓ i) id))]⟩
  have ha := a.cast_nonneg (α := ℝ)
  refine ⟨_, fun _ => inferInstance, w891109 E len ℓ a fun i => Γ - a * F.val (w156992 (ℓ i) id),
    w785129 hℓ, w925221 hE h₀, ?_, fun z => (w332843 z).trans ?_, ?_,
    fun f => ?_⟩
  · refine (sum_le_sum fun p _ => w221222 hl₀ (fun e he => w159613 e he) hΓ hρ p).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    rw [mul_add, mul_add, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    nlinarith
  · exact Real.exp_le_exp.2 (by nlinarith)
  · refine (w723270 F hL hΓ (fun e he =>
      ⟨hlen e he, single_le_sum (fun e he => (hlen e he).le) he, hF e he⟩)
      fun i => ⟨(hρ i).1, by linarith⟩).trans ?_
    linarith
  · obtain ⟨s, hs, hd, w573381⟩ := f.w130503 hlen
    exact ⟨s, hs, hd, fun i hi => by
      linarith [w573381 _ (hρ i).1,
        w415953 (len := len) (a := a) (ρ := fun i => Γ - a * F.val (w156992 (ℓ i) id)) f hE hi]⟩

end Liouville

end w357961
