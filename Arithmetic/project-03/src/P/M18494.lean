module
public import P.M16479
public import P.M75633
public import P.M10353
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w349759 {M : ℕ} (N : w841679 g M) (x : w144373 g)
    (q : MvPolynomial (w594081 g) ℂ) :
    (MvPolynomial.aeval (fun i => ∑ b, (N.coeff i b : ℂ) • w252331 (g := g) M b) q).1 x =
      MvPolynomial.eval (fun i => (N.v489398 i).1 x) q := by
  have h := congrArg (fun φ : MvPolynomial (w594081 g) ℂ →ₐ[ℂ] ℂ => φ q)
    (MvPolynomial.comp_aeval (R := ℂ) (fun i => ∑ b, (N.coeff i b : ℂ) • w252331 (g := g) M b)
      (w999892.v080867 x))
  simp only [AlgHom.comp_apply] at h
  change w999892.v080867 x _ = _
  rw [h, MvPolynomial.aeval_eq_eval₂Hom]
  rfl

theorem w841679.w578432 {M : ℕ} (N : w841679 g M) : ∃ C : ℝ,
    ∀ x : w144373 g, ‖fun a => (w252331 M a).1 x‖ ≤ C * ‖fun i => (N.v489398 i).1 x‖ := by
  have hC : ∀ a, ∃ C : ℝ, ∀ x : w144373 g, ‖(w252331 M a).1 x‖ ≤ C * ‖fun i => (N.v489398 i).1 x‖ := by
    intro a
    obtain ⟨m, Q, -, hQ, heq⟩ := N.integral a
    obtain ⟨C, hC⟩ := w838388 m Q hQ
    refine ⟨C, fun x => hC _ _ ?_⟩
    have h := congrArg (w999892.v080867 x) heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h
    simpa only [w999892.v080867, AlgHom.comp_apply, Subalgebra.coe_val, Pi.evalAlgHom_apply,
      ← w349759 N x] using h
  choose C hC using hC
  refine ⟨∑ a, max (C a) 0, fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (hC a x).trans ?_
  gcongr
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun a => max (C a) 0)
    (fun b _ => le_max_right _ _) (Finset.mem_univ a))

private def w499515 {M : ℕ} (N : w841679 g M) (F : w034115 g) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ x : w144373 g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ D

private theorem w088249 {ι : Type*} [Fintype ι] (w : ι → ℂ) : 1 ≤ 1 + ‖w‖ :=
  le_add_of_nonneg_right (norm_nonneg w)

private theorem w044692 {M : ℕ} {N : w841679 g M} {F : w034115 g} {C : ℝ} {D E : ℕ}
    (hC : 0 ≤ C) (hDE : D ≤ E) (h : ∀ x : w144373 g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ D)
    (x : w144373 g) : ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ E :=
  (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (w088249 _) hDE) hC)

private theorem w499515.add {M : ℕ} {N : w841679 g M} {F G : w034115 g}
    (hF : w499515 N F) (hG : w499515 N G) : w499515 N (F + G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C + C', max D D', add_nonneg hC hC', fun x => ?_⟩
  calc ‖(F + G).1 x‖ ≤ ‖F.1 x‖ + ‖G.1 x‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ max D D' + C' * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ max D D' :=
      add_le_add (w044692 hC (le_max_left _ _) hF x) (w044692 hC' (le_max_right _ _) hG x)
    _ = _ := by ring

private theorem w499515.mul {M : ℕ} {N : w841679 g M} {F G : w034115 g}
    (hF : w499515 N F) (hG : w499515 N G) : w499515 N (F * G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun x => ?_⟩
  calc ‖(F * G).1 x‖ = ‖F.1 x‖ * ‖G.1 x‖ := norm_mul _ _
    _ ≤ (C * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ D) * (C' * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ D') :=
      mul_le_mul (hF x) (hG x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem w671266 {M : ℕ} (N : w841679 g M) (r : ℂ) :
    w499515 N (algebraMap ℂ (w034115 g) r) :=
  ⟨‖r‖, 0, norm_nonneg r, fun x => by simp⟩

private theorem w991207 {M : ℕ} {N : w841679 g M} (s : Finset ℕ) (G : ℕ → w034115 g)
    (hG : ∀ d ∈ s, w499515 N (G d)) : w499515 N (∑ d ∈ s, G d) := by
  induction s using Finset.induction_on with
  | empty => simpa using w671266 N 0
  | insert d s hd ih =>
    rw [Finset.sum_insert hd]
    exact (hG d (Finset.mem_insert_self d s)).add (ih fun e he => hG e (Finset.mem_insert_of_mem he))

theorem w841679.w725819 {M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∀ (N : w841679 g M) (F : w034115 g), F ∈ w544918 g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : w144373 g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ D := by
  intro N F hF
  obtain ⟨C₁, hC₁⟩ := N.w578432
  have w365541 : ∀ (d : ℕ) (G : w034115 g), G ∈ w666587 g M → w912376 d G → w499515 N G := by
    intro d G hG w779249
    obtain ⟨K, hK⟩ := w536264 hL d G hG w779249
    refine ⟨max K 0 * max C₁ 0 ^ d, d, by positivity, fun x => ?_⟩
    have hθ : ‖fun a => (w252331 M a).1 x‖ ≤ max C₁ 0 * (1 + ‖fun i => (N.v489398 i).1 x‖) :=
      (hC₁ x).trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
        (le_max_right _ _))
    calc ‖G.1 x‖ ≤ K * ‖fun a => (w252331 M a).1 x‖ ^ d := hK x
      _ ≤ max K 0 * ‖fun a => (w252331 M a).1 x‖ ^ d := by gcongr; exact le_max_left _ _
      _ ≤ max K 0 * (max C₁ 0 * (1 + ‖fun i => (N.v489398 i).1 x‖)) ^ d := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc]
  have hP : w499515 N F := by
    refine Algebra.adjoin_induction (p := fun F _ => w499515 N F) (fun G hG => ?_)
      (w671266 N) (fun _ _ _ _ hF hG => hF.add hG) (fun _ _ _ _ hF hG => hF.mul hG) hF
    obtain ⟨D, G', hG', rfl⟩ := w047631 g M G hG
    exact w991207 _ _ fun d _ => w365541 d (G' d) (hG' d).1 (hG' d).2
  obtain ⟨C, D, -, hCD⟩ := hP
  exact ⟨C, D, hCD⟩

theorem w841679.v901280 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : w841679 g M) (F : w034115 g), F ∈ w544918 g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : w144373 g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ D := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M w432643 hM h4 N F hF => N.w725819 (w140021 M w432643 hM h4) F hF⟩

end w439130.w611278
