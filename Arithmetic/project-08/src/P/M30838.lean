import P.M00775

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def w764499 (q : Ideal (v129527 K (w158898 r n))) :
    v129527 K (w158898 r n) →+* MvPolynomial (v973332 (w158898 r n)) (v129527 K (w158898 r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (w073250 p (w158898 r n) K).toRingHom

private theorem w560767 (q : Ideal (v129527 K (w158898 r n))) (F : v129527 K (w158898 r n)) (I : v174850 (w158898 r n)) :
    I ∈ (w764499 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def w101881 (q : Ideal (v129527 K (w158898 r n))) (F : v129527 K (w158898 r n)) : Prop :=
  ∃ I ∈ (w764499 p K q F).support, ∃ a ∈ F.support, v957260 p 1 I ≤ v957260 p 1 a / p

theorem w770320 : w451583 := by
  intro ext p _ K _ r n q R θ hq hR w795580 hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : v973332 (w158898 r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * w269440 p v
  have hw : ∀ a : v174850 (w158898 r n), v957260 p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : v129527 K (w158898 r n), x ≠ 0 → x ∣ R → w101881 p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have w084730 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (w560767 q _ 0).2 ?_, 0, ?_, by simp [v957260]⟩
      · have hcop : w073250 p (w158898 r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (w073250 p (w158898 r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih w741467 w157548
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans w157548)
      obtain ⟨a₁, ha₁, w373821⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans w157548)
      unfold w379328 at w373821
      push Not at w373821
      obtain ⟨I₁, hle₁, hI₁⟩ := w373821
      rw [← w560767] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', w748760⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : v957260 p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 w795580) ha
  have hθ : v957260 p 1 I ≤ θ := by
    calc v957260 p 1 I ≤ v957260 p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (w560767 q R I).1 hI (hind I hθ)

end w439130.w846084
