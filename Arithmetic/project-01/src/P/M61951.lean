import P.M32587

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V
open w439130.V.v748001 (w714333 w130144)

private lemma w373918 {p : ℕ} {m : ℕ} {K S η : Type} [Field K]
    [CommRing S] [Algebra K S] (x : η → WittVector p S) (γ : v174850 fun _ : η => m + 1) :
    γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) ∈
      w714333 p K (m + 1) x (v957260 p (1 : η → ℝ) γ) := by
  refine ⟨monomial γ (1 : K), ?_, ?_⟩
  · change monomial γ (1 : K) ∈ restrictSupport K _
    rw [mem_restrictSupport_iff]
    intro a ha
    have : a = γ := by simpa using support_monomial_subset ha
    simp only [Set.mem_ofPred_eq, this, le_refl]
  · simp [ev, aeval_monomial]

private lemma w181771 {p : ℕ} {m : ℕ} {S η : Type} [CommRing S]
    (x : η → WittVector p S) (F : v129527 S fun _ : η => m + 1) :
    ev S _ x F = ∑ γ ∈ F.support, F.coeff γ * γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [ev, aeval_monomial]
  rfl

theorem w530968 : w202577 := by
  intro hL p _ m c d K S ι κ η _ _ _ _ ν w 𝔅 k G hν hG w795580
  obtain ⟨hmono, -, hmul, -, -, -, -, hsub⟩ := hL p K (m + 1) η S w
  set y : ι × κ → WittVector p S := fun q => ν q.1 q.2
  set z : ι → WittVector p S := fun l => ν l k
  rw [w181771]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  rw [coeff_map]
  change ev S _ y (G.coeff γ) * _ ∈ _
  rw [w181771, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b hb => ?_
  have w055743 : (G.coeff γ).coeff b ≠ 0 := mem_support_iff.mp hb
  have hB : (G.coeff γ).coeff b ∈ 𝔅 := hG γ b
  have h1 := hsub (ι × κ) y c _ (fun q => hν q.1 q.2) (w373918 (K := K) y b)
  have h2 := hsub ι z c _ (fun l => hν l k) (w373918 (K := K) z γ)
  have h3 := hmul _ _ _ _ h1 h2
  have hle : (c : ℝ) * v957260 p (1 : ι × κ → ℝ) b + c * v957260 p (1 : ι → ℝ) γ ≤ ((c * d : ℕ) : ℝ) := by
    have := w795580 γ b w055743
    rw [← mul_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  rw [mul_assoc]
  exact Submodule.mul_mem_mul hB (hmono hle h3)

end w439130.w078010
