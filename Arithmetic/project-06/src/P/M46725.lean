import P.M49028

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

private lemma w772912 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : v973332 (fun _ : ι => n) → v973332 (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : v174850 fun _ : ι => n) :
    v957260 p ω' (a.mapDomain e) = c * v957260 p ω a := by
  unfold v957260
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [w269440, he, hω, nsmul_eq_mul]
  ring

private lemma w201171 {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem w257237 : w181620 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := w201171 _ G hd
    have h : v957260 p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (w772912 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := w201171 _ G hd
    have h : γ ≤ v957260 p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (w772912 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end w439130.w906888.w735106.v105787
