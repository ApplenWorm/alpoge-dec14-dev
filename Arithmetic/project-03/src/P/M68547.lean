module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private lemma w584152 (φ : ℂ ≃+* ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : w935068 g M) :
    w023407 φ σ ε τ z (Sum.inl (σ c)) = φ (w667951 M τ c) / ε c := by
  simp [w023407]

private lemma w078336 (φ : ℂ ≃+* ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : w935068 g M) :
    w023407 φ σ ε τ z (Sum.inr (σ c)) = φ (w304546 M τ z c) / ε c := by
  simp [w023407]

private lemma w117752 {T : Finset (w935068 g M)}
    (hT : w699993 M T) : ∃ c, c ∈ T := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from
      fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨c, hc⟩

private lemma w200693 {τ : Matrix (Fin g) (Fin g) ℂ}
    {T : Finset (w935068 g M)} (h : eval (w453003 M τ) (w787330 T) ≠ 0)
    {c : w935068 g M} (hc : c ∈ T) : w667951 M τ c ≠ 0 := by
  simp only [w787330, map_prod, eval_X, w453003] at h
  exact Finset.prod_ne_zero_iff.mp h c hc

private lemma w203442 (w890153 : w518047) (hM : 0 < M) (k : ℕ)
    (c : w935068 g M) : w566588 M k c ≠ 0 := fun h => by
  have := (w890153 g M hM k).1 c
  rw [h, norm_zero] at this
  exact zero_ne_one this

private lemma w692548 (hχ : w446931)
    (hT : w545736) (w573381 : w343133) (w890153 : w518047) {M₁ : ℕ}
    (hB : ∀ M : ℕ, 0 < M → M₁ ∣ M → ∀ x ∈ zeroLocus ℂ (w211493 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧
        eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) →
      (∃ c : w935068 g M, x (Sum.inr c) ≠ 0) → x ∈ w399290 g M)
    (hM : 0 < M) (h4 : 4 ∣ M) (h1 : M₁ ∣ M) (w579418 : w403209 g M hM)
    (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (w281611 M 1) = w281611 M k)
    (σ : w935068 g M ≃ w935068 g M) (hσ : ∀ c, σ c = w935257 hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ) (z : Fin g → ℂ) :
    w023407 φ σ (w566588 M k) τ z ∈ w399290 g M := by
  obtain ⟨T₀, hT₀, w713276⟩ := hχ g M hM h4 τ hτ
  refine hB M hM h1 _ (fun P hP => w579418 φ k hk hφ σ hσ τ hτ z P hP)
    ⟨T₀.map σ.toEmbedding, hT g M hM k h4 hk σ hσ T₀ hT₀, ?_⟩ ?_
  · simp only [w787330, map_prod, eval_X, Finset.prod_map, Equiv.coe_toEmbedding,
      w584152]
    exact Finset.prod_ne_zero_iff.mpr fun c hc =>
      div_ne_zero ((map_ne_zero φ).mpr (w200693 w713276 hc))
        (w203442 w890153 hM k c)
  · have h2 : 2 ≤ M := Nat.le_of_dvd hM (dvd_trans (by norm_num) h4)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (w573381 g M τ z h2 hτ)
    refine ⟨σ c, ?_⟩
    rw [w078336]
    exact div_ne_zero ((map_ne_zero φ).mpr hc) (w203442 w890153 hM k c)

theorem w152712 : w503219 := by
  intro hB hχ hT w573381 w789555 w890153 g
  obtain ⟨M₁, hM₁, hB⟩ := hB g
  obtain ⟨M₂, hM₂, w789555⟩ := w789555 g
  refine ⟨Nat.lcm 4 (Nat.lcm M₁ M₂), Nat.lcm_pos (by norm_num) (Nat.lcm_pos hM₁ hM₂), ?_⟩
  intro M hM w157548 w579418 φ k hk hφ σ hσ τ hτ
  have h4 : 4 ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) w157548
  have h1 : M₁ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) w157548
  have h2 : M₂ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) w157548
  have hmem := w692548 hχ hT w573381 w890153 hB hM h4 h1 w579418 φ k hk hφ σ hσ
    τ hτ
  simp only [w399290, Set.mem_ofPred_eq] at hmem
  choose w633036 w475834 w733844 sf w785338 hxf using hmem
  have hε : ∀ c : w935068 g M, w566588 M k c ≠ 0 := w203442 w890153 hM k
  have hinl : ∀ z c, sf z * w667951 M (w633036 z) (σ c) =
      φ (w667951 M τ c) / w566588 M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inl (σ c))
    simp only [w584152, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      w453003] at this
    exact this.symm
  have hinr : ∀ z c, w785338 z * w304546 M (w633036 z) (w733844 z) (σ c) =
      φ (w304546 M τ z c) / w566588 M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inr (σ c))
    simp only [w078336, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  obtain ⟨T₀, hT₀, w713276⟩ := hχ g M hM h4 τ hτ
  obtain ⟨c₀, hc₀⟩ := w117752 hT₀
  have hs : ∀ z, sf z ≠ 0 := fun z h => by
    have := hinl z c₀
    rw [h, zero_mul] at this
    exact div_ne_zero ((map_ne_zero φ).mpr (w200693 w713276 hc₀))
      (hε c₀) this.symm
  refine ⟨w633036 0, (sf 0)⁻¹, w475834 0, funext fun c => ?_, fun z => ?_⟩
  · have h0 := hinl 0 c
    rw [eq_div_iff (hε c)] at h0
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← h0]
    field_simp [hs 0]
  · have w532567 : w760747 M (w633036 z) (w633036 0) := by
      refine ⟨sf z / sf 0, div_ne_zero (hs z) (hs 0), funext fun c => ?_⟩
      have h0 := hinl 0 (σ.symm c)
      have hz := hinl z (σ.symm c)
      rw [Equiv.apply_symm_apply] at h0 hz
      rw [← hz] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (hs 0)]
      linear_combination h0
    obtain ⟨z', κ, hκ, w031074⟩ :=
      w789555 M hM h2 (w633036 z) (w633036 0) (w475834 z) (w475834 0) w532567 (w733844 z)
    refine ⟨w785338 z / κ, z', funext fun c => ?_⟩
    have hp := congrFun w031074 (σ c)
    simp only [w352600, Pi.smul_apply, smul_eq_mul] at hp
    have hr := hinr z c
    rw [eq_div_iff (hε c)] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hp, ← hr]
    field_simp

end w439130.w611278
