import Mathlib
import P.M16618
set_option autoImplicit false

noncomputable section
namespace w230523
open Matrix Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma w150442 (z : ℤ) : w221971 z = 1 := by
  rw [w221971, show 2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ) = z * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma w897423 (t : ℝ) (q : ℕ) : w221971 t ^ q = w221971 (q * t) := by
  rw [w221971, w221971, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma w682405 (t : ℝ) : ‖w221971 t‖ = 1 := by
  rw [w221971, show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
private lemma w124187 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    w142498 E J (c • x) = c ^ 2 * w142498 E J x := by
  simp only [w142498, v407895, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private lemma w458365 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    ∃ ζ : ℂ, ζ ^ (2 * N ^ 2) = 1 ∧ w062698 E (v099498 N a) θ (v099498 N b) = ζ * θ (v099498 N (a + b)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfr : ∀ c : ι → ℤ, v099498 N c = (1 / (N : ℝ)) • w011396 c := by
    intro c; funext i; simp only [v099498, w011396, Pi.smul_apply, smul_eq_mul]; ring
  have hint : w011396 a ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ w011396 b = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    simp [w011396, dotProduct, mulVec, Int.cast_sum, Int.cast_mul]
  have hom : v407895 E (v099498 N a) (v099498 N b) = (1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    rw [v407895, hfr, hfr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hint, smul_eq_mul,
      smul_eq_mul]
    ring
  refine ⟨w221971 (v407895 E (v099498 N a) (v099498 N b) / 2), ?_, ?_⟩
  · rw [w897423, hom, show ((2 * N ^ 2 : ℕ) : ℝ) * ((1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / 2) =
      ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) by push_cast; field_simp, w150442]
  · rw [w062698, add_comm (v099498 N b)]
    congr 2
    funext i
    simp only [v099498, Pi.add_apply]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma w219451 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ}
    (hD : v441415 k θ η) (y x : ι → ℝ) : ‖w062698 E y θ x‖ ≤ Real.exp η := by
  rw [w062698, norm_mul, w682405, one_mul]
  exact hD.sup _

omit [DecidableEq ι] in
private lemma w146527 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : v441415 k θ η) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    IsIntegral ℤ (w062698 E (v099498 N a) θ (v099498 N b)) := by
  obtain ⟨ζ, hζ, he⟩ := w458365 E θ hN a b
  rw [he]
  refine IsIntegral.mul (IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_) (hD.int N _ hN)
  rw [hζ]
  exact isIntegral_one

omit [DecidableEq ι] in
private lemma w937478 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : v441415 k θ η) {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) (a b : ι → ℤ) :
    ‖σ (w062698 E (v099498 N a) θ (v099498 N b))‖ ≤ Real.exp η := by
  obtain ⟨ζ, hζ, he⟩ := w458365 E θ hN a b
  have h1 : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (by positivity)
  rw [he, map_mul, norm_mul, h1, one_mul]
  exact hD.conj σ N _ hN

private lemma w332175 (k K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (w966832 : k ≤ K) (H : Subgroup (K ≃ₐ[ℚ] K))
    (hH : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, (x : ℂ) ∈ k → σ x = x) → σ ∈ H) :
    Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card H := by
  have := AlgEquiv.fintype ℚ K
  set k' : IntermediateField ℚ K := IntermediateField.restrict w966832
  have hk' : Module.finrank ℚ k' = Module.finrank ℚ k :=
    (IntermediateField.restrictAlgEquiv w966832).toLinearEquiv.finrank_eq.symm
  have hfix : k'.fixingSubgroup ≤ H := fun σ hσ =>
    hH σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict w966832 x).mpr hx⟩
  rw [← Module.finrank_mul_finrank ℚ k' K, hk', ← IsGalois.card_fixingSubgroup_eq_finrank k']
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hfix)

private lemma w699756 (hA1 : v191352) (w427030 : w800264) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ} (w112154 : w385834 E J θ) (hD : v441415 k θ η)
    {r : ℕ} (Y : Fin r → ι → ℝ) (ξ : Fin r → ℂ) (p w : ι → ℝ) (hw : 0 < w142498 E J w)
    (h0 : ∀ j : ℤ, ∑ i, ξ i * w062698 E (Y i) θ (p + (j : ℝ) • w) = 0) (t : ℝ) :
    ‖∑ i, ξ i * w062698 E (Y i) θ (p + t • w)‖ ≤
      3 * Real.exp (-1 / (90 * w142498 E J w)) * (Real.exp η * ∑ i, ‖ξ i‖) := by
  obtain ⟨-, w351038, hsum⟩ := hA1 ι E J
  have hf : w750543 E J fun x => ∑ i, ξ i * w062698 E (Y i) θ x :=
    hsum r ξ (fun i => w062698 E (Y i) θ) fun i => w351038 (Y i) θ w112154.w499379
  have hβ : ∀ x, ‖∑ i, ξ i * w062698 E (Y i) θ x‖ ≤ Real.exp η * ∑ i, ‖ξ i‖ := by
    intro x
    calc ‖∑ i, ξ i * w062698 E (Y i) θ x‖ ≤ ∑ i, ‖ξ i * w062698 E (Y i) θ x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖ξ i‖ * Real.exp η := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (w219451 hD _ _) (norm_nonneg _)
      _ = Real.exp η * ∑ i, ‖ξ i‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  calc ‖∑ i, ξ i * w062698 E (Y i) θ (p + t • w)‖
      ≤ 3 * (Real.exp η * ∑ i, ‖ξ i‖) * Real.exp (-1 / (90 * w142498 E J w)) :=
        w427030 ι E J (fun x => ∑ i, ξ i * w062698 E (Y i) θ x) _ p w hf hβ hw h0 t
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma w315292 (N : ℕ) (a b : ι → ℤ) : v040221 N (a + b) = v040221 N a + v040221 N b := by
  funext i; simp [v040221]

omit [Fintype ι] [DecidableEq ι] in
private lemma w914303 (N : ℕ) (z : ℤ) (a : ι → ℤ) : v040221 N (z • a) = z • v040221 N a := by
  funext i; simp [v040221]

omit [Fintype ι] [DecidableEq ι] in
private lemma w196530 (N c : ℕ) (a : ι → ℤ) : v040221 N (c • a) = c • v040221 N a := by
  funext i; simp [v040221]

omit [Fintype ι] [DecidableEq ι] in
private lemma w426850 (N : ℕ) [NeZero (2 * N ^ 2)] (q : ι → ZMod (2 * N ^ 2)) :
    v040221 N (fun i => ((q i).val : ℤ)) = q := by
  funext i; simp [v040221]

theorem w272400 : v191352 → w800264 → w553107 → v739701 → w817818 → w106873 → w980996 → w171972 := by
  intro hA1 w427030 w349498 w821773 w614425 w887311 w813406 ι _ _ E J θ k _ η L N' M ω y w112154 hD hN' hL hω w038838 w900837 hM
    hy hineq n
  obtain ⟨w312687, hshift, w637352⟩ := w614425 ι E J θ w112154
  obtain ⟨N, w902749⟩ : ∃ N : ℕ, N = 2 ^ (n + 1) * M * N' := ⟨_, rfl⟩
  have hN : 0 < N := by rw [w902749]; positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨m, w358442⟩ : ∃ m : ℕ, m = 2 ^ (n + 1) * N' := ⟨_, rfl⟩
  have w932953 : Even N := ⟨2 ^ n * M * N', by rw [w902749]; ring⟩
  have w751008 : (N : ℝ) = 2 ^ (n + 1) * M * N' := by rw [w902749]; push_cast; ring
  have w944736 : (m : ℝ) = 2 ^ (n + 1) * N' := by rw [w358442]; push_cast; ring
  have w126389 : (0 : ℝ) < M := by exact_mod_cast hM
  have w997681 : (0 : ℝ) < N' := by exact_mod_cast hN'
  set V : Set ℂ := Set.range (fun w085426 : (ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) =>
    w389865 E θ N w085426.1 w085426.2) ∪ {w221971 (1 / (2 * N ^ 2))} with hV
  have w359748 : V.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  have w450776 : ∀ x ∈ V, IsIntegral ℚ x := by
    rintro x (⟨⟨a, b⟩, rfl⟩ | hx)
    · exact (w146527 (E := E) hD hN _ _).tower_top
    · rw [Set.mem_singleton_iff.mp hx]
      refine IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_
      have h1 : ((2 * N ^ 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [w897423, h1, w150442]
      exact isIntegral_one
  obtain ⟨K, w758123, w734005, w966832, hVK, w855606⟩ := w821773 k V w359748 w450776
  have := w758123
  have := w734005
  have w844814 : ∀ a b, w389865 E θ N a b ∈ K := fun a b => hVK (Or.inl ⟨(a, b), rfl⟩)
  have w827610 : w221971 (1 / (2 * N ^ 2)) ∈ K := hVK (Or.inr rfl)
  obtain ⟨𝒢, w043573, h𝒢⟩ := w887311 ι E J θ k K η N m L w844814 w112154 hD hN w932953 w966832 w827610 w855606 w900837
  let _ : DistribMulAction ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))
      (ι → ZMod (2 * N ^ 2)) := LinearEquiv.applyDistribMulAction
  let _ : DistribMulAction 𝒢 (ι → ZMod (2 * N ^ 2)) :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp 𝒢.subtype)
  let w526900 : (ι → ℤ) →+ (ι → ZMod (2 * N ^ 2)) :=
    { toFun := fun a => v040221 N (m • a)
      map_zero' := by funext i; simp [v040221]
      map_add' := fun a b => by rw [smul_add, w315292] }
  let S₀ : AddSubgroup (ι → ZMod (2 * N ^ 2)) := L.map w526900
  let w : ι → ZMod (2 * N ^ 2) := v040221 N ((2 * N') • ω)
  let Φ : (ι → ZMod (2 * N ^ 2)) → (ι → ZMod (2 * N ^ 2)) → K := fun a b => ⟨w389865 E θ N a b, w844814 a b⟩
  have hΦ : ∀ a c : ι → ℤ, (Φ (v040221 N a) (v040221 N c) : ℂ) = w062698 E (v099498 N a) θ (v099498 N c) :=
    fun a c => w312687 N hN a c
  choose b hb using fun i => w637352 L N' (y i) hN' hL (hy i)
  let y' : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2) :=
    fun i => v040221 N ((2 ^ (n + 1) * M) • b i)
  have hy' : ∀ i c, (Φ (y' i) (v040221 N c) : ℂ) = w062698 E (y i) θ (v099498 N c) := by
    intro i c
    rw [hΦ, hb i]
    congr 1
    funext l
    simp only [v099498, Pi.smul_apply, nsmul_eq_mul]
    rw [w751008]; push_cast; field_simp
  let ω' : ι → ℝ := (1 / M : ℝ) • w011396 ω
  have w399353 : 0 < w142498 E J ω' := by
    rw [w124187]
    refine mul_pos (by positivity) (w112154.w455305.pos _ fun h => w038838 ?_)
    funext l; simpa [w011396] using congr_fun h l
  let ε : ℝ := 3 * Real.exp (-1 / (90 * w142498 E J ω'))
  have hstab : ∀ γ : 𝒢, ∀ x ∈ S₀, γ • x ∈ S₀ := by
    rintro γ x ⟨a, ha, rfl⟩
    obtain ⟨a', ha', he⟩ := (h𝒢 γ γ.2).1 a ha
    exact ⟨a', ha', he.symm⟩
  have hw : 2 ^ n • w ∈ S₀ := by
    refine ⟨ω, hω, ?_⟩
    show v040221 N (m • ω) = 2 ^ n • v040221 N ((2 * N') • ω)
    rw [w196530, w196530, smul_smul, w358442]
    congr 1; ring
  have w795580 : Module.finrank ℚ K ≤
      Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp 𝒢.subtype).range := by
    refine w332175 k K w966832 _ fun σ hσ => ?_
    obtain ⟨u, hu⟩ := w043573 σ hσ
    exact ⟨⟨(σ, u), hu⟩, rfl⟩
  have hint : ∀ a b, IsIntegral ℤ (Φ a b) := by
    intro a b
    have h := w146527 (E := E) hD hN (fun l => ((a l).val : ℤ)) (fun l => ((b l).val : ℤ))
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp h
  have hconj : ∀ (σ : K ≃ₐ[ℚ] K) a b, ‖(σ (Φ a b) : ℂ)‖ ≤ Real.exp η := by
    intro σ a b
    obtain ⟨σ', hσ'⟩ := w855606 σ
    rw [← hσ']
    exact w937478 hD hN σ' _ _
  have w779677 : ∀ (γ : 𝒢) a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : ℂ), ‖c‖ = 1 ∧
      ∀ b, (((MonoidHom.fst _ _).comp 𝒢.subtype) γ (Φ a b) : ℂ) = c * Φ a' (γ • b) :=
    fun γ a => (h𝒢 γ γ.2).2 a
  have w579418 : ∀ (a : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2))
      (ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ) (q : ι → ZMod (2 * N ^ 2)) (j : ℤ),
      (∀ x ∈ S₀, ∑ i, ξ i * Φ (a i) (q + x) = 0) →
        ‖∑ i, ξ i * Φ (a i) (q + j • w)‖ ≤ ε * (Real.exp η * ∑ i, ‖ξ i‖) := by
    intro a ξ q j h
    have key : ∀ c : ι → ℤ, ∑ i, ξ i * (Φ (a i) (q + v040221 N c) : ℂ) =
        ∑ i, ξ i * w062698 E (v099498 N fun l => ((a i l).val : ℤ)) θ (v099498 N ((fun l => ((q l).val : ℤ)) + c)) := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hΦ, w315292, w426850, w426850]
    have h0 : ∀ j' : ℤ, ∑ i, ξ i * w062698 E (v099498 N fun l => ((a i l).val : ℤ)) θ
        (v099498 N (fun l => ((q l).val : ℤ)) + (j' : ℝ) • ω') = 0 := by
      intro j'
      have := h (v040221 N (m • (j' • ω))) ⟨j' • ω, zsmul_mem hω j', rfl⟩
      rw [key] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext l
      simp only [v099498, w011396, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; simp only [w751008, w944736]; field_simp
    have hbound := w699756 hA1 w427030 w112154 hD (fun i => v099498 N fun l => ((a i l).val : ℤ)) ξ
      (v099498 N fun l => ((q l).val : ℤ)) ω' w399353 h0 ((j : ℝ) / 2 ^ n)
    have hq : q + j • w = q + v040221 N ((j * (2 * N' : ℕ)) • ω) := by
      show q + j • v040221 N ((2 * N') • ω) = _
      rw [w914303, w196530, ← natCast_zsmul, ← mul_smul]
    have w167635 : v099498 N ((fun l => ((q l).val : ℤ)) + (j * (2 * N' : ℕ)) • ω) =
        v099498 N (fun l => ((q l).val : ℤ)) + ((j : ℝ) / 2 ^ n) • ω' := by
      funext l
      simp only [v099498, w011396, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; simp only [w751008]; field_simp; ring
    rw [hq, key, w167635]
    exact hbound
  have hP : ∃ P : Finset (ι → ZMod (2 * N ^ 2)), P.card ≤ M ^ Fintype.card ι ∧ ∀ x ∈ S₀,
      ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y' i) x : ℂ) = c * Φ (y' i) p := by
    obtain ⟨P₀, w076043, hP₀⟩ := (w813406 ι).1 L M hM
    refine ⟨P₀.image w526900, Finset.card_image_le.trans w076043, ?_⟩
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨p, hp, b', hb', rfl⟩ := hP₀ a ha
    obtain ⟨c, hc⟩ := hshift L (v099498 N (m • p)) b' hb'
    refine ⟨w526900 p, Finset.mem_image_of_mem _ hp, c, fun i => ?_⟩
    show (Φ (y' i) (v040221 N (m • (p + M • b'))) : ℂ) = c * Φ (y' i) (v040221 N (m • p))
    rw [hy', hy', ← hc (y i) (hy i)]
    congr 1
    funext l
    simp only [v099498, w011396, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast; simp only [w751008, w944736]; field_simp
  have w463900 : 2 * ((2 ^ Fintype.card ι : ℕ) : ℝ) * (Module.finrank ℚ k : ℝ) *
      Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) < -Real.log ε := by
    have hs : 0 < w142498 E J (w011396 ω) := by
      have h := w399353
      rw [w124187] at h
      exact pos_of_mul_pos_right h (by positivity)
    have e1 : Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) =
        Real.log (2 * (M : ℝ) ^ Fintype.card ι + 1) + η := by
      rw [Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_exp]
      push_cast
      ring
    have e2 : -Real.log ε = (M : ℝ) ^ 2 / (90 * w142498 E J (w011396 ω)) - Real.log 3 := by
      show -Real.log (3 * Real.exp (-1 / (90 * w142498 E J ((1 / M : ℝ) • w011396 ω)))) = _
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, w124187]
      field_simp
      ring
    rw [e1, e2]
    push_cast
    linarith
  have : Finite (K ≃ₐ[ℚ] K) := by
    have := AlgEquiv.fintype ℚ K
    infer_instance
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective (fun e => (e : (ι → ZMod (2 * N ^ 2)) → ι → ZMod (2 * N ^ 2)))
      fun _ _ h => LinearEquiv.ext (congr_fun h)
  obtain ⟨ξ, w218222, hξ⟩ := w349498 K (ι → ZMod (2 * N ^ 2)) 𝒢 (ι → ZMod (2 * N ^ 2))
    ((MonoidHom.fst _ _).comp 𝒢.subtype) S₀ w n (2 ^ Fintype.card ι) (Module.finrank ℚ k)
    (M ^ Fintype.card ι) Φ (Real.exp η) ε y' hstab hw ((w813406 ι).2 N hN) w795580
    (Real.one_le_exp hD.nonneg) (by positivity) hint hconj w779677 w579418 hP w463900
  refine ⟨ξ, w218222, fun j a ha => ?_⟩
  have h := hξ (w526900 (M • a)) ⟨M • a, nsmul_mem ha M, rfl⟩ (j * M)
  have hx : w526900 (M • a) + (j * M) • w = v040221 N (m • M • a + (j * M * (2 * N' : ℕ)) • ω) := by
    show v040221 N (m • M • a) + (j * M) • v040221 N ((2 * N') • ω) = _
    rw [w315292]
    congr 1
    rw [w914303, w196530, ← natCast_zsmul, ← mul_smul]
  rw [hx] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy']
  congr 2
  funext l
  simp only [v099498, w011396, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast; simp only [w751008, w944736]; field_simp; ring

end w230523
