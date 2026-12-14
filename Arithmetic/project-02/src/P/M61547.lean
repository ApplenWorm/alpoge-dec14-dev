module
public import P.M56592
public import P.M54042
public import P.M07629
public import P.M86751

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w869816
open NumberField Module MvPolynomial w439130.V w726105

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {K : Type} [Field K] [Algebra k K]

def w806579 (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ∀ (F : Type) [Field F] [NumberField F], v294081 K F → ℝ → Prop :=
  fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
    t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

private theorem w330749 {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hc : 1 ≤ c) :
    0 ≤ -Real.log x + Real.log c := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · linarith [Real.log_le_log h hxc]

private theorem w069308 {ν ν' c : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (h : ν' ≤ c * ν) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log ν' + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at h hνν' ⊢
    have : ν' = 0 := le_antisymm (by simpa using h) hνν'
    rw [this, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · have w221495 : 0 < ν' := hpos.trans_le hνν'
    have := Real.log_le_log w221495 h
    rw [Real.log_mul (by linarith) hpos.ne'] at this
    linarith

private theorem w227535 {ν w752039 w264237 c : ℝ} (hν : 0 ≤ ν) (hf : ν ≤ w752039) (hg : ν ≤ w264237)
    (hfg : w752039 * w264237 ≤ c * ν) (hfc : w752039 ≤ c) (w783857 : w264237 ≤ c) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log w752039 + -Real.log w264237 + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at hf hg hfg ⊢
    have w918091 : w752039 * w264237 = 0 := le_antisymm (by simpa using hfg) (mul_nonneg hf hg)
    rw [Real.log_zero]
    rcases mul_eq_zero.1 w918091 with h | h
    · rw [h, Real.log_zero]
      linarith [w330749 hg w783857 hc]
    · rw [h, Real.log_zero]
      linarith [w330749 hf hfc hc]
  · have h1 := Real.log_le_log (mul_pos (hpos.trans_le hf) (hpos.trans_le hg)) hfg
    rw [Real.log_mul (hpos.trans_le hf).ne' (hpos.trans_le hg).ne', Real.log_mul (by linarith) hpos.ne'] at h1
    linarith

private theorem v786327 {ι' : Type} [Finite ι'] (h : Option ι' → ℝ) (h0 : ∀ o, 0 ≤ h o) :
    ⨆ o, h o = max (h none) (⨆ i, h (some i)) := by
  apply le_antisymm
  · refine ciSup_le fun o => ?_
    cases o with
    | none => exact le_max_left _ _
    | some i => exact (le_ciSup (f := fun i => h (some i)) (Set.finite_range _).bddAbove i).trans (le_max_right _ _)
  · exact max_le (le_ciSup (Set.finite_range h).bddAbove none)
      (Real.iSup_le (fun i => le_ciSup (Set.finite_range h).bddAbove (some i)) (Real.iSup_nonneg fun o => h0 o))

theorem w659864 [NumberField k] (S : Finset (MvPolynomial (Fin (r + 1)) k)) :
    ∃ R : ℕ, 0 < R ∧ ∀ (F : Type) [Field F] [NumberField F] (χ : k →+* F) (w : FinitePlace F),
      ∀ p ∈ S, ∀ m, w ((R : F) * χ (p.coeff m)) ≤ 1 := by
  classical
  obtain ⟨R, hR, h⟩ := w422975 (S.biUnion fun p => p.support.image p.coeff)
  refine ⟨R, hR, fun F _ _ χ w p hp m => ?_⟩
  by_cases hm : m ∈ p.support
  · exact h F χ w _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero, map_zero]
    exact zero_le_one

private theorem w580173 {F : Type} [Field F] [NumberField F] {z : v294081 K F}
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A) (w : FinitePlace F)
    (R : ℕ) {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k)
    (ha : ∀ i m, w ((R : F) * w978319 z hk ((a i).coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) := by
  rw [← map_mul, Finset.mul_sum]
  refine w306279.w266678 w _ _ (Real.iSup_nonneg fun i => apply_nonneg w _) fun i _ => ?_
  rw [← mul_assoc, map_mul, map_mul]
  have h1 := w954295 hk hy w R (a i) (ha i) hw
  have h2 : w (z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) :=
    le_ciSup (f := fun i => w (z.val (aeval y (τ i)))) (Set.finite_range _).bddAbove i
  calc w (R : F) * w (z.val (aeval y (a i))) * w (z.val (aeval y (τ i)))
      ≤ 1 * w (z.val (aeval y (τ i))) := mul_le_mul_of_nonneg_right h1 (apply_nonneg w _)
    _ ≤ _ := by rw [one_mul]; exact h2

private theorem w996743 {F : Type} [Field F] [NumberField F] (z : v294081 K F) (y : Fin (r + 1) → K)
    (w : FinitePlace F) {ι' : Type} [Finite ι'] (f : MvPolynomial (Fin (r + 1)) k)
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ⨆ q : Option ι', w (z.val (aeval y (q.elim f τ))) =
      max (w (z.val (aeval y f))) (⨆ i, w (z.val (aeval y (τ i)))) :=
  v786327 (fun q => w (z.val (aeval y (q.elim f τ)))) fun _ => apply_nonneg w _

private theorem w825998 {A B n c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n) (w539986 : A ≤ c)
    (hBc : B ≤ c) (hnc : n ≤ c) (hAB : A * B ≤ c * n) : max A n * max B n ≤ c * n := by
  rcases le_total A n with h | h <;> rcases le_total B n with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    nlinarith
  · rw [max_eq_right h, max_eq_left h']
    nlinarith
  · rw [max_eq_left h, max_eq_right h']
    nlinarith
  · rw [max_eq_left h, max_eq_left h']
    exact hAB

private theorem w756799 (D₁ D₂ : Derivation k K K) {A B : K} (hB : B ≠ 0) :
    D₁ A * D₂ B - D₂ A * D₁ B = B * (D₁ (A / B) * D₂ B - D₂ (A / B) * D₁ B) := by
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem w489629 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x y : F) :
    w (x - y) ≤ max (w x) (w y) := by
  rw [sub_eq_add_neg]
  exact (FinitePlace.add_le w x (-y)).trans (by rw [map_neg_eq_map])

private theorem w714034 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {U : F} (hU : w U < 1) :
    w (1 + U) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w 1 U).trans (by rw [map_one]; exact max_le le_rfl hU.le)
  · have h := FinitePlace.add_le w (1 + U) (-U)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hU)

private theorem w094001 {ν m a G c : ℝ} (hν : 0 ≤ ν) (ha0 : 0 ≤ a) (hG : 0 ≤ G)
    (ha : a ≤ c * ν) (hm : m ≤ a * (G * c)) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log (max m ν) + Real.log (max 1 G) + 2 * Real.log c := by
  have hc0 : 0 ≤ c := by linarith
  have hC : 1 ≤ c ^ 2 * max 1 G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (le_max_left _ _)
  have h := w069308 hν (le_max_right m ν) (c := c ^ 2 * max 1 G) ?_ hC
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  · refine max_le ?_ (by nlinarith)
    calc m ≤ a * (G * c) := hm
      _ ≤ (c * ν) * (max 1 G * c) :=
        mul_le_mul ha (mul_le_mul_of_nonneg_right (le_max_right 1 G) hc0) (by positivity) (by positivity)
      _ = c ^ 2 * max 1 G * ν := by ring

private theorem w575785 {F B : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → Unit → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (w996693 : FinitePlace F → Option B) (w829616 : ∀ w ∉ T, w996693 w = none) (w934459 : ∀ w ∈ T, ∀ i, w (u (w996693 w) i) = 1) :
    w449595 j u (fun _ => none) w996693 = ∑ w ∈ T, Real.log (w (j (w996693 w))) := by
  classical
  unfold w449595
  have h1 : ∑ v : InfinitePlace F, v.mult * Real.log (v (j none)) = 0 := by simp [hj]
  rw [h1, zero_add, finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have : ¬ ∃ i, w (u (w996693 w) i) ≠ 1 := by
      push_neg
      exact w934459 w hw
    rw [if_neg this, sub_zero]
  · intro w hw
    by_contra w738511
    apply hw
    simp [w829616 w w738511, hj, hu]

theorem w933116 [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (hτ : Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = ⊤) :
    ω.v721114 ξ (w806579 ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := w004935 τ
    (show (1 : MvPolynomial (Fin (r + 1)) k) ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) from hτ ▸ Submodule.mem_top)
  obtain ⟨R, hR, w797648⟩ := w659864 (r := r) (Finset.univ.image a)
  refine w473788.v721114.v558824 0 (Finset.univ.image fun l => ξ l / ξ b) fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have w225198 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (w (R : F)) := by
    intro w hw
    have w221876 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have h1 := w580173 hk hy w R a τ
      (fun i m => w797648 F (w978319 z hk) w (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) m) (hT w hw)
    rw [← w210408 hk hy, ← ha, map_one, v511997, map_one, mul_one] at h1
    linarith [Real.log_le_log w221876 h1]
  have hsum := w366439 R hR T
  have hL := w473788.w466381 F
  have w594416 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  rw [ht]
  calc ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))
      ≤ ∑ w ∈ T, -Real.log (w (R : F)) := Finset.sum_le_sum w225198
    _ ≤ finrank ℚ F * Real.log R := hsum
    _ ≤ 0 * ω.w166049 (fun l => z.val (ξ l)) + d * Real.log R * (1 + Real.log |(discr F : ℝ)|) := by
      rw [hd, zero_mul, zero_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) w594416]

theorem w591551 [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (f g : MvPolynomial (Fin (r + 1)) k)
    (hfg : f * g ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hf : ω.v721114 ξ (w806579 ξ b fun q : Option ι' => q.elim f τ))
    (hg : ω.v721114 ξ (w806579 ξ b fun q : Option ι' => q.elim g τ)) :
    ω.v721114 ξ (w806579 ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := w004935 τ hfg
  obtain ⟨R, hR, w797648⟩ := w659864 (r := r) (Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g})
  refine (hf.add hg).mono (Finset.univ.image fun l => ξ l / ξ b) 0 fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ))))) +
      ∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))),
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨T, hT, rfl⟩, le_rfl⟩, ?_⟩
  have w225198 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ)))) +
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))) +
      -Real.log (w (R : F)) := by
    intro w hw
    have w221876 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ w221876).2 (w479527 w R)
    have hle : ∀ p ∈ Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' w221876]
      exact w954295 hk hy w R p (w797648 F (w978319 z hk) w p hp) (hT w hw)
    have w221587 : 0 ≤ ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) :=
      Real.iSup_nonneg fun i => apply_nonneg w _
    have w732638 : ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) ≤ (w (R : F))⁻¹ :=
      Real.iSup_le (fun i => hle _ (by simp)) (inv_nonneg.2 w221876.le)
    have hfg' : w (z.val (aeval (fun l => ξ l / ξ b) f)) * w (z.val (aeval (fun l => ξ l / ξ b) g)) ≤
        (w (R : F))⁻¹ * ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) := by
      have h1 := w580173 hk hy w R a τ
        (fun i m => w797648 F (w978319 z hk) w (a i) (by simp) m) (hT w hw)
      rw [← w210408 hk hy, ← ha, map_mul, v939105 z (w713358 hk hy f) (w713358 hk hy g), map_mul] at h1
      rw [inv_mul_eq_div, le_div_iff₀' w221876]
      exact h1
    rw [w996743 z _ w f τ, w996743 z _ w g τ]
    have := w227535 w221587 (le_max_right _ _) (le_max_right _ _)
      (w825998 (apply_nonneg w _) (apply_nonneg w _) w221587 (hle f (by simp)) (hle g (by simp)) w732638 hfg')
      (max_le (hle f (by simp)) w732638) (max_le (hle g (by simp)) w732638) hc
    rwa [Real.log_inv] at this
  have hsum := w366439 R hR T
  have hL := w473788.w466381 F
  have w594416 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 := Finset.sum_le_sum w225198
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  rw [ht, hd] at *
  nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) w594416]

theorem w212993 [NumberField k] (hρ : v178736 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.w126505 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (w529691 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (w114902 : w626652) {ι' : Type}
    [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {s₁ s₂ : MvPolynomial (Fin (r + 1)) k}
    (h₁ : s₁ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (h₂ : s₂ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (i j : Fin Φ.n)
    (hM : (∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂) ∉ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hs : ω.v721114 ξ (w806579 ξ b fun q : Option ι' => q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)) :
    ω.v721114 ξ (w806579 ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  have hchain : ∀ (c : Fin Φ.n) (s : MvPolynomial (Fin (r + 1)) k),
      aeval (fun l => ξ l / ξ b) (∑ l, d c l * pderiv l s) = Φ.D c (aeval (fun l => ξ l / ξ b) s) := by
    intro c s
    rw [w671996.v259204 (Φ.D c) (fun l => ξ l / ξ b) s, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = _ • Φ.D c (ξ l / ξ b)
    rw [hd c l, map_mul, smul_eq_mul, mul_comm]
  have w441061 : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) := le_sup_right
  have w967500 : aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = Φ.D i (aeval (fun l => ξ l / ξ b) s₁) * Φ.D j (aeval (fun l => ξ l / ξ b) s₂) -
      Φ.D j (aeval (fun l => ξ l / ξ b) s₁) * Φ.D i (aeval (fun l => ξ l / ξ b) s₂) := by
    simp only [map_sub, map_mul, hchain]
  have w621076 : aeval (fun l => ξ l / ξ b) s₁ ≠ 0 := fun h0 => hM (w441061 (by rw [RingHom.mem_ker, w967500, h0]; simp))
  have w914654 : aeval (fun l => ξ l / ξ b) s₂ ≠ 0 := fun h0 => hM (w441061 (by rw [RingHom.mem_ker, w967500, h0]; simp))
  obtain ⟨fn, w044520⟩ : ∃ fn : Fin 2 × Fin 2 × Fin 2 → K, ∀ e p c, fn (e, p, c) = (if p = 0 then 0 else 1) +
      (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) :=
    ⟨fun β => (if β.2.1 = 0 then 0 else 1) +
      (if β.1 = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁), fun _ _ _ => rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin 2 × Fin 2 × Fin 2 → Fin Φ.n, ∀ e p c, idx (e, p, c) = if c = 0 then i else j :=
    ⟨fun β => if β.2.2 = 0 then i else j, fun _ _ _ => rfl⟩
  have w845104 := w114902 k r ι ρ hρ ω K o ξ Φ {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} (fun β => fn β.1) (fun β => idx β.1) (fun β => β.2)
  obtain ⟨a₁, ha₁⟩ := w004935 τ h₁
  obtain ⟨a₂, ha₂⟩ := w004935 τ h₂
  obtain ⟨R, hR, w797648⟩ := w659864 (r := r) (Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪
    Finset.univ.image τ ∪ {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂,
      ∑ l, d j l * pderiv l s₂})
  refine (hs.add w845104).mono (Finset.univ.image (fun l => ξ l / ξ b) ∪ (Finset.univ.image fn ∪
    (Finset.univ.image (fun β => Φ.D (idx β) (fn β)) ∪ Finset.univ.image (fun β => Φ.D (idx β) (fn β) / fn β)))) 0
    fun w396367 => ⟨2 * w396367 * Real.log R, fun F _ _ w223204 z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (by simp)
  have w670631 : ∀ β, fn β ∈ z.A := fun β => hz _ (by simp)
  have hDA : ∀ β, Φ.D (idx β) (fn β) ∈ z.A := fun β => hz _ (by simp)
  have w824098 : ∀ β, Φ.D (idx β) (fn β) / fn β ∈ z.A := fun β => hz _ (by simp)
  obtain ⟨w403562, w610183⟩ : ∃ w403562 : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → F,
      w403562 = fun β => β.elim 1 fun β => z.val (Φ.D (idx β.1) (fn β.1) / fn β.1) := ⟨_, rfl⟩
  obtain ⟨w916375, w391890⟩ : ∃ w916375 : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → Unit → F,
      w916375 = fun β _ => β.elim 1 fun β => z.val (fn β.1) := ⟨_, rfl⟩
  have w225198 : ∀ w ∈ T, ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (w916375 β i') = 1) ∧
      -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) ≤
        -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) + Real.log (w (w403562 β)) +
          2 * -Real.log (w (R : F)) := by
    intro w hw
    have w221876 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ w221876).2 (w479527 w R)
    have w594416 : 0 ≤ -Real.log (w (R : F)) := by
      linarith [Real.log_nonpos w221876.le (w479527 w R)]
    have hle : ∀ p ∈ Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪ Finset.univ.image τ ∪
        {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂, ∑ l, d j l * pderiv l s₂},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' w221876]
      exact w954295 hk hy w R p (w797648 F (w978319 z hk) w p hp) (hT w hw)
    have w221587 : 0 ≤ ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := Real.iSup_nonneg fun q => apply_nonneg w _
    have w109850 : ∀ (s : MvPolynomial (Fin (r + 1)) k) (a : ι' → MvPolynomial (Fin (r + 1)) k),
        aeval (fun l => ξ l / ξ b) s = aeval (fun l => ξ l / ξ b) (∑ q, a q * τ q) →
        (∀ q m, w ((R : F) * w978319 z hk ((a q).coeff m)) ≤ 1) →
        w (z.val (aeval (fun l => ξ l / ξ b) s)) ≤ (w (R : F))⁻¹ * ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := by
      intro s a w994966 ham
      have h1 := w580173 hk hy w R a τ ham (hT w hw)
      rw [← w210408 hk hy, ← w994966] at h1
      rw [inv_mul_eq_div, le_div_iff₀' w221876]
      exact h1
    have hs₁ := w109850 s₁ a₁ ha₁ fun q m => w797648 F (w978319 z hk) w (a₁ q) (by simp) m
    have hs₂ := w109850 s₂ a₂ ha₂ fun q m => w797648 F (w978319 z hk) w (a₂ q) (by simp) m
    rw [w996743 z _ w _ τ]
    generalize (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) = ν at w221587 hs₁ hs₂ ⊢
    have w714237 : ∀ (e : Fin 2) (w114542 w563522 : MvPolynomial (Fin (r + 1)) k) (c₁ c₂ : Fin Φ.n),
        (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) =
          aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522 →
        aeval (fun l => ξ l / ξ b) w563522 ≠ 0 → (c₁ = i ∧ c₂ = j ∨ c₁ = j ∧ c₂ = i) →
        aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = aeval (fun l => ξ l / ξ b) w563522 * (Φ.D c₁ (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522) * Φ.D c₂ (aeval (fun l => ξ l / ξ b) w563522) -
          Φ.D c₂ (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522) * Φ.D c₁ (aeval (fun l => ξ l / ξ b) w563522)) →
        w (z.val (aeval (fun l => ξ l / ξ b) w114542)) ≤ w (z.val (aeval (fun l => ξ l / ξ b) w563522)) →
        w (z.val (aeval (fun l => ξ l / ξ b) w563522)) ≤ (w (R : F))⁻¹ * ν →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l w563522))) ≤ (w (R : F))⁻¹ →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l w563522))) ≤ (w (R : F))⁻¹ →
        ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (w916375 β i') = 1) ∧
          -Real.log ν ≤ -Real.log (max (w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))))) ν) + Real.log (w (w403562 β)) +
            2 * -Real.log (w (R : F)) := by
      intro e w114542 w563522 c₁ c₂ hbase hD w348897 w160648 w574403 w149305 he₁ he₂
      have w144653 : aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522 ∈ z.A := by
        have := w670631 (e, 0, 0)
        rwa [w044520, if_pos rfl, zero_add, hbase] at this
      have w052314 : ∀ c : Fin 2, Φ.D (if c = 0 then i else j) (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522) ∈ z.A := fun c => by
        have := hDA (e, 0, c)
        rwa [w044520, hidx, if_pos rfl, zero_add, hbase] at this
      have w091074 : ∀ c, (c = i ∨ c = j) → Φ.D c (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522) ∈ z.A := by
        rintro c (rfl | rfl)
        · simpa using w052314 0
        · simpa using w052314 1
      have hc₁ : c₁ = i ∨ c₁ = j := by rcases w348897 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      have hc₂ : c₂ = i ∨ c₂ = j := by rcases w348897 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
      have w926280 : z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))) = z.val (aeval (fun l => ξ l / ξ b) w563522) *
          (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l w563522)) -
            z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l w563522))) := by
        rw [w160648, ← hchain c₂ w563522, ← hchain c₁ w563522,
          v939105 z (w713358 hk hy _) (z.A.sub_mem (z.A.mul_mem (w091074 c₁ hc₁) (w713358 hk hy _))
            (z.A.mul_mem (w091074 c₂ hc₂) (w713358 hk hy _))),
          v701206 z (z.A.mul_mem (w091074 c₁ hc₁) (w713358 hk hy _)) (z.A.mul_mem (w091074 c₂ hc₂) (w713358 hk hy _)),
          v939105 z (w091074 c₁ hc₁) (w713358 hk hy _), v939105 z (w091074 c₂ hc₂) (w713358 hk hy _)]
      have w736210 : 0 ≤ max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522))))
          (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)))) := le_max_of_le_left (apply_nonneg w _)
      have w542088 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) w563522)) *
          (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)))) * (w (R : F))⁻¹) := by
        have key : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) w563522)) *
            (max (w (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522))))
              (w (z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)))) * (w (R : F))⁻¹) := by
          rw [w926280, map_mul]
          refine mul_le_mul_of_nonneg_left ((w489629 w _ _).trans (max_le ?_ ?_)) (apply_nonneg w _)
          · rw [map_mul]
            exact mul_le_mul (le_max_left _ _) he₂ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
          · rw [map_mul]
            exact mul_le_mul (le_max_right _ _) he₁ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
        rcases w348897 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key
        · rwa [max_comm] at key
      by_cases hD0 : w (z.val (aeval (fun l => ξ l / ξ b) w563522)) = 0
      · refine ⟨none, fun _ => by simp [w391890], ?_⟩
        have hm0 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) = 0 :=
          le_antisymm (by simpa [hD0] using w542088) (apply_nonneg w _)
        rw [hm0, max_eq_right w221587, w610183]
        simp only [Option.elim_none, map_one, Real.log_one]
        linarith
      have w348293 : 0 < w (z.val (aeval (fun l => ξ l / ξ b) w563522)) := lt_of_le_of_ne (apply_nonneg w _) (Ne.symm hD0)
      have hUle : w (z.val (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)) ≤ 1 := by
        have hmul : z.val (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522) * z.val (aeval (fun l => ξ l / ξ b) w563522) = z.val (aeval (fun l => ξ l / ξ b) w114542) := by
          rw [← v939105 z w144653 (w713358 hk hy _), div_mul_cancel₀ _ hD]
        have h2 := congrArg w hmul
        rw [map_mul] at h2
        nlinarith
      obtain ⟨β, w934459, w463900⟩ : ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (w916375 β i') = 1) ∧
          Real.log (w (w403562 β)) = Real.log (max 1 (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)))))) := by
        by_cases hG : max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)))) ≤ 1
        · refine ⟨none, fun _ => by simp [w391890], ?_⟩
          rw [w610183, max_eq_left hG]
          simp
        push_neg at hG
        obtain ⟨cs, hcs⟩ : ∃ cs : Fin 2, w (z.val (Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522))) =
            max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)))) (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)))) := by
          rcases le_total (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)))) with h | h
          · exact ⟨1, by simp [max_eq_right h]⟩
          · exact ⟨0, by simp [max_eq_left h]⟩
        obtain ⟨w603763, hps⟩ : ∃ w603763 : Fin 2, w603763 = if w (z.val (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)) = 1 then 0 else 1 :=
          ⟨_, rfl⟩
        have w442577 : fn (e, w603763, cs) = (if w603763 = 0 then 0 else 1) + aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522 := by
          rw [w044520, hbase]
        have w855022 : Φ.D (idx (e, w603763, cs)) (fn (e, w603763, cs)) =
            Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522) := by
          rw [w442577, hidx, map_add]
          split_ifs <;> simp
        have w564942 : Φ.D (idx (e, w603763, cs)) (fn (e, w603763, cs)) ≠ 0 := by
          intro h0
          rw [w855022] at h0
          rw [h0, v767216, map_zero] at hcs
          linarith
        have hw1 : w (z.val (fn (e, w603763, cs))) = 1 := by
          rw [w442577]
          by_cases w721042 : w (z.val (aeval (fun l => ξ l / ξ b) w114542 / aeval (fun l => ξ l / ξ b) w563522)) = 1
          · rw [hps, if_pos w721042, if_pos rfl, zero_add]
            exact w721042
          · rw [hps, if_neg w721042, if_neg (by decide), v854966 z z.A.one_mem w144653, v511997]
            exact w714034 w (lt_of_le_of_ne hUle w721042)
        refine ⟨some ⟨(e, w603763, cs), w564942⟩, fun _ => by simpa [w391890] using hw1, ?_⟩
        have w648187 : fn (e, w603763, cs) ≠ 0 := fun h => w564942 (by rw [h, map_zero])
        have w219563 : z.val (Φ.D (idx (e, w603763, cs)) (fn (e, w603763, cs)) / fn (e, w603763, cs)) * z.val (fn (e, w603763, cs)) =
            z.val (Φ.D (idx (e, w603763, cs)) (fn (e, w603763, cs))) := by
          rw [← v939105 z (w824098 _) (w670631 _), div_mul_cancel₀ _ w648187]
        have h2 := congrArg w w219563
        rw [map_mul, hw1, mul_one] at h2
        rw [w610183, max_eq_right hG.le]
        simp only [Option.elim_some]
        rw [h2, w855022, hcs]
      have h := w094001 w221587 (apply_nonneg w _) w736210 w149305 w542088 hc
      rw [Real.log_inv, ← w463900] at h
      exact ⟨β, w934459, h⟩
    rcases le_total (w (z.val (aeval (fun l => ξ l / ξ b) s₁))) (w (z.val (aeval (fun l => ξ l / ξ b) s₂))) with w574403 | w574403
    · exact w714237 0 s₁ s₂ i j (by simp) w914654 (Or.inl ⟨rfl, rfl⟩)
        (w967500.trans (w756799 (Φ.D i) (Φ.D j) w914654)) w574403 hs₂ (hle _ (by simp)) (hle _ (by simp))
    · refine w714237 1 s₂ s₁ j i (by simp) w621076 (Or.inr ⟨rfl, rfl⟩) ?_ w574403 hs₁ (hle _ (by simp)) (hle _ (by simp))
      rw [w967500, ← w756799 (Φ.D j) (Φ.D i) w621076]
      ring
  choose w996693 w829616 using w225198
  obtain ⟨w057020, w845685⟩ : ∃ w057020 : FinitePlace F → Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, w057020 = fun w => if h : w ∈ T then w996693 w h else none :=
    ⟨_, rfl⟩
  have hsum := w575785 w403562 w916375 (by rw [w610183]; rfl) (fun _ => by rw [w391890]; rfl) T w057020
    (fun w hw => by simp only [w845685, dif_neg hw]) (fun w hw i' => by simp only [w845685, dif_pos hw]; exact (w829616 w hw).1 i')
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      w449595 w403562 w916375 (fun _ => none) w057020,
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, w057020, by rw [w610183, w391890]⟩, le_rfl⟩, ?_⟩
  have hR' := w366439 R hR T
  have hL := w473788.w466381 F
  have w594416 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 : t ≤ (∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      (∑ w ∈ T, Real.log (w (w403562 (w057020 w)))) + 2 * ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [ht]
    calc ∑ w ∈ T, -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))))
        ≤ ∑ w ∈ T, (-Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) +
            Real.log (w (w403562 (w057020 w))) + 2 * -Real.log (w (R : F))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have := (w829616 w hw).2
          simp only [w845685, dif_pos hw]
          exact this
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  rw [w223204] at hR'
  nlinarith [mul_nonneg (Nat.cast_nonneg w396367 : (0 : ℝ) ≤ w396367) w594416]

theorem w200831 [NumberField k] (hρ : v178736 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.w126505 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (w529691 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (w114902 : w626652)
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) :
    ∀ (ι' : Type) [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k),
      Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J →
      (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), w309589 k (fun l => ξ l / ξ b) x →
        (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
      ω.v721114 ξ (w806579 ξ b τ) := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro ι' _ τ w513829 hH
  have w855606 : ∀ f : MvPolynomial (Fin (r + 1)) k,
      Ideal.span (Set.range fun q : Option ι' => q.elim f τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J ⊔ Ideal.span {f} := fun f => by
    have hr : Set.range (fun q : Option ι' => q.elim f τ) = insert f (Set.range τ) := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        cases q with
        | none => exact Set.mem_insert _ _
        | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    rw [hr, Ideal.span_insert, ← w513829, sup_assoc]
    exact sup_comm _ _
  have w837062 : ∀ f : MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
      w309589 k (fun l => ξ l / ξ b) x → (∀ q : Option ι', aeval x (q.elim f τ) = 0) →
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n :=
    fun f L _ _ x hx h0 => hH L x hx fun i => h0 (some i)
  have hlt : ∀ f, f ∉ J → J < J ⊔ Ideal.span {f} := fun f hf =>
    lt_of_le_of_ne le_sup_left fun h => hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  by_cases htop : J = ⊤
  · exact w933116 ξ b τ (w513829.trans htop)
  by_cases hprime : J.IsPrime
  · have w441061 : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ J := w513829 ▸ le_sup_right
    have w592256 := hH (w285482 J) (v452367 J)
      (fun q hq => (w344584 J q).2 (w441061 (RingHom.mem_ker.2 hq)))
      fun i => (w344584 J _).2 (w513829 ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨s₁, h₁, s₂, h₂, i, j, hM⟩ := w817958 hρ Φ hb w529691 hd J w441061 w592256
    exact w212993 hρ Φ hb w529691 hd w114902 τ (w513829 ▸ h₁) (w513829 ▸ h₂) i j (w513829 ▸ hM)
      (ih _ (hlt _ hM) (Option ι') _ (w855606 _) (w837062 _))
  · obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ J ∧ f ∉ J ∧ g ∉ J := by
      by_contra hcon
      push_neg at hcon
      exact hprime ⟨htop, fun {f g} h => or_iff_not_imp_left.2 (hcon f g h)⟩
    exact w591551 ξ b τ f g (w513829 ▸ hfg) (ih _ (hlt f hf) (Option ι') _ (w855606 f) (w837062 f))
      (ih _ (hlt g hg) (Option ι') _ (w855606 g) (w837062 g))

end w869816

theorem w624928 : w869816 := by
  intro w114902 k _ _ r ι ρ hρ ω K _ _ o ξ Φ _ b hb w529691 ι' _ τ hτ
  obtain ⟨d, hd⟩ := w726105.w752993 Φ hb
  exact w869816.w200831 hρ Φ hb w529691 hd w114902 _ ι' τ rfl fun L _ _ x hx h0 => hτ L x hx h0

end w387988.w430892
