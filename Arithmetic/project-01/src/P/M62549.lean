module
public import P.M72827
public import P.M58529
public import P.M79849
public import P.M50897

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Filter Topology w977985

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
  {hM : 0 < M} {b : w935068 g M}

private abbrev w106692 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z : Fin g → ℂ) : w935068 g M → ℂ :=
  fun c => w304546 M τ z c / w304546 M τ z b

private def w067323 (hM : 0 < M) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (b c : w935068 g M) : w837537 hM ρ b :=
  ⟨w944897 hM ρ c / w944897 hM ρ b, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩

private def w679276 (hM : 0 < M) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (b : w935068 g M) (Q : MvPolynomial (w935068 g M) L) : w837537 hM ρ b :=
  aeval (w067323 hM ρ b) Q

private theorem w092227 (hb : w944897 hM ρ b ≠ 0) :
    ρ (X b) ≠ 0 ∧ ρ (X (w450659 hM)) ≠ 0 := by
  have h1 : ((w944897 hM ρ b : w508860 hM ρ) : F) ≠ 0 := fun h =>
    hb (Subtype.ext h)
  exact div_ne_zero_iff.mp h1

private theorem w457479 (hb : w944897 hM ρ b ≠ 0) (c : w935068 g M) :
    ((w944897 hM ρ c / w944897 hM ρ b : w508860 hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  have h0 := (w092227 hb).2
  change (ρ (X c) / ρ (X (w450659 hM))) / (ρ (X b) / ρ (X (w450659 hM))) = _
  exact div_div_div_cancel_right₀ h0 _ _

private theorem w460332 (hS : w192698 i τ ρ) (hb : w944897 hM ρ b ≠ 0)
    (c : w935068 g M) :
    ∀ᶠ z in w725946 g, w912755 i τ (w944897 hM ρ c / w944897 hM ρ b) z =
      w304546 M τ z c / w304546 M τ z b := by
  filter_upwards [w300931 hS (w092227 hb).1 (w457479 hb c)]
    with z hz
  change w130615 i τ ρ
    ((w944897 hM ρ c / w944897 hM ρ b : w508860 hM ρ) : F) z = _
  rw [hz.2]
  simp [w477323, w029429]

private theorem w110454 (hS : w192698 i τ ρ) (hb : w944897 hM ρ b ≠ 0)
    (Q : MvPolynomial (w935068 g M) L) :
    ∀ᶠ z in w725946 g,
      w912755 i τ ((w679276 hM ρ b Q : w837537 hM ρ b) : w508860 hM ρ) z =
        eval (w106692 M τ b z) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [w784208 (hM := hM) hS a] with z hz
    simpa [w679276] using hz
  | add p q hp hq =>
    filter_upwards [hp, hq, w051883 hS (w679276 hM ρ b p : w508860 hM ρ)
      (w679276 hM ρ b q)] with z h1 h2 h3
    have : ((w679276 hM ρ b (p + q) : w837537 hM ρ b) : w508860 hM ρ) =
        (w679276 hM ρ b p : w508860 hM ρ) + w679276 hM ρ b q := by
      simp [w679276]
    rw [this, h3, h1, h2, map_add, eval_add]
  | mul_X p c hp =>
    filter_upwards [hp, w460332 hS hb c,
      w518967 hS (w679276 hM ρ b p : w508860 hM ρ)
        (w944897 hM ρ c / w944897 hM ρ b)] with z h1 h2 h3
    have : ((w679276 hM ρ b (p * X c) : w837537 hM ρ b) : w508860 hM ρ) =
        (w679276 hM ρ b p : w508860 hM ρ) *
          (w944897 hM ρ c / w944897 hM ρ b) := by
      simp [w679276, w067323]
    rw [this, h3, h1, h2, map_mul, eval_mul, map_X, eval_X]

private theorem w706042 (φ : w837537 hM ρ b →+* ℂ) (z₀ : Fin g → ℂ)
    (w330347 : ∀ a : L, φ (algebraMap L (w837537 hM ρ b) a) = i a)
    (w290478 : ∀ c, φ (w067323 hM ρ b c) = w304546 M τ z₀ c / w304546 M τ z₀ b)
    (Q : MvPolynomial (w935068 g M) L) :
    φ (w679276 hM ρ b Q) = eval (w106692 M τ b z₀) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [w679276, w330347]
  | add p q hp hq => simp only [w679276, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p c hp =>
    simp only [w679276, map_mul, aeval_X, map_X, eval_X] at hp ⊢
    rw [hp, w290478]

private theorem w714883 (hb : w944897 hM ρ b ≠ 0) (r : w508860 hM ρ) :
    ∃ Qs w297251 : MvPolynomial (w935068 g M) L,
      ((w679276 hM ρ b w297251 : w837537 hM ρ b) : w508860 hM ρ) ≠ 0 ∧
      r * (w679276 hM ρ b w297251 : w837537 hM ρ b) = w679276 hM ρ b Qs := by
  have h0 := (w092227 hb).2
  have w313712 : w944897 hM ρ (w450659 hM) = 1 := Subtype.ext (div_self h0)
  obtain ⟨x, hx⟩ := r
  refine IntermediateField.adjoin_induction (F := L)
    (s := Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))
    (p := fun x hx => ∃ Qs w297251 : MvPolynomial (w935068 g M) L,
      ((w679276 hM ρ b w297251 : w837537 hM ρ b) : w508860 hM ρ) ≠ 0 ∧
      (⟨x, hx⟩ : w508860 hM ρ) * (w679276 hM ρ b w297251 : w837537 hM ρ b) =
        w679276 hM ρ b Qs) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨c, rfl⟩
    refine ⟨X c, X (w450659 hM), ?_, ?_⟩
    · simp only [w679276, aeval_X, w067323, w313712]
      exact div_ne_zero one_ne_zero hb
    · simp only [w679276, aeval_X, w067323, w313712]
      change w944897 hM ρ c * (1 / w944897 hM ρ b) = w944897 hM ρ c / w944897 hM ρ b
      rw [mul_one_div]
  · intro a
    refine ⟨C a, 1, by simp [w679276], ?_⟩
    simp only [w679276, map_one, aeval_C, OneMemClass.coe_one, mul_one]
    rfl
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, ?_, ?_⟩
    · simp only [w679276, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [w679276, map_mul, map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
        at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : w508860 hM ρ) + ⟨y, hy⟩) * _ = _
      linear_combination
        (↑(aeval (w067323 hM ρ b) t₂) : w508860 hM ρ) * h₁ +
        (↑(aeval (w067323 hM ρ b) t₁) : w508860 hM ρ) * h₂
  · rintro x hx ⟨s₁, t₁, ht₁, h₁⟩
    by_cases hs : ((w679276 hM ρ b s₁ : w837537 hM ρ b) : w508860 hM ρ) = 0
    · refine ⟨0, 1, by simp [w679276], ?_⟩
      have hx0 : (⟨x, hx⟩ : w508860 hM ρ) = 0 := by
        rw [hs] at h₁
        exact (mul_eq_zero.mp h₁).resolve_right ht₁
      change (⟨x, hx⟩ : w508860 hM ρ)⁻¹ * _ = _
      rw [hx0, inv_zero, zero_mul, w679276, map_zero, ZeroMemClass.coe_zero]
    · refine ⟨t₁, s₁, hs, ?_⟩
      have hx0 : (⟨x, hx⟩ : w508860 hM ρ) ≠ 0 := by
        rintro h
        rw [h, zero_mul] at h₁
        exact hs h₁.symm
      change (⟨x, hx⟩ : w508860 hM ρ)⁻¹ * _ = _
      rw [← h₁, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * s₂, t₁ * t₂, ?_, ?_⟩
    · simp only [w679276, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [w679276, map_mul, MulMemClass.coe_mul] at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : w508860 hM ρ) * ⟨y, hy⟩) * _ = _
      linear_combination
        ((⟨y, hy⟩ : w508860 hM ρ) *
          (↑(aeval (w067323 hM ρ b) t₂) : w508860 hM ρ)) * h₁ +
        (↑(aeval (w067323 hM ρ b) s₁) : w508860 hM ρ) * h₂

private theorem w664592 (hS : w192698 i τ ρ)
    (w418712 : ∀ (n : ℕ) (r : Fin n → w508860 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * w692027 i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → w508860 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : w837537 hM ρ b →+* ℂ)
    (hAlg : ∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
      ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : w508860 hM ρ)) : F) z = φ k)
    (s t : w837537 hM ρ b) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (x y : Fin n → w837537 hM ρ b),
      (∀ᵐ z, ∑ j, c j *
        w912755 i τ ((s * x j - t * y j : w837537 hM ρ b) : w508860 hM ρ) z = 0) →
      ∑ j, c j * φ (x j) ≠ 0 → ∃ u v : w837537 hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  intro n
  induction n with
  | zero => intro c x y _ h; simp at h
  | succ n ih =>
    intro c x y hz w713276
    set w : Fin (n + 1) → w837537 hM ρ b := fun k => s * x k - t * y k with hw
    have hc : c ≠ 0 := by rintro rfl; simp at w713276
    obtain ⟨e, he, w183632, hsum⟩ := w418712 (n + 1) (fun k => (w k : w508860 hM ρ)) c hc hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp w183632
    have halg : ∀ k, IsAlgebraic L (e k / e j) := fun k =>
      mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr (he k))
        (mem_algebraicClosure_iff.mpr (he j)))
    set a : Fin (n + 1) → w837537 hM ρ b :=
      fun k => ⟨e k / e j, Algebra.subset_adjoin (Or.inl (halg k))⟩ with ha
    have haj : a j = 1 := Subtype.ext (div_self hj)
    have hW : ((∑ k, a k * w k : w837537 hM ρ b) : w508860 hM ρ) = 0 := by
      have : ((∑ k, a k * w k : w837537 hM ρ b) : w508860 hM ρ) =
          (∑ k, e k * (w k : w508860 hM ρ)) / e j := by
        rw [Finset.sum_div]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        change e k / e j * _ = _
        ring
      rw [this, hsum, zero_div]
    set X' := ∑ k, a k * x k
    set Y' := ∑ k, a k * y k
    have hrel : s * X' = t * Y' := by
      have h1 : s * X' - t * Y' = ∑ k, a k * w k := by
        simp only [X', Y', hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [← sub_eq_zero, h1]
      exact Subtype.ext hW
    by_cases hX : φ X' = 0
    swap
    · exact ⟨X', Y', hX, hrel⟩
    have hX2 : φ (x j) + ∑ k, φ (a (j.succAbove k)) * φ (x (j.succAbove k)) = 0 := by
      have := hX
      simp only [X', map_sum, map_mul] at this
      rw [Fin.sum_univ_succAbove _ j, haj, map_one, one_mul] at this
      exact this
    have hA : ∀ᵐ z, ∑ k, φ (a k) * w912755 i τ (w k : w508860 hM ρ) z = 0 := by
      have h0 : ∀ᶠ z in w725946 g, w912755 i τ (0 : w508860 hM ρ) z = 0 := by
        filter_upwards [w784208 (hM := hM) hS 0] with z hz
        simpa using hz
      filter_upwards [w290909 (w462716 hS Finset.univ
          (fun k => (a k : w508860 hM ρ) * (w k : w508860 hM ρ))),
        w290909 ((Filter.eventually_all (ι := Fin (n + 1))).2 fun k =>
          w518967 hS (a k : w508860 hM ρ) (w k)),
        ae_all_iff.2 fun k => hAlg (a k) (halg k), w290909 h0] with z h1 h2 h3 h4
      have hW' : (∑ k, (a k : w508860 hM ρ) * (w k : w508860 hM ρ)) = 0 := by
        rw [← hW]
        push_cast
        rfl
      rw [hW', h4] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2 k, show w912755 i τ (a k : w508860 hM ρ) z = φ (a k) from h3 k]
    refine ih (fun k => c (j.succAbove k) - c j * φ (a (j.succAbove k)))
      (fun k => x (j.succAbove k)) (fun k => y (j.succAbove k)) ?_ ?_
    · filter_upwards [hz, hA] with z h1 h2
      rw [Fin.sum_univ_succAbove _ j] at h1 h2
      rw [haj, map_one, one_mul] at h2
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change c j * _ + ∑ k, c (j.succAbove k) * _ = 0 at h1
      linear_combination h1 - c j * h2
    · intro h
      apply w713276
      rw [Fin.sum_univ_succAbove _ j]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
      linear_combination h + c j * hX2

private theorem w444768 (hS : w192698 i τ ρ)
    (w418712 : ∀ (n : ℕ) (r : Fin n → w508860 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * w692027 i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → w508860 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : w837537 hM ρ b →+* ℂ)
    (hAlg : ∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
      ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : w508860 hM ρ)) : F) z = φ k)
    (s t : w837537 hM ρ b) {ι : Type} [Fintype ι] (c : ι → ℂ) (x y : ι → w837537 hM ρ b)
    (hz : ∀ᵐ z, ∑ j, c j *
        w912755 i τ ((s * x j - t * y j : w837537 hM ρ b) : w508860 hM ρ) z = 0)
    (w713276 : ∑ j, c j * φ (x j) ≠ 0) : ∃ u v : w837537 hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  set e := Fintype.equivFin ι
  refine w664592 hS w418712 φ hAlg s t (Fintype.card ι) (c ∘ e.symm) (x ∘ e.symm)
    (y ∘ e.symm) ?_ ?_
  · filter_upwards [hz] with z hz
    rw [← hz]
    exact e.symm.sum_comp (fun j => c j *
      w912755 i τ ((s * x j - t * y j : w837537 hM ρ b) : w508860 hM ρ) z)
  · rwa [show ∑ k, (c ∘ e.symm) k * φ ((x ∘ e.symm) k) = ∑ j, c j * φ (x j) from
      e.symm.sum_comp (fun j => c j * φ (x j))]

private theorem w511572 {σ : Type} (v : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval v P = ∑ d ∈ P.support, P.coeff d * eval v (monomial d 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, eval_monomial, one_mul]

private theorem w438004 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : w935068 g M) (P : MvPolynomial (w935068 g M) ℂ) (w : w748910 M τ b) :
    aeval (w225383 M τ b) P w = eval (w106692 M τ b w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp, w225383, w106692]

theorem w680491 : w195963 := by
  intro hAn w418712 hDiv g
  obtain ⟨M₁, hM₁, w418712⟩ := w418712 g
  obtain ⟨M₂, hM₂, hDiv⟩ := hDiv g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ w330347 hAlg hz₀ w290478 r hr
  obtain ⟨H, U, hU, w695955, w249842, hae⟩ := hr
  have w520289 := w418712 M hM ((Dvd.intro _ rfl).trans hdvd) τ hτ L i y hy F ρ hρ
  have hDiv' := hDiv M hM ((Dvd.intro_left _ rfl).trans hdvd) τ hτ b
  have hθ : ∀ c, Continuous fun z => w304546 M τ z c := fun c =>
    (differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn).continuous
  have hS : w192698 i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn,
      fun Q hQ => w329383 hAn w578327 g M τ hτ L i Q hQ⟩
  have w201546 : ∀ c, φ (w067323 hM ρ b c) =
      w304546 M τ z₀ c / w304546 M τ z₀ b := w290478
  have hb : w944897 hM ρ b ≠ 0 := by
    intro h0
    have h1 := w201546 b
    have h2 : w067323 hM ρ b b = 0 := Subtype.ext (by simp [w067323, h0])
    rw [h2, map_zero, div_self hz₀] at h1
    exact zero_ne_one h1
  obtain ⟨Qs, w297251, w717004, w098450⟩ := w714883 hb r
  set Ps := map i Qs
  set w300491 := map i w297251
  set V := U ∩ {z | w304546 M τ z b ≠ 0} with hV
  have hVo : IsOpen V := hU.inter (isOpen_ne_fun (hθ b) continuous_const)
  have hcont : ∀ P : MvPolynomial (w935068 g M) ℂ,
      ContinuousOn (fun z => eval (w106692 M τ b z) P)
        {z | w304546 M τ z b ≠ 0} := fun P =>
    (continuous_eval P).comp_continuousOn
      (continuousOn_pi.2 fun c => (hθ c).continuousOn.div (hθ b).continuousOn fun _ hz => hz)
  have w214820 : Set.EqOn (fun z => eval (w106692 M τ b z) Ps)
      (fun z => eval (w106692 M τ b z) w300491 * H z) V := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Fin g → ℂ))) ?_ hVo
      ((hcont Ps).mono Set.inter_subset_right)
      (((hcont w300491).mono Set.inter_subset_right).mul
        (w249842.continuousOn.mono Set.inter_subset_left))
    have h1 : ∀ᵐ z ∂(volume.restrict V), w912755 i τ r z = H z :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hae
    filter_upwards [h1, ae_restrict_of_ae (w290909 (w110454 hS hb Qs)),
      ae_restrict_of_ae (w290909 (w110454 hS hb w297251)),
      ae_restrict_of_ae (w290909 (w518967 hS r
        (w679276 hM ρ b w297251 : w508860 hM ρ)))] with z h1 h2 h3 h4
    rw [← h2, ← w098450, h4, h1, h3, mul_comm]
  have hmem : ∀ P, aeval (w225383 M τ b) P ∈ w558961 M τ b := fun P => by
    rw [w558961, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  obtain ⟨u, v, hu0, huv⟩ := hDiv' ⟨z₀, hz₀⟩ ⟨_, hmem Ps⟩ ⟨_, hmem w300491⟩ ⟨H, w249842 z₀ w695955, by
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds
      (show (⟨z₀, hz₀⟩ : w748910 M τ b) ∈ Subtype.val ⁻¹' U from w695955)] with w hw
    rw [w438004, w438004]
    exact w214820 ⟨hw, w.2⟩⟩
  have hsurj : ∀ u : w558961 M τ b, ∃ P,
      (u : w748910 M τ b → ℂ) = aeval (w225383 M τ b) P := fun u => by
    have : (u : w748910 M τ b → ℂ) ∈ Algebra.adjoin ℂ (Set.range (w225383 M τ b)) :=
      u.2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  obtain ⟨w205455, w577635⟩ := hsurj u
  obtain ⟨w996845, w403388⟩ := hsurj v
  have w990265 : ∀ z, w304546 M τ z b ≠ 0 →
      eval (w106692 M τ b z) Ps * eval (w106692 M τ b z) w205455 =
        eval (w106692 M τ b z) w300491 * eval (w106692 M τ b z) w996845 := by
    intro z hz
    have := congrFun (congrArg Subtype.val huv) ⟨z, hz⟩
    simp only [MulMemClass.coe_mul, Pi.mul_apply, w577635, w403388] at this
    change aeval (w225383 M τ b) Ps _ * _ = aeval (w225383 M τ b) w300491 _ * _
      at this
    simpa only [w438004] using this
  have w752010 : eval (w106692 M τ b z₀) w205455 ≠ 0 := by
    have := hu0
    rw [w577635, w438004] at this
    exact this
  set ι := w205455.support ⊕ w996845.support
  set c : ι → ℂ := Sum.elim (fun d => w205455.coeff d) (fun d => w996845.coeff d)
  set w430436 : ι → MvPolynomial (w935068 g M) L :=
    Sum.elim (fun d => monomial (d : w935068 g M →₀ ℕ) 1) (fun _ => 0)
  set w027923 : ι → MvPolynomial (w935068 g M) L :=
    Sum.elim (fun _ => 0) (fun d => monomial (d : w935068 g M →₀ ℕ) 1)
  have w511358 : ∀ᵐ z, w304546 M τ z b ≠ 0 := by
    have := w578327 g (fun z => w304546 M τ z b) (hAn g M τ hτ b)
      ⟨z₀, hz₀⟩
    exact ae_iff.2 (by simpa using this)
  refine (w444768 hS w520289 φ hAlg (w679276 hM ρ b Qs)
    (w679276 hM ρ b w297251) c (fun k => w679276 hM ρ b (w430436 k))
    (fun k => w679276 hM ρ b (w027923 k)) ?_ ?_).elim fun u' huv' => ?_
  · filter_upwards [w511358, w290909 (w110454 hS hb Qs),
      w290909 (w110454 hS hb w297251),
      w290909 ((Filter.eventually_all (ι := ι)).2 fun k =>
        w110454 hS hb (w430436 k)),
      w290909 ((Filter.eventually_all (ι := ι)).2 fun k =>
        w110454 hS hb (w027923 k)),
      w290909 ((Filter.eventually_all (ι := ι)).2 fun k =>
        w051883 hS ((w679276 hM ρ b Qs : w508860 hM ρ) *
          (w679276 hM ρ b (w430436 k) : w508860 hM ρ))
          (-((w679276 hM ρ b w297251 : w508860 hM ρ) *
          (w679276 hM ρ b (w027923 k) : w508860 hM ρ)))),
      w290909 ((Filter.eventually_all (ι := ι)).2 fun k =>
        w205783 hS ((w679276 hM ρ b w297251 : w508860 hM ρ) *
          (w679276 hM ρ b (w027923 k) : w508860 hM ρ))),
      w290909 ((Filter.eventually_all (ι := ι)).2 fun k =>
        w518967 hS (w679276 hM ρ b Qs : w508860 hM ρ)
          (w679276 hM ρ b (w430436 k) : w508860 hM ρ)),
      w290909 ((Filter.eventually_all (ι := ι)).2 fun k =>
        w518967 hS (w679276 hM ρ b w297251 : w508860 hM ρ)
          (w679276 hM ρ b (w027923 k) : w508860 hM ρ))]
      with z hz hs ht hx hy w081924 hneg hm1 w304552
    have hk : ∀ k, w912755 i τ ((w679276 hM ρ b Qs * w679276 hM ρ b (w430436 k) -
        w679276 hM ρ b w297251 * w679276 hM ρ b (w027923 k) : w837537 hM ρ b) :
          w508860 hM ρ) z =
        eval (w106692 M τ b z) Ps * eval (w106692 M τ b z) (map i (w430436 k)) -
        eval (w106692 M τ b z) w300491 * eval (w106692 M τ b z) (map i (w027923 k)) := by
      intro k
      have : ((w679276 hM ρ b Qs * w679276 hM ρ b (w430436 k) -
          w679276 hM ρ b w297251 * w679276 hM ρ b (w027923 k) : w837537 hM ρ b) :
            w508860 hM ρ) =
          (w679276 hM ρ b Qs : w508860 hM ρ) *
            (w679276 hM ρ b (w430436 k) : w508860 hM ρ) +
          -((w679276 hM ρ b w297251 : w508860 hM ρ) *
            (w679276 hM ρ b (w027923 k) : w508860 hM ρ)) := by
        push_cast
        ring
      rw [this, w081924 k, hneg k, hm1 k, w304552 k, hs, ht, hx k, hy k]
      ring
    simp only [hk]
    rw [Fintype.sum_sum_type]
    simp only [c, w430436, w027923, Sum.elim_inl, Sum.elim_inr, map_zero, mul_zero, zero_sub,
      sub_zero, map_monomial, map_one, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort w205455.support (fun d => w205455.coeff d * (eval (w106692 M τ b z) Ps *
        eval (w106692 M τ b z) (monomial d 1))),
      Finset.sum_coe_sort w996845.support (fun d => w996845.coeff d * (eval (w106692 M τ b z) w300491 *
        eval (w106692 M τ b z) (monomial d 1)))]
    have e1 := w511572 (w106692 M τ b z) w205455
    have e2 := w511572 (w106692 M τ b z) w996845
    have h := w990265 z hz
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum] at h
    rw [← sub_eq_add_neg, sub_eq_zero]
    convert h using 2 <;> ring
  · rw [Fintype.sum_sum_type]
    simp only [c, w430436, Sum.elim_inl, Sum.elim_inr, w706042 φ z₀ w330347 w201546, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, map_monomial, map_one]
    rw [Finset.sum_coe_sort w205455.support (fun d => w205455.coeff d *
      eval (w106692 M τ b z₀) (monomial d 1)), ← w511572]
    exact w752010
  obtain ⟨v', hu', huv'⟩ := huv'
  refine ⟨v', u', hu', mul_left_cancel₀ w717004 ?_⟩
  have h := congrArg Subtype.val huv'
  simp only [MulMemClass.coe_mul] at h
  calc _ = (r * (w679276 hM ρ b w297251 : w508860 hM ρ)) * (u' : _) := by ring
    _ = _ := by rw [w098450, h]

end w439130.w611278
