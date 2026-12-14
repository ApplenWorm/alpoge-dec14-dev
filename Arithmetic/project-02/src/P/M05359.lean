import Mathlib

noncomputable section

namespace w439130.w705092.w541206.v476208.w438592.v911848.v493414

open MvPolynomial

section w331340

variable {L : Type} [Field L]

private def w002402 (e : Fin 2 →₀ ℕ) : ℕ := e 0 + e 1

private def w046355 (L : Type) [Field L] (k : ℕ) : Ideal (MvPolynomial (Fin 2) L) where
  carrier := {p | ∀ e : Fin 2 →₀ ℕ, w002402 e < k → p.coeff e = 0}
  add_mem' {p q} hp hq e he := by
    have h1 := hp e he
    have h2 := hq e he
    simp [h1, h2]
  zero_mem' e _ := by simp
  smul_mem' c p hp e he := by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
    have h0 := DFunLike.congr_fun hu 0
    have h1 := DFunLike.congr_fun hu 1
    simp only [Finsupp.add_apply] at h0 h1
    rw [hp u.2 (by simp only [w002402] at he ⊢; omega), mul_zero]

private theorem w746236 {a b : ℕ} {p q : MvPolynomial (Fin 2) L} (hp : p ∈ w046355 L a)
    (hq : q ∈ w046355 L b) : p * q ∈ w046355 L (a + b) := by
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
  have h0 := DFunLike.congr_fun hu 0
  have h1 := DFunLike.congr_fun hu 1
  simp only [Finsupp.add_apply] at h0 h1
  simp only [w002402] at he
  by_cases ha : w002402 u.1 < a
  · rw [hp _ ha, zero_mul]
  · rw [hq _ (by simp only [w002402] at ha ⊢; omega), mul_zero]

private def w453948 (L : Type) [Field L] : Ideal (MvPolynomial (Fin 2) L) := Ideal.span (Set.range X)

private theorem w498018 (k : ℕ) : w453948 L ^ k ≤ w046355 L k := by
  induction k with
  | zero => intro p _ e he; exact absurd he (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun p hp q hq => w746236 (ih hp) ?_
    refine (Ideal.span_le.2 ?_) hq
    rintro _ ⟨i, rfl⟩ e he
    have he0 : e = 0 := by
      refine Finsupp.ext fun j => ?_
      simp only [w002402] at he
      fin_cases j <;> simp <;> omega
    subst he0
    simp

end w331340

section FirstOrder

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem w393508 (χ : A →ₐ[L] L) (f : A →ₗ[L] L) (h1 : f 1 = 0)
    (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f w = 0) (z w : A) :
    f (z * w) = χ z * f w + χ w * f z := by
  have hz : z - algebraMap L A (χ z) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have hw : w - algebraMap L A (χ w) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have hm := h2 _ (pow_two (RingHom.ker χ) ▸ Ideal.mul_mem_mul hz hw)
  have e : (z - algebraMap L A (χ z)) * (w - algebraMap L A (χ w)) =
      z * w - χ z • w - χ w • z + (χ z * χ w) • (1 : A) := by
    simp only [Algebra.smul_def, map_mul, mul_one]; ring
  rw [e] at hm
  simp only [map_add, map_sub, map_smul, h1, smul_eq_mul, mul_zero, add_zero] at hm
  linear_combination hm

private theorem w099336 {W : Submodule L A} {v : A} (w573381 : v ∉ W) :
    ∃ f : A →ₗ[L] L, f v = 1 ∧ ∀ w ∈ W, f w = 0 := by
  obtain ⟨f, hf, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem w573381 inferInstance
  refine ⟨(f v)⁻¹ • f, by simp [hf], fun w hw => ?_⟩
  have h : f w ∈ Submodule.map f W := Submodule.mem_map_of_mem hw
  rw [hW, Submodule.mem_bot] at h
  simp [h]

private theorem w871280 (χ : A →ₐ[L] L) {u₁ w188269 : A} (hu₁ : u₁ ∈ RingHom.ker χ)
    (hu₂ : w188269 ∈ RingHom.ker χ) (w204972 : u₁ ∉ RingHom.ker χ ^ 2)
    (w220282 : w188269 ∉ Ideal.span {u₁} ⊔ RingHom.ker χ ^ 2) :
    ∃ f₁ f₂ : A →ₗ[L] L, (f₁ 1 = 0 ∧ f₂ 1 = 0) ∧ (∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0) ∧
      f₁ u₁ = 1 ∧ f₁ w188269 = 0 ∧ f₂ u₁ = 0 ∧ f₂ w188269 = 1 := by
  have hsq : ∀ w ∈ RingHom.ker χ ^ 2, χ w = 0 := fun w hw =>
    RingHom.mem_ker.1 (Ideal.pow_le_self two_ne_zero hw)
  have hχ : ∀ {c d : L} {v w : A}, v ∈ RingHom.ker χ → w ∈ RingHom.ker χ ^ 2 →
      χ (c • (1 : A) + d • v + w) = c := by
    intro c d v w w573381 hw
    simp [RingHom.mem_ker.1 w573381, hsq w hw]
  have w239453 : ∀ (d : L) (v : A), d • v ∈ Ideal.span {v} := fun d v => by
    rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self v)
  have h₁ : u₁ ∉ Submodule.span L {(1 : A), w188269} ⊔ (RingHom.ker χ ^ 2).restrictScalars L := by
    intro h
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [Submodule.restrictScalars_mem] at hw
    have hc : c = 0 := by
      have := hχ (c := c) (d := d) hu₂ hw
      rw [hyw, RingHom.mem_ker.1 hu₁] at this
      exact this.symm
    subst hc
    by_cases hd : d = 0
    · subst hd
      apply w204972
      rw [← hyw]; simpa using hw
    · apply w220282
      have : w188269 = d⁻¹ • u₁ + (-d⁻¹) • w := by
        rw [← hyw]; simp [smul_add, smul_smul, hd]
      rw [this]
      exact Submodule.add_mem_sup (w239453 _ _) (by
        rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hw)
  have h₂ : w188269 ∉ Submodule.span L {(1 : A), u₁} ⊔ (RingHom.ker χ ^ 2).restrictScalars L := by
    intro h
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [Submodule.restrictScalars_mem] at hw
    have hc : c = 0 := by
      have := hχ (c := c) (d := d) hu₁ hw
      rw [hyw, RingHom.mem_ker.1 hu₂] at this
      exact this.symm
    subst hc
    apply w220282
    rw [← hyw, zero_smul, zero_add]
    exact Submodule.add_mem_sup (w239453 _ _) hw
  obtain ⟨f₁, hf₁, hW₁⟩ := w099336 h₁
  obtain ⟨f₂, hf₂, hW₂⟩ := w099336 h₂
  have mem₁ : ∀ v ∈ ({(1 : A), w188269} : Set A), f₁ v = 0 := fun v w573381 =>
    hW₁ v (Submodule.mem_sup_left (Submodule.subset_span w573381))
  have mem₂ : ∀ v ∈ ({(1 : A), u₁} : Set A), f₂ v = 0 := fun v w573381 =>
    hW₂ v (Submodule.mem_sup_left (Submodule.subset_span w573381))
  refine ⟨f₁, f₂, ⟨mem₁ 1 (by simp), mem₂ 1 (by simp)⟩, fun w hw => ⟨hW₁ w
    (Submodule.mem_sup_right hw), hW₂ w (Submodule.mem_sup_right hw)⟩, hf₁, mem₁ w188269 (by simp),
    mem₂ u₁ (by simp), hf₂⟩

private def w937505 (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) : A →ₗ[L] MvPolynomial (Fin 2) L :=
  Algebra.linearMap L (MvPolynomial (Fin 2) L) ∘ₗ χ.toLinearMap + f₁.smulRight (X 0) + f₂.smulRight (X 1)

private theorem w441997 (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) (z : A) :
    w937505 χ f₁ f₂ z = C (χ z) + (f₁ z • X 0 + f₂ z • X 1) := by
  simp [w937505, MvPolynomial.algebraMap_eq, add_assoc]

private def w888535 (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) (h1 : f₁ 1 = 0 ∧ f₂ 1 = 0)
    (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0) :
    A →ₐ[L] MvPolynomial (Fin 2) L ⧸ w453948 L ^ 2 :=
  AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ L (w453948 L ^ 2)).toLinearMap ∘ₗ w937505 χ f₁ f₂)
    (by simp [w441997, h1.1, h1.2])
    (by
      intro z w
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, ← map_mul]
      rw [Ideal.Quotient.eq]
      have hD : ∀ v : A, f₁ v • X 0 + f₂ v • X 1 ∈ w453948 L := fun v =>
        Ideal.add_mem _ (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨0, rfl⟩))
          (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨1, rfl⟩))
      have key : w937505 χ f₁ f₂ (z * w) - w937505 χ f₁ f₂ z * w937505 χ f₁ f₂ w =
          -((f₁ z • X 0 + f₂ z • X 1) * (f₁ w • X 0 + f₂ w • X 1)) := by
        simp only [w441997, w393508 χ f₁ h1.1 (fun v w573381 => (h2 v w573381).1),
          w393508 χ f₂ h1.2 (fun v w573381 => (h2 v w573381).2), smul_eq_C_mul, map_add, map_mul]
        ring
      rw [key]
      exact (Ideal.neg_mem_iff _).2 (pow_two (w453948 L) ▸ Ideal.mul_mem_mul (hD z) (hD w)))

private theorem w013100 (χ : A →ₐ[L] L) (f₁ f₂ : A →ₗ[L] L) (h1 : f₁ 1 = 0 ∧ f₂ 1 = 0)
    (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0) (z : A) :
    w888535 χ f₁ f₂ h1 h2 z = Ideal.Quotient.mk _ (C (χ z) + (f₁ z • X 0 + f₂ z • X 1)) := by
  simp [w888535, w441997]

end FirstOrder

section Lift

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem w462581 {B : Type} [CommRing B] [Algebra L B] (ψ : A →ₐ[L] B)
    (n : Ideal B) (N : ℕ) (hN : n ^ N = ⊥) (hbase : ∀ e : B, ∃ z, e - ψ z ∈ n ^ 2) :
    Function.Surjective ψ := by
  have w413276 : ∀ e ∈ n, ∃ z, ψ z ∈ n ∧ e - ψ z ∈ n ^ 2 := by
    intro e he
    obtain ⟨z, hz⟩ := hbase e
    refine ⟨z, ?_, hz⟩
    have := sub_mem he (Ideal.pow_le_self two_ne_zero hz)
    rwa [sub_sub_cancel] at this
  have Q : ∀ k, 1 ≤ k → ∀ e ∈ n ^ k, ∃ z, ψ z ∈ n ^ k ∧ e - ψ z ∈ n ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro e he; rw [pow_one] at he ⊢; exact w413276 e he
    | succ k hk ih =>
      intro e he
      rw [pow_succ'] at he
      refine Submodule.mul_induction_on he ?_ ?_
      · intro i hi j hj
        obtain ⟨w174531, hzi, w028282⟩ := w413276 i hi
        obtain ⟨w481483, w004750, w121389⟩ := ih j hj
        refine ⟨w174531 * w481483, ?_, ?_⟩
        · rw [map_mul, pow_succ']; exact Ideal.mul_mem_mul hzi w004750
        · have e1 : i * j - ψ (w174531 * w481483) = ψ w174531 * (j - ψ w481483) + (i - ψ w174531) * j := by rw [map_mul]; ring
          rw [e1]
          refine add_mem ?_ ?_
          · have := Ideal.mul_mem_mul hzi w121389
            rwa [← pow_succ'] at this
          · have := Ideal.mul_mem_mul w028282 hj
            rwa [← pow_add, show 2 + k = k + 1 + 1 by omega] at this
      · rintro a b ⟨w276667, ha, ha'⟩ ⟨w965372, hb, hb'⟩
        refine ⟨w276667 + w965372, by rw [map_add]; exact add_mem ha hb, ?_⟩
        rw [map_add, show a + b - (ψ w276667 + ψ w965372) = a - ψ w276667 + (b - ψ w965372) by ring]
        exact add_mem ha' hb'
  have chain : ∀ k, ∀ e : B, ∃ z, e - ψ z ∈ n ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro e; obtain ⟨z, hz⟩ := hbase e; exact ⟨z, Ideal.pow_le_pow_right (by omega) hz⟩
    | succ k ih =>
      intro e
      obtain ⟨z, hz⟩ := ih e
      obtain ⟨z', -, hz'⟩ := Q (k + 1) (by omega) _ hz
      refine ⟨z + z', ?_⟩
      rwa [map_add, ← sub_sub]
  intro e
  obtain ⟨z, hz⟩ := chain N e
  have : e - ψ z ∈ n ^ N := Ideal.pow_le_pow_right (by omega) hz
  rw [hN, Ideal.mem_bot, sub_eq_zero] at this
  exact ⟨z, this.symm⟩

private theorem w146886 (K : ℕ)
    [Module.Finite L (MvPolynomial (Fin 2) L ⧸ w453948 L ^ (2 * K))] :
    K * K ≤ Module.finrank L (MvPolynomial (Fin 2) L ⧸ w453948 L ^ (2 * K)) := by
  let e : Fin K × Fin K → (Fin 2 →₀ ℕ) := fun w842588 =>
    Finsupp.single 0 (w842588.1 : ℕ) + Finsupp.single 1 (w842588.2 : ℕ)
  have he0 : ∀ w842588, e w842588 0 = w842588.1 := by intro w842588; simp [e]
  have he1 : ∀ w842588, e w842588 1 = w842588.2 := by intro w842588; simp [e]
  have hinj : ∀ w842588 w690209, e w842588 = e w690209 ↔ w842588 = w690209 := by
    refine fun w842588 w690209 => ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    rw [he0, he0] at h0
    rw [he1, he1] at h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  let Λ₀ : MvPolynomial (Fin 2) L →ₗ[L] (Fin K × Fin K → L) :=
    LinearMap.pi fun w842588 => MvPolynomial.lcoeff L (e w842588)
  have w833291 : (w453948 L ^ (2 * K)).restrictScalars L ≤ LinearMap.ker Λ₀ := by
    intro p hp
    rw [Submodule.restrictScalars_mem] at hp
    have hp' := w498018 (2 * K) hp
    rw [LinearMap.mem_ker]
    funext w842588
    have := hp' (e w842588) (by
      simp only [w002402, he0, he1]
      omega)
    simpa [Λ₀] using this
  let Λ : (MvPolynomial (Fin 2) L ⧸ w453948 L ^ (2 * K)) →ₗ[L] (Fin K × Fin K → L) :=
    ((w453948 L ^ (2 * K)).restrictScalars L).liftQ Λ₀ w833291 ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv L (w453948 L ^ (2 * K))).symm.toLinearMap
  have hsurj : Function.Surjective Λ := by
    intro v
    refine ⟨Submodule.Quotient.mk (∑ w842588, v w842588 • monomial (e w842588) (1 : L)), ?_⟩
    funext w690209
    simp only [Λ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
    simp [Λ₀, MvPolynomial.coeff_monomial, hinj]
  have := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at this

end Lift

section Main

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem w820486 [Algebra.FormallySmooth L A] (χ : A →ₐ[L] L) (x : A)
    (hx : x ∈ RingHom.ker χ) {u₁ w188269 : A} (hu₁ : u₁ ∈ RingHom.ker χ) (hu₂ : w188269 ∈ RingHom.ker χ)
    (f₁ f₂ : A →ₗ[L] L) (h1 : f₁ 1 = 0 ∧ f₂ 1 = 0) (h2 : ∀ w ∈ RingHom.ker χ ^ 2, f₁ w = 0 ∧ f₂ w = 0)
    (w206190 : f₁ u₁ = 1) (h12 : f₁ w188269 = 0) (h21 : f₂ u₁ = 0) (w209487 : f₂ w188269 = 1) (K : ℕ) (hK : 0 < K)
    [Module.Finite L (A ⧸ Ideal.span {x ^ (2 * K)})] :
    K * K ≤ Module.finrank L (A ⧸ Ideal.span {x ^ (2 * K)}) := by
  set N := 2 * K with w902749
  set n := w453948 L
  let φ := w888535 χ f₁ f₂ h1 h2
  have hle : n ^ N ≤ n ^ 2 := Ideal.pow_le_pow_right (by omega)
  let g := Ideal.Quotient.factorₐ L hle
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.factorₐ_apply_mk L hle p⟩
  set w523663 := n.map (Ideal.Quotient.mk (n ^ N))
  have hnB : w523663 ^ N = ⊥ := by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _
  have w441061 : ∀ b, g b = 0 → b ∈ w523663 ^ 2 := by
    intro b hb
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.eq_zero_iff_mem] at hb
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hb
  have hnil : IsNilpotent (RingHom.ker g) := by
    refine ⟨N, ?_⟩
    rw [Submodule.zero_eq_bot, ← le_bot_iff, ← hnB]
    exact Ideal.pow_right_mono (fun b hb => Ideal.pow_le_self two_ne_zero (w441061 b hb)) N
  let ψ := Algebra.FormallySmooth.liftOfSurjective φ g hg hnil
  have hψ : ∀ z, g (ψ z) = φ z := Algebra.FormallySmooth.liftOfSurjective_apply φ g hg hnil
  have w249483 : ∀ i : Fin 2, ∃ z, φ z = Ideal.Quotient.mk _ (X i) := by
    intro i
    fin_cases i
    · refine ⟨u₁, ?_⟩
      simp [φ, w013100, RingHom.mem_ker.1 hu₁, w206190, h21]
    · refine ⟨w188269, ?_⟩
      simp [φ, w013100, RingHom.mem_ker.1 hu₂, h12, w209487]
  have hφ : Function.Surjective φ := by
    intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap L A c, ?_⟩
      rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    | add p q hp hq =>
      obtain ⟨z, hz⟩ := hp
      obtain ⟨w, hw⟩ := hq
      exact ⟨z + w, by rw [map_add, hz, hw, map_add]⟩
    | mul_X p i hp =>
      obtain ⟨z, hz⟩ := hp
      obtain ⟨w, hw⟩ := w249483 i
      exact ⟨z * w, by rw [map_mul, hz, hw, map_mul]⟩
  have hbase : ∀ e, ∃ z, e - ψ z ∈ w523663 ^ 2 := by
    intro e
    obtain ⟨z, hz⟩ := hφ (g e)
    exact ⟨z, w441061 _ (by rw [map_sub, hψ, hz, sub_self])⟩
  have hsurj : Function.Surjective ψ := w462581 ψ w523663 N hnB hbase
  have w727385 : ψ x ∈ w523663 := by
    set d := Ideal.Quotient.mk (n ^ N) (f₁ x • X 0 + f₂ x • X 1)
    have hd : d ∈ w523663 := Ideal.mem_map_of_mem _ (Ideal.add_mem _
      (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨1, rfl⟩)))
    have h0 : g (ψ x - d) = 0 := by
      rw [map_sub, hψ]
      simp [φ, d, g, w013100, RingHom.mem_ker.1 hx]
      exact sub_self _
    have := add_mem (Ideal.pow_le_self two_ne_zero (w441061 _ h0)) hd
    rwa [sub_add_cancel] at this
  have w254376 : ψ (x ^ N) = 0 := by
    rw [map_pow, ← Ideal.mem_bot, ← hnB]
    exact Ideal.pow_mem_pow w727385 N
  have hI : ∀ b ∈ Ideal.span {x ^ N}, ψ b = 0 := by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_mul, w254376, mul_zero]
  let θ := Ideal.Quotient.liftₐ (Ideal.span {x ^ N}) ψ hI
  have hθ : Function.Surjective θ := by
    intro e
    obtain ⟨z, rfl⟩ := hsurj e
    exact ⟨Ideal.Quotient.mkₐ L (Ideal.span {x ^ N}) z,
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (Ideal.span {x ^ N}) ψ hI) z⟩
  have : Module.Finite L (MvPolynomial (Fin 2) L ⧸ w453948 L ^ (2 * K)) :=
    Module.Finite.of_surjective θ.toLinearMap hθ
  exact (w146886 K).trans
    (LinearMap.finrank_le_finrank_of_surjective (f := θ.toLinearMap) hθ)

theorem w670868 [Algebra.FormallySmooth L A] (χ : A →ₐ[L] L)
    (x : A) (hx : x ∈ RingHom.ker χ) (a : ℕ)
    (hN : ∀ N : ℕ, 0 < N → Module.Finite L (A ⧸ Ideal.span {x ^ N}) ∧
      Module.finrank L (A ⧸ Ideal.span {x ^ N}) ≤ N * a) :
    ∃ y ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2 := by
  by_contra H
  simp only [not_exists, not_and] at H
  obtain ⟨u₁, hu₁, w204972⟩ := SetLike.not_le_iff_exists.1 (H 0 (zero_mem _))
  rw [Ideal.span_singleton_eq_bot.2 rfl, bot_sup_eq] at w204972
  obtain ⟨w188269, hu₂, w220282⟩ := SetLike.not_le_iff_exists.1 (H u₁ hu₁)
  obtain ⟨f₁, f₂, h1, h2, w206190, h12, h21, w209487⟩ := w871280 χ hu₁ hu₂ w204972 w220282
  obtain ⟨hfin, hrank⟩ := hN (2 * (2 * a + 1)) (by omega)
  have := w820486 χ x hx hu₁ hu₂ f₁ f₂ h1 h2 w206190 h12 h21 w209487 (2 * a + 1)
    (by omega)
  nlinarith

end Main

end w439130.w705092.w541206.v476208.w438592.v911848.v493414
