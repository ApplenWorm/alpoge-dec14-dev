import P.M19428
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.C
open scoped TensorProduct
noncomputable section

variable {E : Type} [Field E]
theorem w420516 [CharZero E] {B M R : Type} [CommRing B] [AddCommGroup M] [Module E M] [CommRing R] [Algebra R E]
    (inj : Function.Injective (algebraMap R E)) (φ : B →+* E) (θ : B →+ M)
    (hθ : ∀ a b, θ (a * b) = φ a • θ b + φ b • θ a) (hk : ∀ a, φ a = 0 → θ a = 0)
    (hR : ∀ c : R, ∃ a, φ a = algebraMap R E c ∧ θ a = 0) (b : B) (hb : IsAlgebraic R (φ b)) : θ b = 0 := by
  haveI : IsDomain R := inj.isDomain _
  haveI : CharZero R := (algebraMap R E).charZero
  have key : ∀ f : Polynomial R, ∃ a, φ a = Polynomial.aeval (φ b) f ∧
      θ a = Polynomial.aeval (φ b) f.derivative • θ b := fun f => by
    induction f using Polynomial.induction_on with
    | C c => obtain ⟨a, h1, h2⟩ := hR c; exact ⟨a, by simp [h1], by simp [h2]⟩
    | add f g hf hg =>
      obtain ⟨a, h1, h2⟩ := hf
      obtain ⟨a', h3, h4⟩ := hg
      exact ⟨a + a', by simp [h1, h3], by simp [h2, h4, add_smul]⟩
    | monomial n c h =>
      obtain ⟨a, h1, h2⟩ := h
      refine ⟨a * b, by rw [map_mul, h1, pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X], ?_⟩
      rw [hθ, h1, h2, pow_succ, ← mul_assoc, Polynomial.derivative_mul (g := Polynomial.X), Polynomial.derivative_X,
        mul_one, map_add, map_mul _ _ Polynomial.X, Polynomial.aeval_X, add_smul, smul_smul, add_comm, mul_comm (φ b)]
  obtain ⟨f, hf, h0⟩ := hb
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    have hd : f.natDegree ≠ 0 := fun h => by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C, map_eq_zero_iff _ inj] at h0
      exact hf (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero])
    obtain ⟨a, h1, h2⟩ := key f
    rw [hk a (h1.trans h0)] at h2
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt hd) _
        (fun h' => hd (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h')) h rfl
    · exact h

theorem w261049 [CharZero E] {L C : Type} [Field L] [CommRing C] (ψ : L →+* C) (π : C →+* E)
    (hπ : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π)) :
    ∃ s : E →+* C, (∀ x, π (s x) = x) ∧ ∀ g, s (π (ψ g)) = ψ g := by
  letI : Algebra L C := ψ.toAlgebra
  letI : Algebra L E := (π.comp ψ).toAlgebra
  haveI : CharZero L := (algebraMap L E).charZero
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis L E
  haveI := hb.isAlgebraic_field
  haveI := Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hb.1
  let π' : C →ₐ[L] E := ⟨π, fun _ => rfl⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L E) π' hπ hn
  exact ⟨s.toRingHom, fun x => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id L E) π' hπ hn x,
    fun g => s.commutes g⟩

theorem w585816 [CharZero E] {B : Type} [CommRing B] (φ : B →+* E) (inj : Function.Injective φ) (θ : B →+ E)
    (hθ : ∀ a b, θ (a * b) = φ a * θ b + φ b * θ a) : ∃ δ : w927134 (∅ : Set E), ∀ b, δ.f (φ b) = θ b := by
  haveI : IsDomain B := inj.isDomain _
  have h1 : θ 1 = 0 := by simpa using hθ 1 1
  let ψ : B →+* DualNumber E :=
    { toFun := fun b => (φ b, θ b)
      map_one' := by ext <;> simp [h1]
      map_zero' := by ext <;> simp
      map_add' := fun a b => Prod.ext (φ.map_add a b) (θ.map_add a b)
      map_mul' := fun a b => Prod.ext (φ.map_mul a b) ((hθ a b).trans (by show _ = φ a * θ b + θ a * φ b; ring)) }
  have hu : ∀ y : nonZeroDivisors B, IsUnit (ψ y) := fun y => TrivSqZeroExt.isUnit_iff_isUnit_fst.2
    (IsUnit.mk0 (φ y) ((map_ne_zero_iff _ inj).2 (nonZeroDivisors.ne_zero y.2)))
  obtain ⟨s, h2, h3⟩ := w261049 (IsLocalization.lift (S := FractionRing B) hu) (TrivSqZeroExt.fstHom E E E).toRingHom
    (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩) ⟨2, by
      rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro a (ha : a.fst = 0) b (hb : b.fst = 0)
      rw [Ideal.mem_bot]
      ext <;> simp [ha, hb]⟩
  have h2 : ∀ x, (s x).fst = x := h2
  refine ⟨⟨AddMonoidHom.mk' (fun x => (s x).snd) (by simp), fun a b => ?_, fun _ h => h.elim⟩, fun b => ?_⟩
  · simp [h2, mul_comm]
  · have := h3 (algebraMap B _ b)
    rw [IsLocalization.lift_eq] at this
    exact congrArg TrivSqZeroExt.snd this

theorem ext [CharZero E] {L : Type} [Field L] (j : L →+* E) {H : Set L} {H' : Set E} (h : H' ⊆ j '' H) (δ : w927134 H) :
    ∃ δ' : w927134 H', ∀ g, δ'.f (j g) = j (δ.f g) := by
  obtain ⟨δ', h'⟩ := w585816 j j.injective (j.toAddMonoidHom.comp δ.f) fun a b => by simp [δ.mul]
  refine ⟨δ'.to fun c hc => ?_, h'⟩
  obtain ⟨g, hg, rfl⟩ := h hc
  simp [h', δ.kill g hg]

theorem v761929 [CharZero E] {κ ι : Type} [Field κ] [Algebra κ E] [DecidableEq ι] (x : ι → E)
    (hx : AlgebraicIndependent κ x) : ∃ δ : ι → w927134 (w682062 κ E), ∀ i k, (δ i).f (x k) = if i = k then 1 else 0 := by
  have : ∀ i, ∃ δ : w927134 (w682062 κ E), ∀ k, δ.f (x k) = if i = k then 1 else 0 := fun i => by
    obtain ⟨δ, h⟩ := w585816 (MvPolynomial.aeval x : MvPolynomial ι κ →ₐ[κ] E).toRingHom hx
      (AddMonoidHom.mk' (fun P => MvPolynomial.aeval x (MvPolynomial.pderiv i P)) (by simp)) fun a b => by simp
    refine ⟨δ.to ?_, fun k => ?_⟩
    · rintro _ ⟨c, rfl⟩
      simpa using h (MvPolynomial.C c)
    · have := h (MvPolynomial.X k)
      by_cases e : i = k
      · simpa [e, w927134.to] using this
      · simpa [e, w927134.to, MvPolynomial.pderiv_X_of_ne (Ne.symm e)] using this
  choose δ h using this
  exact ⟨δ, h⟩

theorem w768311 [CharZero E] {κ : Type} [Field κ] [Algebra κ E] (x : E) (h : ∀ δ : w927134 (w682062 κ E), δ.f x = 0) :
    IsAlgebraic κ x := by
  by_contra hx
  obtain ⟨δ, hδ⟩ := v761929 (κ := κ) (fun _ : Unit => x) ((algebraicIndependent_singleton_iff ()).2 hx)
  simpa [h] using hδ () ()

theorem w714566 [CharZero E] {κ : Type} [Field κ] [Algebra κ E] {H : Set E} (δ : w927134 H) (s : Set E)
    (h : ∀ c : κ, δ.f (algebraMap κ E c) = 0) (hs : ∀ c ∈ s, δ.f c = 0) (x : E)
    (hx : IsAlgebraic (Algebra.adjoin κ s) x) : δ.f x = 0 := by
  refine w420516 Subtype.val_injective (RingHom.id E) δ.f δ.mul (fun a h => by rw [show a = 0 from h, map_zero])
    (fun ⟨c, hc⟩ => ⟨c, rfl, ?_⟩) x hx
  induction hc using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap r => exact h r
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | mul y z _ _ hy hz => rw [δ.v305283 hy, hz, mul_zero]

theorem w274099 {L : Type} [Field L] (j : L →+* E) (x : E) (hx : x ≠ 0) :
    ∃ π : E →+ L, (∀ r c, π (r * j c) = π r * c) ∧ π x = 1 := by
  letI : Algebra L E := j.toAlgebra
  obtain ⟨π, h⟩ := Module.Projective.exists_dual_eq_one L hx
  refine ⟨π.toAddMonoidHom, fun r c => ?_, h⟩
  rw [mul_comm r, mul_comm _ c]
  exact π.map_smul c r

theorem w897455 {ι : Type} [Fintype ι] (N : Submodule E (ι → E)) (Θ : Set (E → E)) (h0 : ∀ θ ∈ Θ, θ 0 = 0 ∧ θ 1 = 0)
    (hN : ∀ θ ∈ Θ, ∀ r ∈ N, θ ∘ r ∈ N) : N ≤ Submodule.span E {r | r ∈ N ∧ ∀ θ ∈ Θ, ∀ i, θ (r i) = 0} := by
  have lt : ∀ (r r' : ι → E) (i : ι), (∀ k, r k = 0 → r' k = 0) → r i ≠ 0 → r' i = 0 →
      (Function.support r').ncard < (Function.support r).ncard := fun r r' i h h1 h2 =>
    Set.ncard_lt_ncard ⟨fun k hk e => hk (h k e), fun h' => h' h1 h2⟩
  intro r hr
  induction hn : (Function.support r).ncard using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    subst hn
    by_cases hz : r = 0
    · rw [hz]; exact zero_mem _
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    have hi : r i ≠ 0 := hi
    by_cases hc : ∀ θ ∈ Θ, ∀ k, θ (((r i)⁻¹ • r) k) = 0
    · rw [← smul_inv_smul₀ hi r]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨N.smul_mem _ hr, hc⟩)
    · push Not at hc
      obtain ⟨θ, hθ, k, hk⟩ := hc
      have h1 := hN θ hθ _ (N.smul_mem (r i)⁻¹ hr)
      have h2 : ∀ k, r k = 0 → (θ ∘ ((r i)⁻¹ • r)) k = 0 := fun k h => by simp [h, (h0 θ hθ).1]
      have h3 := ih _ (lt r _ i h2 hi (by simp [hi, (h0 θ hθ).2])) h1 rfl
      have hk : (θ ∘ ((r i)⁻¹ • r)) k ≠ 0 := hk
      generalize θ ∘ ((r i)⁻¹ • r) = v at h1 h2 h3 hk
      have h4 := ih _ (lt r (r - (r k / v k) • v) k (fun a h => by simp [h, h2 a h]) (fun h => hk (h2 k h))
        (by simp [hk])) (N.sub_mem hr (N.smul_mem _ h1)) rfl
      simpa using add_mem h4 (Submodule.smul_mem _ (r k / v k) h3)

end
end w955610.C
