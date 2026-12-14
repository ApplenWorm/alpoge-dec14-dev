import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w126043

open Module IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def v657442 (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K where
  carrier := {y | ∀ Q : ValuationSubring K, Over k Q → τ Q ^ m * y ∈ Q}
  add_mem' := fun {a b} ha hb Q hQ => by
    rw [mul_add]; exact add_mem (ha Q hQ) (hb Q hQ)
  zero_mem' := fun Q _ => by simp
  smul_mem' := fun c a ha Q hQ => by
    show τ Q ^ m * (c • a) ∈ Q
    rw [Algebra.smul_def, mul_left_comm]; exact mul_mem (hQ c) (ha Q hQ)

theorem w094216 {τ : ValuationSubring K → K} {m : ℕ} {y : K} :
    y ∈ v657442 (k := k) τ m ↔ ∀ Q : ValuationSubring K, Over k Q → τ Q ^ m * y ∈ Q := Iff.rfl

theorem w431111 (τ : ValuationSubring K → K) (m : ℕ) : v658004 k τ m = v657442 τ m :=
  Submodule.span_eq (v657442 τ m)

theorem v193183 (Q : ValuationSubring K) {t a : K} (ht : t ≠ 0)
    (h : Q.valuation (t * a) ≤ Q.valuation t) : a ∈ Q := by
  rw [← Q.valuation_le_one_iff]
  rw [map_mul] at h
  have h0 : Q.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  calc Q.valuation a = (Q.valuation t)⁻¹ * (Q.valuation t * Q.valuation a) := by
        rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    _ ≤ (Q.valuation t)⁻¹ * Q.valuation t := by gcongr
    _ = 1 := inv_mul_cancel₀ h0

theorem v791575 (Q : ValuationSubring K) {t y : K} (n : ℕ) (ht : t ∈ Q)
    (hn : ¬ Q.valuation t < 1) (h : t ^ (n + 1) * y ∈ Q) : t ^ n * y ∈ Q := by
  have h1 : Q.valuation t = 1 := le_antisymm ((Q.valuation_le_one_iff _).2 ht) (not_lt.1 hn)
  rw [← Q.valuation_le_one_iff] at h ⊢
  simpa [map_mul, map_pow, h1] using h

theorem v929462 (halg : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) → IsAlgebraic k f)
    [FiniteDimensional k (algebraicClosure k K)] (τ : ValuationSubring K → K) :
    FiniteDimensional k (v657442 (k := k) τ 0) ∧
      finrank k (v657442 (k := k) τ 0) ≤ finrank k (algebraicClosure k K) := by
  let g : v657442 (k := k) τ 0 →ₗ[k] algebraicClosure k K :=
    { toFun := fun y => ⟨y.1, mem_algebraicClosure_iff.2 (halg _ fun W hW => by
        simpa using w094216.1 y.2 W hW)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Injective g := fun a b h =>
    Subtype.ext (congrArg (fun z : algebraicClosure k K => (z : K)) h)
  exact ⟨Module.Finite.of_injective g hg, LinearMap.finrank_le_finrank_of_injective hg⟩

theorem v791119
    (hball : ∀ W : ValuationSubring K, Over k W → ∀ t f : K,
      f ∈ v142819 k W t ↔ W.valuation f ≤ W.valuation t)
    (hfd : ∀ W : ValuationSubring K, Over k W → ∀ t : K, t ≠ 0 →
      FiniteDimensional k (Quot (v142819 k W 1) (v142819 k W t)))
    (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) (hτ : w323972 k τ S)
    (m : ℕ) [FiniteDimensional k (v657442 (k := k) τ m)] :
    FiniteDimensional k (v657442 (k := k) τ (m + 1)) ∧
      finrank k (v657442 (k := k) τ (m + 1)) ≤
        finrank k (v657442 (k := k) τ m) + ∑ Q ∈ S, w479348 k Q (τ Q) := by
  classical
  have hS : ∀ Q ∈ S, Over k Q := hτ.1
  have w660186 : ∀ Q : ValuationSubring K, Over k Q → ∀ y ∈ v657442 (k := k) τ (m + 1),
      τ Q ^ (m + 1) * y ∈ v142819 k Q 1 := by
    intro Q hQ y hy
    rw [hball Q hQ, map_one, Q.valuation_le_one_iff]
    exact w094216.1 hy Q hQ
  let g : ∀ Q : S, v657442 (k := k) τ (m + 1) →ₗ[k] Quot (v142819 k Q.1 1) (v142819 k Q.1 (τ Q.1)) :=
    fun Q => ((v142819 k Q.1 (τ Q.1)).submoduleOf (v142819 k Q.1 1)).mkQ ∘ₗ
      LinearMap.codRestrict (v142819 k Q.1 1)
        (LinearMap.mulLeft k (τ Q.1 ^ (m + 1)) ∘ₗ (v657442 (k := k) τ (m + 1)).subtype)
        (fun y => w660186 Q.1 (hS Q.1 Q.2) y.1 y.2)
  let f := LinearMap.pi g
  have : ∀ Q : S, FiniteDimensional k (Quot (v142819 k Q.1 1) (v142819 k Q.1 (τ Q.1))) :=
    fun Q => hfd Q.1 (hS Q.1 Q.2) _ (hτ.2 Q.1 (hS Q.1 Q.2)).1
  have w441061 : ∀ y ∈ LinearMap.ker f, (y : K) ∈ v657442 (k := k) τ m := by
    intro y hy
    rw [w094216]
    intro Q hQ
    by_cases w403273 : Q ∈ S
    · have h1 : g ⟨Q, w403273⟩ y = 0 := congrFun (LinearMap.mem_ker.1 hy) ⟨Q, w403273⟩
      have h2 : τ Q ^ (m + 1) * (y : K) ∈ v142819 k Q (τ Q) := by
        simp only [g, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at h1
        exact h1
      rw [hball Q hQ, pow_succ', mul_assoc] at h2
      exact v193183 Q (hτ.2 Q hQ).1 h2
    · exact v791575 Q m (hτ.2 Q hQ).2.1 (fun h => w403273 ((hτ.2 Q hQ).2.2.1 h)) (w094216.1 y.2 Q hQ)
  let e : LinearMap.ker f →ₗ[k] v657442 (k := k) τ m :=
    { toFun := fun y => ⟨y.1.1, w441061 y.1 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : v657442 (k := k) τ m => (z : K)) h))
  have : FiniteDimensional k (LinearMap.ker f) := Module.Finite.of_injective e he
  have : FiniteDimensional k (v657442 (k := k) τ (m + 1)) := by
    refine Module.finite_def.2
      (Submodule.fg_of_fg_map_of_fg_inf_ker f (IsNoetherian.noetherian _) ?_)
    rw [top_inf_eq]
    exact Module.Finite.iff_fg.1 inferInstance
  refine ⟨inferInstance, ?_⟩
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have h1 : finrank k (LinearMap.range f) ≤ ∑ Q ∈ S, w479348 k Q (τ Q) := by
    calc finrank k (LinearMap.range f)
        ≤ finrank k (∀ Q : S, Quot (v142819 k Q.1 1) (v142819 k Q.1 (τ Q.1))) :=
          Submodule.finrank_le _
      _ = ∑ Q : S, finrank k (Quot (v142819 k Q.1 1) (v142819 k Q.1 (τ Q.1))) :=
          Module.finrank_pi_fintype k
      _ = ∑ Q ∈ S, w479348 k Q (τ Q) := Finset.sum_coe_sort S (fun Q => w479348 k Q (τ Q))
  have h2 : finrank k (LinearMap.ker f) ≤ finrank k (v657442 (k := k) τ m) :=
    LinearMap.finrank_le_finrank_of_injective he
  omega

end w126043

theorem w126043 : w412573 := by
  intro w683356 k K _ _ _ _ hK
  obtain ⟨-, halg, w005232, hW⟩ := w683356 k K hK
  have := w005232
  refine ⟨Module.finrank k (algebraicClosure k K), fun τ S m hτ => ?_⟩
  rw [w126043.w431111]
  have hball : ∀ W : ValuationSubring K, Over k W → ∀ t f : K,
      f ∈ v142819 k W t ↔ W.valuation f ≤ W.valuation t := fun W hW' t f => ((hW W hW').2 t).1 f
  have hfd : ∀ W : ValuationSubring K, Over k W → ∀ t : K, t ≠ 0 →
      FiniteDimensional k (Quot (v142819 k W 1) (v142819 k W t)) := fun W hW' t ht =>
    ((hW W hW').2 t).2 ht
  induction m with
  | zero =>
    have h0 := w126043.v929462 (fun f h => (halg f).1 h) τ
    exact ⟨h0.1, by simpa using h0.2⟩
  | succ n ih =>
    have := ih.1
    obtain ⟨h1, h2⟩ := w126043.v791119 hball hfd τ S hτ n
    refine ⟨h1, ?_⟩
    rw [add_mul, one_mul]
    have := ih.2
    omega

end w439130.w285463
