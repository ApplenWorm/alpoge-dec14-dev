module
public import P.M28044

@[expose] public section

noncomputable section

namespace w387988.w875162

namespace w493567

theorem w480995 {X : Type} (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] :
    ∃ (n : ℕ) (x : Fin n → X) (h : Fin n → X → ℂ), (∀ j, h j ∈ S) ∧ ∀ F ∈ S, F = ∑ j, F (x j) • h j := by
  let ev : X → Module.Dual ℂ S := fun x => LinearMap.proj x ∘ₗ S.subtype
  obtain ⟨κ, a, -, w477261, hli⟩ := exists_linearIndependent' ℂ ev
  have : Finite κ := hli.finite
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let w715738 : Fin (Fintype.card κ) → X := a ∘ e.symm
  let Φ : S →ₗ[ℂ] (Fin (Fintype.card κ) → ℂ) := LinearMap.pi fun j => ev (w715738 j)
  have w441061 : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro F hF
    have w264725 : ∀ φ ∈ Submodule.span ℂ (Set.range ev), φ F = 0 := by
      rw [← w477261]
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem φ hφ =>
        obtain ⟨k, rfl⟩ := hφ
        have := congrFun hF (e k)
        simpa [Φ, w715738] using this
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
      | smul c _ _ h => simp [h]
    exact Subtype.ext (funext fun x => by simpa [ev] using w264725 (ev x) (Submodule.subset_span ⟨x, rfl⟩))
  obtain ⟨L, hL⟩ := Φ.exists_leftInverse_of_injective w441061
  refine ⟨_, w715738, fun j => (L (Pi.single j 1) : X → ℂ), fun j => (L _).2, fun F hF => ?_⟩
  have h₁ : (⟨F, hF⟩ : S) = L (Φ ⟨F, hF⟩) := (LinearMap.congr_fun hL _).symm
  have h₂ : Φ ⟨F, hF⟩ = ∑ j, F (w715738 j) • Pi.single j 1 := by
    ext j
    simp [Φ, ev, Finset.sum_apply, Pi.single_apply]
  have h₃ := congrArg Subtype.val h₁
  rw [h₂, map_sum] at h₃
  simpa [map_smul, Submodule.coe_sum] using h₃

def v075329 (θ : ℂ → ℂ) (N : ℕ) (b a z : ℂ) : ℂ := θ (z - 2 * N * a + b) * θ (z - b)

theorem w697144 {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : v907411 Λ η θ) {N : ℕ} {u : ℂ → ℂ}
    (hu : w884518 Λ η N u) (b a : ℂ) : w884518 Λ η (N + 1) fun z => u (z + a) * v075329 θ N b a z := by
  refine ⟨(hu.1.comp (differentiable_id.add_const a)).mul ((hθ.differentiable.comp ?_).mul
    (hθ.differentiable.comp ?_)), ?_⟩
  · fun_prop
  · fun_prop
  intro ω hω z
  obtain ⟨s, hs⟩ := hθ.period ω hω
  have e₁ := hu.2 ω hω (z + a)
  have e₂ := hs (z - 2 * N * a + b)
  have e₃ := hs (z - b)
  dsimp only [v075329]
  rw [show z + ω + a = z + a + ω by ring, e₁, show z + ω - 2 * N * a + b = z - 2 * N * a + b + ω by ring, e₂,
    show z + ω - b = z - b + ω by ring, e₃]
  have hs₂ : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  have w354342 : Complex.exp (N * η ω * (2 * (z + a) + ω)) * Complex.exp (η ω * (z - 2 * N * a + b + ω / 2)) *
      Complex.exp (η ω * (z - b + ω / 2)) = Complex.exp (((N + 1 : ℕ) : ℂ) * η ω * (2 * z + ω)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (u (z + a) * θ (z - 2 * N * a + b) * θ (z - b) * Complex.exp (N * η ω * (2 * (z + a) + ω)) *
    Complex.exp (η ω * (z - 2 * N * a + b + ω / 2)) * Complex.exp (η ω * (z - b + ω / 2))) * hs₂ +
    (u (z + a) * θ (z - 2 * N * a + b) * θ (z - b)) * w354342

def v668546 (θ : ℂ → ℂ) (N : ℕ) (b : ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  v075329 θ N b (p.1 0) (p.2 0) * v075329 θ N b (p.1 1) (p.2 1)

def w128957 (θ : ℂ → ℂ) (N : ℕ) (b : ℂ) (a : Fin 2 → ℂ) :
    ((Fin 2 → ℂ) → ℂ) →ₗ[ℂ] ((Fin 2 → ℂ) → ℂ) where
  toFun G z := G (z + a) * v668546 θ N b (a, z)
  map_add' G H := by
    ext z
    simp [add_mul]
  map_smul' c G := by
    ext z
    simp [mul_assoc]

theorem w135017 {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : v907411 Λ η θ) {N : ℕ}
    {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ v124024 Λ η N) (b : ℂ) (a : Fin 2 → ℂ) :
    w128957 θ N b a f ∈ v124024 Λ η (N + 1) := by
  have hle : v124024 Λ η N ≤ (v124024 Λ η (N + 1)).comap (w128957 θ N b a) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, v, hu, w573381, rfl⟩
    refine Submodule.subset_span ⟨_, _, w697144 hθ hu b (a 0), w697144 hθ w573381 b (a 1), ?_⟩
    ext z
    simp only [w128957, v668546, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    ring
  exact hle hf

theorem w447012 {θ : ℂ → ℂ} (hθ : Differentiable ℂ θ) (N : ℕ) (b : ℂ) :
    AnalyticOnNhd ℂ (v668546 θ N b) Set.univ := by
  intro p _
  have w047094 : ∀ w, AnalyticAt ℂ θ w := hθ.analyticAt
  have hc : ∀ (i : Fin 2) (j : Bool), AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => (if j then p.1 else p.2) i) p := by
    intro i j
    cases j
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i ∘L ContinuousLinearMap.snd ℂ _ _).analyticAt p
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i ∘L ContinuousLinearMap.fst ℂ _ _).analyticAt p
  have hf : ∀ i : Fin 2, AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => v075329 θ N b (p.1 i) (p.2 i)) p := by
    intro i
    exact ((w047094 _).comp (((hc i false).sub (analyticAt_const.mul (hc i true))).add analyticAt_const)).mul
      ((w047094 _).comp ((hc i false).sub analyticAt_const))
  exact (hf 0).mul (hf 1)

theorem w083346 {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : v907411 Λ η θ) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin 2 → ℂ) : ∃ b : ℂ, ∀ γ i, θ (x γ i + b) ≠ 0 ∧ θ (x γ i - b) ≠ 0 := by
  have w725415 : (Λ.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.mp (Countable.of_equiv _ Λ.latticeEquivProd.toEquiv.symm)
  let w757149 : Set ℂ := ⋃ γ, ⋃ i, ((fun w => w - x γ i) '' Λ.lattice ∪ (fun w => x γ i - w) '' Λ.lattice)
  have w373821 : w757149.Countable :=
    Set.countable_iUnion fun γ => Set.countable_iUnion fun i => (w725415.image _).union (w725415.image _)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ w757149 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact not_countable_complex (w373821.mono fun b _ => h b)
  refine ⟨b, fun γ i => ⟨fun h => hb ?_, fun h => hb ?_⟩⟩
  · rw [hθ.zero_iff] at h
    exact Set.mem_iUnion_of_mem γ (Set.mem_iUnion_of_mem i (Or.inl ⟨_, h, by simp⟩))
  · rw [hθ.zero_iff] at h
    exact Set.mem_iUnion_of_mem γ (Set.mem_iUnion_of_mem i (Or.inr ⟨_, h, by simp⟩))

end w493567

open w493567 in
theorem w750381 : w493567 := by
  intro hL Λ η θ hθ N Γ _ x f hf
  obtain ⟨b, hb⟩ := w083346 hθ x
  have : FiniteDimensional ℂ (v124024 Λ η (N + 1)) :=
    Module.rank_lt_aleph0_iff.mp (((hL Λ η θ hθ (N + 1)).2.2).trans_lt (Cardinal.natCast_lt_aleph0))
  obtain ⟨n, p, h, hh, w354342⟩ := w480995 (v124024 Λ η (N + 1))
  have hU := w447012 hθ.differentiable N b
  have hfe : AnalyticOnNhd ℂ f Set.univ := ((hL Λ η θ hθ N).1 f hf).1
  refine ⟨n, v668546 θ N b, fun j a => f (p j + a) * v668546 θ N b (a, p j), h, hU, fun γ => ?_,
    fun j => ⟨?_, hh j⟩, fun a z => ?_⟩
  · simp only [v668546, v075329, Pi.zero_apply, mul_zero, sub_zero]
    exact mul_ne_zero (mul_ne_zero (hb γ 0).1 (hb γ 0).2) (mul_ne_zero (hb γ 1).1 (hb γ 1).2)
  · intro a _
    exact ((hfe _ trivial).comp (analyticAt_const.add analyticAt_id)).mul
      ((hU _ trivial).comp (analyticAt_id.prod analyticAt_const))
  · have := congrFun (w354342 _ (w135017 hθ hf b a)) z
    simpa [w128957, Finset.sum_apply] using this

end w387988.w875162
