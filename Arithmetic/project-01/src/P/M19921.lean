import P.M42459
set_option autoImplicit false

noncomputable section
namespace w249175.P
open Filter Topology

lemma w840135.v867707 {g : ℕ} (f : (Fin g → ℂ) → ℂ) (hf : Differentiable ℂ f) (x y : Fin g → ℂ)
    (h : ∀ t : ℝ, f (x + t • y) = 0) : f (x + Complex.I • y) = 0 := by
  have h1 : Differentiable ℂ fun t : ℂ => f (x + t • y) := hf.comp (by fun_prop)
  have h2 : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => Complex.ofReal_injective.ne ht
  have h3 : (fun t : ℂ => f (x + t • y)) = fun _ => 0 :=
    AnalyticOnNhd.eq_of_frequently_eq (fun z _ => h1.analyticAt z) analyticOnNhd_const
      (h2.frequently (Frequently.of_forall fun t => by
        have h4 : (t : ℂ) • y = t • y := by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        show f (x + (t : ℂ) • y) = 0
        rw [h4, h t]))
  exact congrFun h3 Complex.I

lemma w840135.v537254 {g : ℕ} (Λ S₀ : AddSubgroup (Fin g → ℂ)) (F : Set ((Fin g → ℂ) → ℂ)) (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hp : ∀ f ∈ F, ∀ l ∈ Λ, ∀ z, f z = 0 → f (z + l) = 0) (hS : ∀ z ∈ S₀, ∀ f ∈ F, f z = 0) (hle : Λ ≤ S₀)
    (str : ∀ S : AddSubgroup (Fin g → ℂ), Λ ≤ S → IsClosed (S : Set (Fin g → ℂ)) →
      ∃ (U : Submodule ℝ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧
        U = Submodule.span ℝ (U ∩ Λ : Set (Fin g → ℂ)) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U) :
    ∃ (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set (Fin g → ℂ))) ∧
      (∀ z ∈ U, ∀ f ∈ F, f z = 0) ∧ ∀ z ∈ S₀, ∃ l ∈ Λ, N • z - l ∈ U := by
  have w512847 : IsClosed {z | ∀ f ∈ F, f z = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_eq (hF f hf).continuous continuous_const
  have hc : ∀ S : AddSubgroup (Fin g → ℂ), (∀ z ∈ S, ∀ f ∈ F, f z = 0) → ∀ z, (∀ t : ℝ, t • z ∈ S.topologicalClosure) →
      ∀ f ∈ F, f z = 0 := fun S h z hz =>
    closure_minimal (t := {z | ∀ f ∈ F, f z = 0}) h w512847 (show z ∈ S.topologicalClosure by simpa using hz 1)
  obtain ⟨U₀, N, hN, h1, -, h3⟩ := str S₀.topologicalClosure (hle.trans S₀.le_topologicalClosure)
    S₀.isClosed_topologicalClosure
  obtain ⟨W, ⟨w547309, hW⟩, hm⟩ := (wellFounded_gt (α := Submodule ℝ (Fin g → ℂ))).has_min
    {W | U₀ ≤ W ∧ ∀ z ∈ W, ∀ f ∈ F, f z = 0} ⟨U₀, le_rfl, fun z hz => hc S₀ hS z ((h1 z).1 hz)⟩
  have hmax : ∀ W', W ≤ W' → (∀ z ∈ W', ∀ f ∈ F, f z = 0) → W = W' := fun W' h h' =>
    h.eq_or_lt.resolve_right (hm W' ⟨w547309.trans h, h'⟩)
  have hI : ∀ z ∈ W, Complex.I • z ∈ W := fun z hz => by
    let J : (Fin g → ℂ) →ₗ[ℝ] Fin g → ℂ := (Complex.I • LinearMap.id : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ).restrictScalars ℝ
    have h4 := hmax (W ⊔ W.map J) le_sup_left fun w hw f hf => by
      obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
      exact w840135.v867707 f (hF f hf) x y fun t => hW _ (W.add_mem hx (W.smul_mem t hy)) f hf
    exact h4.ge (Submodule.mem_sup_right ⟨z, hz, rfl⟩)
  obtain ⟨U, -, -, h5, w911673, -⟩ := str (W.toAddSubgroup ⊔ Λ).topologicalClosure
    (le_sup_right.trans (AddSubgroup.le_topologicalClosure _)) (AddSubgroup.isClosed_topologicalClosure _)
  have h7 : W = U := hmax U (fun z hz => (h5 z).2 fun t => AddSubgroup.le_topologicalClosure _
    (AddSubgroup.mem_sup_left (W.smul_mem t hz))) fun z hz => hc _ (fun w hw f hf => by
      obtain ⟨x, hx, l, hl, rfl⟩ := AddSubgroup.mem_sup.1 hw
      exact hp f hf l hl x (hW x hx f hf)) z ((h5 z).1 hz)
  subst h7
  refine ⟨⟨W.toAddSubmonoid, fun c z hz => ?_⟩, N, hN, fun z hz => w911673.le hz, hW, fun z hz => ?_⟩
  · have w376869 : c • z = c.re • z + c.im • Complex.I • z := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im c]
      ring
    rw [w376869]
    exact W.add_mem (W.smul_mem _ hz) (W.smul_mem _ (hI z hz))
  · obtain ⟨l, hl, w376869⟩ := h3 z (S₀.le_topologicalClosure hz)
    exact ⟨l, hl, w547309 w376869⟩

lemma w840135.hom {I : Type} [Fintype I] (k : ℕ) (P : (Fin k → I) → ℂ) (c : ℂ) (v : I → ℂ) :
    ∑ w, P w * ∏ s, (c • v) (w s) = c ^ k * ∑ w, P w * ∏ s, v (w s) := by
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

lemma w840135.v044035 {g : ℕ} {K G I : Type} [Field K] [AddCommGroup G] [Fintype I] (e : K →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ))
    (u : AddSubgroup ((Fin g → ℂ) × G)) (y : G → I → K) (Γ : AddSubgroup G) (ϑ : (Fin g → ℂ) → I → ℂ)
    (hd : Differentiable ℂ ϑ) (hp : ∀ l ∈ Λ, ∀ z, ∃ c : ℂ, ϑ (z + l) = c • ϑ z) (w713276 : ∀ z, ϑ z ≠ 0)
    (hy : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) (hk : ∀ l ∈ Λ, (l, 0) ∈ u)
    (str : ∀ S : AddSubgroup (Fin g → ℂ), Λ ≤ S → IsClosed (S : Set (Fin g → ℂ)) →
      ∃ (U : Submodule ℝ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧
        U = Submodule.span ℝ (U ∩ Λ : Set (Fin g → ℂ)) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U) :
    ∃ (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set (Fin g → ℂ))) ∧
      ∀ z a, (z, a) ∈ u → (z ∈ U → ∀ (k : ℕ) (p : (Fin k → I) → K), (∀ b ∈ Γ, ∑ w, p w * ∏ s, y b (w s) = 0) →
        ∑ w, p w * ∏ s, y a (w s) = 0) ∧ (a ∈ Γ → ∃ l ∈ Λ, N • z - l ∈ U) := by
  have w573381 : ∀ z a, (z, a) ∈ u → ∀ (k : ℕ) (p : (Fin k → I) → K),
      ∑ w, e (p w) * ∏ s, ϑ z (w s) = 0 ↔ ∑ w, p w * ∏ s, y a (w s) = 0 := fun z a h k p => by
    obtain ⟨c, hc⟩ := hy z a h
    have h0 : c ≠ 0 := fun h0 => w713276 z (by rw [hc, h0, zero_smul])
    rw [hc, w840135.hom, mul_eq_zero, or_iff_right (pow_ne_zero k h0), ← map_eq_zero_iff e e.injective]
    simp only [map_sum, map_mul, map_prod, Function.comp_apply]
  obtain ⟨U, N, hN, h1, h2, h3⟩ := w840135.v537254 Λ ((u ⊓ Γ.comap (AddMonoidHom.snd _ _)).map (AddMonoidHom.fst _ _))
    {f | ∃ (k : ℕ) (p : (Fin k → I) → K), (∀ b ∈ Γ, ∑ w, p w * ∏ s, y b (w s) = 0) ∧
      f = fun z => ∑ w, e (p w) * ∏ s, ϑ z (w s)}
    (by
      rintro _ ⟨k, p, -, rfl⟩
      have h := differentiable_pi.1 hd
      fun_prop)
    (by
      rintro _ ⟨k, p, -, rfl⟩ l hl z h
      obtain ⟨c, hc⟩ := hp l hl z
      simp only at h ⊢
      rw [hc, w840135.hom, h, mul_zero])
    (by
      rintro _ ⟨⟨z, a⟩, ⟨h, ha⟩, rfl⟩ _ ⟨k, p, hp, rfl⟩
      exact (w573381 z a h k p).2 (hp a ha))
    (fun l hl => ⟨(l, 0), ⟨hk l hl, Γ.zero_mem⟩, rfl⟩) str
  exact ⟨U, N, hN, h1, fun z a h => ⟨fun hz k p hp => (w573381 z a h k p).1 (h2 z hz _ ⟨k, p, hp, rfl⟩),
    fun ha => h3 z ⟨(z, a), ⟨h, ha⟩, rfl⟩⟩⟩

end w249175.P

theorem w249175.P.v038667 (hS : w249175.w716099) : w249175.w488032 := by
  intro g G _ e Λ u hb I _ H y Γ ⟨ϑ, hT, w713276, hy⟩
  exact w249175.P.w840135.v044035 e Λ u y Γ ϑ hT.diff (fun l hl z => (hT.w443008 l hl).elim fun _ h => ⟨_, h.2 z⟩) w713276 hy
    (fun l hl => (hb.ker.1 l).2 hl) fun S h1 h2 => hS (Fin g → ℂ) Λ S hb.w502884.1 hb.w502884.2 h1 h2
