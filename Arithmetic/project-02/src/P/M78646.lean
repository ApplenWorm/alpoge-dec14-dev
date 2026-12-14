import P.M96993

namespace w439130.w902588.Pair

open Module IntermediateField w439130.w902588 w439130.w902588.Pair.w679100

theorem w954022 : w069302 := by
  intro hw hp L Ω F _ _ _ _ _ _ t hB hg C r d₀ d a₀ a hS
  obtain ⟨-, θ, hθ, -, -, hconj⟩ := hp Ω F C.X
  have hfin : FiniteDimensional Ω (C.X.R 2 0) := hw.w581873 Ω F _
  have w795580 : ((2 : ℤ) • C.X.K + 0 : v211053 Ω F).v957260 = 2 * (2 * (w236986 Ω F : ℤ) - 2) := by
    rw [add_zero, v211053.w276862, hw.w350606 Ω F C.X]
  have hR : (finrank Ω (C.X.R 2 0) : ℤ) = 3 * w236986 Ω F - 3 := by
    have := hw.w556807 Ω F ((2 : ℤ) • C.X.K + 0) (by rw [w795580]; omega)
    rw [w795580] at this
    unfold Frame.R
    linarith
  set K := LinearMap.ker (θ d₀) with w423438
  have w584558 : r ≤ finrank Ω K := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (θ d₀)
    have h2 : finrank Ω (LinearMap.range (θ d₀)) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    have h3 := hS.card
    rw [← w423438] at h1
    omega
  let Φ : K →ₗ[Ω] (Fin r → Ω) := LinearMap.pi fun i => (θ (d i)).comp K.subtype
  have hΦ : ∀ k i, Φ k i = θ (d i) k.1 := fun k i => rfl
  have w099518 : ∀ q : C.X.R 2 0, w076561 C.X a₀ q = θ d₀ q := hθ d₀ a₀ hS.lift.1
  have w902805 : ∀ i (q : C.X.R 2 0), w076561 C.X (a i) q = θ (d i) q := fun i =>
    hθ (d i) (a i) (hS.lift.2 i)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro k hk
    have h0 : ((k : C.X.R 2 0) : F) = 0 :=
      hS.inj _ k.1.2 ((w099518 k.1).trans (LinearMap.mem_ker.mp k.2)) fun i => by
        rw [w902805, ← hΦ, hk]
        rfl
    exact Subtype.ext (Subtype.ext h0)
  have w182131 : finrank Ω K ≤ r := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun]; omega)).mp hinj
  let E := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hE : ∀ c, Φ (E.symm c) = c := fun c => E.apply_symm_apply c
  let e : Fin r → F := fun i => ((E.symm (Pi.single i 1)).1 : F)
  have hsum : ∀ c : Fin r → Ω, ∑ l, c l • e l = ((E.symm c).1 : F) := by
    intro c
    have hc : c = ∑ l, c l • (Pi.single l 1 : Fin r → Ω) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc]
    simp [e, map_sum, map_smul]
  have hmem : ∀ c : Fin r → Ω, ((E.symm c).1 : F) ∈ C.X.R 2 0 := fun c => (E.symm c).1.2
  have w953443 : ∀ c : Fin r → Ω, w076561 C.X a₀ ((E.symm c).1 : F) = 0 := fun c =>
    (w099518 _).trans (LinearMap.mem_ker.mp (E.symm c).2)
  have w000669 : ∀ c i, w076561 C.X (a i) ((E.symm c).1 : F) = c i := fun c i => by
    rw [w902805, ← hΦ, hE]
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [hsum] at hc
    have h0 : E.symm c = E.symm 0 := (Subtype.ext (Subtype.ext hc)).trans (map_zero E.symm).symm
    simpa using congrFun (E.symm.injective h0) i
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨hmem _, w953443 _⟩
    · rw [Submodule.span_le]
      rintro q ⟨hq, w190203⟩
      let k : K := ⟨⟨q, hq⟩, LinearMap.mem_ker.mpr ((w099518 ⟨q, hq⟩).symm.trans w190203)⟩
      have w912812 : q = ∑ l, Φ k l • e l := by
        rw [hsum]
        have hk : E.symm (Φ k) = k := E.symm_apply_apply k
        rw [hk]
      rw [w912812]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · intro γ i
    have hjc : ∀ c, C.ρ γ (algebraMap Ω F c) = algebraMap Ω F (γ.toRingEquiv c) := C.w144029 γ
    have w537968 : C.ρ γ C.X.x = C.X.x := C.fix γ
    have hfix : ∀ y ∈ L⟮t⟯, γ.toRingEquiv y = y := fun y hy => by
      simpa using γ.commutes ⟨y, C.N.1.algebraMap_mem ⟨y, hy⟩⟩
    have hcomm : ∀ δ : Derivation ℤ Ω Ω, δ t ∈ L⟮t⟯ → (∀ c : L, δ (algebraMap L Ω c) ∈ L⟮t⟯) →
        ∀ c, δ (γ.toRingEquiv c) = γ.toRingEquiv (δ c) := fun δ ht hL =>
      w962947 hB hw.w890302 δ (fun y hy => w652443 t δ ht hL hy) _ hfix
    have hc0 := hcomm d₀ (by rw [hS.w578634.1]; exact one_mem _) fun c => by
      rw [hS.w578634.2]
      exact zero_mem _
    have hci : ∀ l c, d l (γ.toRingEquiv c) = γ.toRingEquiv (d l c) := fun l =>
      hcomm (d l) (by rw [(hS.w023256 l).1]; exact zero_mem _) fun c => by
        obtain ⟨c', hc'⟩ := (hS.w023256 l).2 c
        rw [hc']
        exact IntermediateField.algebraMap_mem _ c'
    have w627974 : ∀ q ∈ C.X.R 2 0, C.ρ γ q ∈ C.X.R 2 0 := fun q hq =>
      w396102 hw C.X (C.ρ γ) γ.toRingEquiv hjc w537968 2 hq
    have w671225 : ∀ δ : Derivation ℤ Ω Ω, (∀ c, δ (γ.toRingEquiv c) = γ.toRingEquiv (δ c)) →
        ∀ q : C.X.R 2 0, θ δ ⟨C.ρ γ q, w627974 q q.2⟩ = γ.toRingEquiv (θ δ q) := fun δ hδ q =>
      hconj (C.ρ γ) γ.toRingEquiv hjc δ δ hδ q ⟨C.ρ γ q, w627974 q q.2⟩ (by simp [w537968, C.X.hD])
    set k := E.symm (Pi.single i 1) with w082246
    have w532320 : θ d₀ ⟨C.ρ γ k.1, w627974 _ k.1.2⟩ = 0 := by
      rw [w671225 d₀ hc0, LinearMap.mem_ker.mp k.2, map_zero]
    let k' : K := ⟨⟨C.ρ γ k.1, w627974 _ k.1.2⟩, LinearMap.mem_ker.mpr w532320⟩
    have w058584 : k' = k := hinj (by
      funext l
      have hk : Φ k = Pi.single i 1 := hE _
      change θ (d l) ⟨C.ρ γ k.1, w627974 _ k.1.2⟩ = Φ k l
      rw [w671225 (d l) (hci l), ← hΦ, hk]
      by_cases h : l = i
      · subst h
        simp
      · simp [h])
    exact congrArg (fun x : K => ((x.1 : C.X.R 2 0) : F)) w058584
  · intro c
    rw [hsum]
    exact ⟨hmem c, w953443 c, w000669 c⟩

end w439130.w902588.Pair
