import P.M49779

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open w439130.V.w214750.v126221 (subst)
open w439130.v262029.w988133.v477383
variable {F : Type} [Field F]

private theorem w900793 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem w734982 {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem w841541 {ι γ γ' : Type} (c : γ → F) (c' : γ' → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι → MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]

private theorem w164211 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = w021680 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = w021680 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w021680]
    · rintro (k | l) <;> simp [w021680]
  exact RingHom.congr_fun h P

private theorem w110377 {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem w376496 : w524929 := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (w605736 𝓛 γ' (.inl l)) = rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => w734982 c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (w605736 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => w841541 c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔ l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact w900793 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩) (hS.2.1 l)
    · exact w900793 (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, w164211]
      exact hA.zero i
  · intro v w573381 hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact w573381 _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, w110377] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have w557112 := hA.w746881
      rw [v882934, AlgHom.map_det] at w557112
      by_contra w713276
      refine w557112 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, w713276, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1] using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end w439130.v274497.v827334
