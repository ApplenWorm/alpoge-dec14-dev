module
public import P.M37192

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w357961 w357961.w560388.w846893 MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A : Type} [CommRing A]

theorem w692738 (y : w300491 p σ A) (G : MvPolynomial σ ℤ) :
    (aeval y G).coeff 0 = aeval (fun l => (y l).coeff 0) G := by
  have := DFunLike.congr_fun
    (comp_aeval y (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this

theorem w146660 {y : w300491 p σ A} {G : MvPolynomial σ ℤ} (h : aeval y G = 0) :
    aeval (fun l => (y l).coeff 0) G = 0 := by
  rw [← w692738, h, WittVector.zero_coeff]

theorem w859663 {t : WittVector p A} (ht : t.coeff 0 = 1) (n : ℕ)
    (w : WittVector p A) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

end Witt

theorem w278586 {σ τ R M : Type*} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {w' : τ → M} {e : σ → τ} (he : ∀ i, w' (e i) = w i) {G : MvPolynomial σ R}
    {m : M} (hG : G.IsWeightedHomogeneous w m) : (rename e G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [he]

theorem w879753 {σ R : Type*} [CommSemiring R] {w : σ → ℕ}
    {E : MvPolynomial σ R} (hE : E.IsWeightedHomogeneous w 0) (T : MvPolynomial σ R) :
    (E * T).weightedTotalDegree w ≤ T.weightedTotalDegree w := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add, hE (mem_support_iff.mp ha), zero_add]
  exact le_weightedTotalDegree w hb

section Cone

variable (𝒞 : Cone)

def v545052 (l : 𝒞.θ ⊕ 𝒞.η) : v973332 𝒞.depth :=
  ⟨(l, 0), by cases l <;> simp [Cone.depth]⟩

def w476218 (m : 𝒞.θ) : v973332 𝒞.depth :=
  ⟨(.inl m, 1), by simp [Cone.depth]⟩

theorem w793371 : Function.Injective (v545052 𝒞) :=
  fun _ _ h => congrArg (fun v : v973332 𝒞.depth => v.1.1) h

variable {𝒞}

theorem w671845 (v : v973332 𝒞.depth) :
    (∃ l, v = v545052 𝒞 l) ∨ ∃ m, v = w476218 𝒞 m := by
  obtain ⟨⟨l, n⟩, h⟩ := v
  rcases l with m | y
  · have hn : n < 2 := h
    interval_cases n
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  · have hn : n < 1 := h
    interval_cases n
    exact .inl ⟨_, rfl⟩

variable {k : Type} [CommRing k]

theorem w343774 {p : ℕ} {A : Type} [CommRing A] [Algebra k A]
    (y : w300491 p (𝒞.θ ⊕ 𝒞.η) A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    ev k 𝒞.depth y (rename (v545052 𝒞) G) = aeval (fun l => (y l).coeff 0) G := by
  rw [ev, aeval_rename]
  rfl

theorem w765534 (p : ℕ) {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k} {m : ℕ}
    (hG : G.IsWeightedHomogeneous 𝒞.v668546 m) :
    (rename (v545052 𝒞) G).IsWeightedHomogeneous (fun v => 𝒞.v668546 v.1.1 * p ^ v.1.2) m :=
  w278586 (fun l => by simp [v545052]) hG

theorem w062036 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    (rename (v545052 𝒞) G).IsWeightedHomogeneous (fun v => v.1.2) 0 :=
  w278586 (w := fun _ => 0) (fun l => by simp [v545052])
    fun d _ => by simp [Finsupp.weight_apply]

end Cone

end w439130.w611278.w451509
