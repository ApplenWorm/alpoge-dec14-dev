module
public import P.M08028
public import P.M18940

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w357961 w357961.w560388.w846893 MvPolynomial v160468.v668685

theorem w007521 {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → w300491 p (w526895.θ ⊕ w526895.η) k) (g w : ℕ)
    (hx : ∀ j, (x j (.inl ())).coeff 0 ^ w ≠ 0) :
    w526895.w894104 x g w fun _ => rename (v545052 w526895) (X (.inl ()) ^ w) where
  homogeneous _ := w765534 p <| by
    simpa [Cone.v668546] using (isWeightedHomogeneous_X k w526895.v668546 (.inl ())).pow w
  w991492 _ := by
    refine le_trans (Finset.sup_le fun d hd => ?_) (Nat.zero_le g)
    exact (w062036 _ (mem_support_iff.mp hd)).le
  exists_ne_zero j := ⟨(), (w343774 (𝒞 := w526895) (x j) _).trans_ne (by
    simpa only [map_pow, aeval_X] using hx j)⟩
  cross _ _ _ _ _ _ _ := rfl
  scale _ _ _ y _ _ t ht := by
    refine (w343774 (𝒞 := w526895) _ _).trans
      (Eq.trans ?_ (w343774 (𝒞 := w526895) y _).symm)
    simp only [w859663 ht]

theorem w689479 : w526895.w016848 1 := by
  have w313712 : ∀ a, |(1 : MvPolynomial (w526895.θ ⊕ w526895.η) ℤ).coeff a| ≤ ((1 : ℕ) : ℤ) := by
    intro a
    rw [coeff_one]
    split_ifs <;> simp
  refine ⟨∅, Empty.elim, by simp, by simp, by simp, fun y => y.elim, by simp, by simp, by simp,
    by simp, fun y => y.elim, by simp, fun _ => ⟨by simp, w313712⟩, fun _ => ⟨by simp, w313712⟩,
    fun _ i => by simp⟩

theorem w756829 (g : ℕ) : w526895.w276765 g 0 0 fun _ => 0 := by
  intro d p _ _ x _
  have h := w007521 x g 0 (by simp)
  exact ⟨_, fun f => ⟨by simpa using h.homogeneous f, by simp, h.w991492 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem w441709 (g : ℕ) (p₀ : ℕ → ℕ) :
    ¬ w526895.w276765 g 0 1 p₀ := by
  intro h
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (p₀ 1 + 1)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨P, hP, w713276, -⟩ := h 1 p hp (fun _ _ => 0)
    fun _ => ⟨fun G hG => by rw [Ideal.mem_bot.1 hG, map_zero], (), by simp⟩
  obtain ⟨f, hf⟩ := w713276 0
  refine hf ?_
  have h0 : (P f).coeff 0 = 0 := by
    by_contra hc
    simpa using (hP f).1 hc
  have hz : (fun v : v973332 w526895.depth =>
      (0 : WittVector p (w080701.w702044 p)).coeff v.1.2) = fun _ => 0 := by
    funext v
    simp
  rw [ev, hz, aeval_zero', constantCoeff_eq, h0, map_zero]

end w439130.w611278.w451509
