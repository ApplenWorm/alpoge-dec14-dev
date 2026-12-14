module

public import P.M62118

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w357961 w357961.w560388.w846893 MvPolynomial

variable {𝒞 : Cone} {k : Type} [CommRing k]

private def w192970 (c : 𝒞.θ → k) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  ∑ a, C (c a) * X (.inl a)

private theorem w646631 (c : 𝒞.θ → k) :
    (w192970 c).IsWeightedHomogeneous 𝒞.v668546 1 :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ => by
    have h := (isWeightedHomogeneous_C 𝒞.v668546 (c a)).mul
      (isWeightedHomogeneous_X k 𝒞.v668546 (.inl a))
    rw [zero_add] at h
    exact h

private theorem w247304 {A : Type} [CommRing A] [Algebra k A] (c : 𝒞.θ → k)
    (z : 𝒞.θ ⊕ 𝒞.η → A) : aeval z (w192970 c) = ∑ a, c a • z (.inl a) := by
  simp [w192970, Algebra.smul_def]

theorem w412010 : w581702 := by
  intro w671896 𝒞 p _ k D _ _ _ x g w m P hx hP
  obtain ⟨c, hc⟩ := w671896 k 𝒞.θ D (fun _ => k) (fun j a => (x j (.inl a)).coeff 0)
    fun j h => (hx j).elim fun a ha => ha (congrFun h a)
  set L := rename (v545052 𝒞) (w192970 c)
  have hL {S : Type} [CommRing S] [Algebra k S] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S) :
      ev k 𝒞.depth y L = ∑ a, c a • (y (.inl a)).coeff 0 := by
    rw [w343774, w247304]
  refine ⟨fun f => L ^ m * P f, ⟨fun f => ?_, fun f => ?_, fun j => ?_, ?_, ?_⟩⟩
  · rw [add_comm]
    simpa using ((w765534 p
      (w646631 c)).pow m).mul (hP.homogeneous f)
  · exact (w879753
      (by simpa using (w062036 _).pow m) _).trans
      (hP.w991492 f)
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rw [map_mul, map_pow, hL]; exact mul_ne_zero (pow_ne_zero _ (hc j)) hf⟩
  · intro S _ _ y hy f f'
    simp only [map_mul, map_pow]
    rw [mul_left_comm, hP.cross S y hy f f', mul_left_comm]
  · intro S _ _ y hy f t ht
    simp only [map_mul, map_pow, hL, w859663 ht, hP.scale S y hy f t ht]

end w439130.w611278.w451509
