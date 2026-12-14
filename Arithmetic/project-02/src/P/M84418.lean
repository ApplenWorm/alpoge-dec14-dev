import P.M58238

noncomputable section

namespace w439130.w285463.v861911



def w226743 (𝒰 : Ultrafilter ℕ) (L : ℕ → Type) [∀ k, Field (L k)] :
    Ideal (∀ k, L k) where
  carrier := {w | ∀ᶠ k in (𝒰 : Filter ℕ), w k = 0}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' := fun {a b} ha hb => by
    change ∀ᶠ k in (𝒰 : Filter ℕ), a k = 0 at ha
    change ∀ᶠ k in (𝒰 : Filter ℕ), b k = 0 at hb
    change ∀ᶠ k in (𝒰 : Filter ℕ), (a + b) k = 0
    filter_upwards [ha, hb] with k hak w051119
    simp [hak, w051119]
  smul_mem' := fun c {w} hw => by
    change ∀ᶠ k in (𝒰 : Filter ℕ), w k = 0 at hw
    change ∀ᶠ k in (𝒰 : Filter ℕ), (c * w) k = 0
    filter_upwards [hw] with k hk
    simp [hk]

theorem w347953 (𝒰 : Ultrafilter ℕ) (L : ℕ → Type)
    [∀ k, Field (L k)] : (w226743 𝒰 L).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨?_, fun J x hIJ hx hxJ => ?_⟩
  · intro h
    have h' : ∀ᶠ k in (𝒰 : Filter ℕ), (1 : ∀ k, L k) k = 0 := h
    obtain ⟨k, hk⟩ := h'.exists
    exact one_ne_zero hk
  · have hx' : ¬ ∀ᶠ k in (𝒰 : Filter ℕ), x k = 0 := hx
    have w713276 : ∀ᶠ k in (𝒰 : Filter ℕ), x k ≠ 0 := Ultrafilter.eventually_not.2 hx'
    have hmem : x * (fun k => (x k)⁻¹) - 1 ∈ J := hIJ (by
      change ∀ᶠ k in (𝒰 : Filter ℕ), (x * (fun k => (x k)⁻¹) - 1) k = 0
      filter_upwards [w713276] with k hk
      simp [hk])
    have h1 := J.sub_mem (J.mul_mem_right (fun k => (x k)⁻¹) hxJ) hmem
    simpa using h1

theorem w306954 : w561980 := by
  intro _ 𝒰 L _
  refine ⟨?_, ?_⟩
  · have := w347953 𝒰 L
    let _ : Field ((∀ k, L k) ⧸ w226743 𝒰 L) := Ideal.Quotient.field _
    exact ⟨_, inferInstance, Ideal.Quotient.mk (w226743 𝒰 L),
      Ideal.Quotient.mk_surjective,
      fun w => Ideal.Quotient.eq_zero_iff_mem (I := w226743 𝒰 L)⟩
  · intro E _ K Ω _ _ e ℓ φ he hℓ
    refine ⟨fun hE => charZero_of_inj_zero fun n hn => ?_, ?_⟩
    · have h0 : e (n : ∀ k, E k) = 0 := by rw [map_natCast]; exact hn
      obtain ⟨k, hk⟩ := ((he.2 _).1 h0).exists
      have hk' : (n : E k) = 0 := hk
      exact (Nat.cast_eq_zero (R := E k)).1 hk'
    · let g : (∀ k, E k) →+* Ω :=
        ℓ.comp (RingHom.pi fun k => (φ k).comp (Pi.evalRingHom E k))
      have hg : RingHom.ker e ≤ RingHom.ker g := by
        intro w hw
        rw [RingHom.mem_ker] at hw ⊢
        change ℓ (fun k => φ k (w k)) = 0
        refine (hℓ.2 _).2 ?_
        filter_upwards [(he.2 w).1 hw] with k hk
        simp [hk]
      exact ⟨(e.liftOfSurjective he.1) ⟨g, hg⟩,
        fun w => (RingHom.liftOfSurjective_comp_apply e he.1 ⟨g, hg⟩ w).trans rfl⟩

end w439130.w285463.v861911
