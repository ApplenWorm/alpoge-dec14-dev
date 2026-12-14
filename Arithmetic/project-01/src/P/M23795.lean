module
public import P.M31310
public import P.M98438

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

theorem w466598.v950857 (P : w466598 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) : ∃ v : P.η → ℂ, ∀ (G : MvPolynomial P.v185394 ℤ) (F : w034115 g),
      aeval P.w763552 G = algebraMap (w034115 g) (w951984 g) F → ∀ x : w144373 g, x.1 none = 1 →
        w144437 x.1 = τ → aeval (Sum.elim (w667951 M τ) v) G = F.1 x := by
  classical
  have hC : ∀ {σ S : Type} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ), f (C n) = f' (C n) :=
    fun f f' n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n
  obtain ⟨x₀, w705225, w662807⟩ := w959643 hτ 1
  let j := algebraMap (w034115 g) (w951984 g)
  have hj : Function.Injective j := IsFractionRing.injective (w034115 g) (w951984 g)
  let ι : MvPolynomial P.v185394 ℤ ⧸ P.v714870 →+* w951984 g :=
    Ideal.Quotient.lift P.v714870 (aeval P.w763552).toRingHom fun a ha => ha
  have hι : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have w160328 : ∀ G, ι (Ideal.Quotient.mk P.v714870 G) = aeval P.w763552 G := fun G => rfl
  let e : w034115 g ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict
      ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let A : Subring (MvPolynomial P.v185394 ℤ ⧸ P.v714870) := j.range.comap ι
  let φ : A →+* ℂ := (w439130.w056416.w999892.v080867 x₀).toRingHom.comp
    (e.symm.toRingHom.comp ((ι.comp A.subtype).codRestrict j.range fun a => a.2))
  have hφ : ∀ (r : A) (F : w034115 g), ι r = j F → φ r = F.1 x₀ := by
    intro r F h
    have he : e.symm ⟨ι r, r.2⟩ = F := e.symm_apply_eq.mpr (Subtype.ext h)
    change w439130.w056416.w999892.v080867 x₀ (e.symm ⟨ι r, r.2⟩) = F.1 x₀
    rw [he]
    rfl
  have w817848 : ∀ a, Ideal.Quotient.mk P.v714870 (X (Sum.inl a)) ∈ A := fun a =>
    ⟨w252331 M a, by simp [w160328, w466598.w763552, w131093, j]⟩
  let w889947 : MvPolynomial (w935068 g M) ℤ →+* A :=
    eval₂Hom (Int.castRingHom A) fun a => ⟨_, w817848 a⟩
  have w211035 : ι.comp ((algebraMap A (MvPolynomial P.v185394 ℤ ⧸ P.v714870)).comp w889947) =
      eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun a => ?_)
    · exact hC _ _ n
    · simp only [RingHom.comp_apply, w889947, eval₂Hom_X']
      exact (w160328 (X (Sum.inl a))).trans (by simp [w466598.w763552])
  have hX : ∀ i, Ideal.Quotient.mk P.v714870 (X i) ∈
      integralClosure A (MvPolynomial P.v185394 ℤ ⧸ P.v714870) := by
    rintro (a | y)
    · exact (integralClosure A _).algebraMap_mem ⟨_, w817848 a⟩
    · obtain ⟨q, hq, w190203⟩ := P.integral y
      refine ⟨q.map w889947, hq.map w889947, hι ?_⟩
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, w211035, map_zero, w160328]
      simpa [w466598.w763552] using w190203
  have : Algebra.IsIntegral A (MvPolynomial P.v185394 ℤ ⧸ P.v714870) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk P.v714870 G ∈ integralClosure A _
    induction G using MvPolynomial.induction_on with
    | C n =>
      rw [show Ideal.Quotient.mk P.v714870 (C n) = (n : MvPolynomial P.v185394 ℤ ⧸ P.v714870) from
        eq_intCast ((Ideal.Quotient.mk P.v714870).comp C) n]
      exact intCast_mem _ n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX i)
  obtain ⟨ψ, hψ⟩ := w439130.w056416.w918010
    (B := MvPolynomial P.v185394 ℤ ⧸ P.v714870) φ (by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [show a = 0 from Subtype.ext ha, map_zero])
  refine ⟨fun y => ψ (Ideal.Quotient.mk P.v714870 (X (Sum.inr y))), ?_⟩
  intro G F w927910 x hx1 w972444
  have hx : x = x₀ := by
    refine Subtype.ext (funext fun o => ?_)
    rcases o with _ | p
    · exact hx1.trans w662807.symm
    · exact congrFun (w935305 (w972444.trans w705225.symm)) p
  subst hx
  have w920820 : ∀ r : A, ψ r = φ r := fun r => RingHom.congr_fun hψ r
  have key : (aeval (Sum.elim (w667951 M τ) fun y =>
      ψ (Ideal.Quotient.mk P.v714870 (X (Sum.inr y))))).toRingHom =
      ψ.comp (Ideal.Quotient.mk P.v714870) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · exact hC _ _ n
    · rcases i with a | y
      · have h := w920820 ⟨_, w817848 a⟩
        rw [hφ _ (w252331 M a) (by simp [w160328, w466598.w763552, w131093, j]),
          w025360, hx1, w972444, one_mul] at h
        simpa using h.symm
      · simp
  have hmem : Ideal.Quotient.mk P.v714870 G ∈ A := ⟨F, by rw [w160328, w927910]⟩
  exact (RingHom.congr_fun key G).trans ((w920820 ⟨_, hmem⟩).trans (hφ _ F (by rw [w160328, w927910])))

end w439130.w611278
