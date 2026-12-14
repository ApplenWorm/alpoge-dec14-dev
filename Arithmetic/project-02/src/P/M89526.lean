import P.M83051

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w890394 (hI : w312677) (hM : w458836) {D E : v211053 k F} {a b : F}
    (ha : a ∈ w169090 k D) (hb : b ∈ w169090 k E) : a * b ∈ w169090 k (D + E) := by
  rw [hI k F] at ha hb ⊢
  intro P
  rw [Finsupp.add_apply, neg_add]
  exact P.w058150 hM (ha P) (hb P)

private noncomputable def w564637 (B : v211053 k F) (s t : F) : (w169090 k B × w169090 k B) →ₗ[k] F :=
  (LinearMap.mulLeft k s).comp ((w169090 k B).subtype.comp (LinearMap.fst k _ _)) +
    (LinearMap.mulLeft k t).comp ((w169090 k B).subtype.comp (LinearMap.snd k _ _))

omit [w030724 k F] in
private theorem w454206 (B : v211053 k F) (s t : F) (p : w169090 k B × w169090 k B) :
    w564637 B s t p = s * p.1 + t * p.2 := rfl

private noncomputable def w530274 (hI : w312677) (hM : w458836) {A B : v211053 k F} {s t : F}
    (hs : s ∈ w169090 k A) (ht : t ∈ w169090 k A) : w169090 k (B - A) →ₗ[k] w169090 k B × w169090 k B :=
  LinearMap.prod
    (LinearMap.codRestrict (w169090 k B) ((LinearMap.mulLeft k t).comp (w169090 k (B - A)).subtype)
      fun w => by
        have h := w890394 hI hM ht w.2
        rwa [add_sub_cancel] at h)
    (LinearMap.codRestrict (w169090 k B) (-(LinearMap.mulLeft k s).comp (w169090 k (B - A)).subtype)
      fun w => by
        have h := w890394 hI hM hs w.2
        rw [add_sub_cancel] at h
        exact neg_mem h)

private theorem w143820 (hP : w544233) (hL : w536477) (hN : w899874) (hI : w312677)
    (hF : w246001) (hM : w458836) {A B : v211053 k F} {s t : F} (hs : s ∈ w169090 k A)
    (ht : t ∈ w169090 k A) (hs0 : s ≠ 0) (w846707 : t ≠ 0)
    (hst : ∀ P : w877358 k F, P.v121985 s + A P = 0 ∨ P.v121985 t + A P = 0)
    (w795580 : 2 * (w236986 k F : ℤ) - 2 < (B - A).v957260) :
    LinearMap.range (w564637 B s t) = w169090 k (A + B) := by
  have := hF k F B
  have := hF k F (B - A)
  have := hF k F (A + B)
  have hA : 0 ≤ A.v957260 := by
    by_contra h
    have hbot := hN k F A (by omega)
    rw [hbot, Submodule.mem_bot] at hs
    exact hs0 hs
  have hBA := v211053.w670036 B A
  have hAB := v211053.w763942 A B
  have w187344 := hL k F B (by omega)
  have w047225 := hL k F (B - A) w795580
  have w363657 := hL k F (A + B) (by omega)
  have hle : LinearMap.range (w564637 B s t) ≤ w169090 k (A + B) := by
    rintro _ ⟨p, rfl⟩
    rw [w454206]
    exact add_mem (w890394 hI hM hs p.1.2) (w890394 hI hM ht p.2.2)
  have w441061 : LinearMap.ker (w564637 B s t) =
      LinearMap.range (w530274 (B := B) hI hM hs ht) := by
    ext p
    constructor
    · intro hp
      rw [LinearMap.mem_ker, w454206] at hp
      obtain ⟨w, hw, h1, h2⟩ := hP k F A B s t p.1 p.2 hs ht hs0 w846707 hst p.1.2 p.2.2 hp
      refine ⟨⟨w, hw⟩, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker, w454206]
      show s * (t * (w : F)) + t * (-(s * (w : F))) = 0
      ring
  have hinj : Function.Injective (w530274 (B := B) hI hM hs ht) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := congrArg (fun p : w169090 k B × w169090 k B => (p.1 : F)) hw
    change t * (w : F) = 0 at h
    exact Subtype.ext ((mul_eq_zero.mp h).resolve_left w846707)
  have hrn := LinearMap.finrank_range_add_finrank_ker (w564637 B s t)
  rw [w441061, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at hrn
  apply Submodule.eq_of_le_of_finrank_eq hle
  have w753805 : (Module.finrank k (LinearMap.range (w564637 B s t)) : ℤ) +
      Module.finrank k (w169090 k (B - A)) = Module.finrank k (w169090 k B) + Module.finrank k (w169090 k B) := by
    exact_mod_cast hrn
  have h : (Module.finrank k (LinearMap.range (w564637 B s t)) : ℤ) =
      Module.finrank k (w169090 k (A + B)) := by omega
  exact_mod_cast h

theorem w623022 : w963365 := by
  intro hP _ hL hN hI hF hM _ k F _ _ _ _ A B s t hs ht hs0 w846707 hst w795580 f hf
  rw [← w143820 hP hL hN hI hF hM hs ht hs0 w846707 hst w795580] at hf
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩

end w439130.w902588
