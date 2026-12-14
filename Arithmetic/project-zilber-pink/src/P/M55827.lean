import P.M87029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091.v747052
open Matrix Module w581521.L w581521.w063846

theorem w539688 : w145489 := by
  intro w485162 m0 k w265582 w095186 sp hx pc w779923 w088828 rc D D' C C' σ α y y' y'' u v h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  obtain ⟨a, a', -, w144888, -⟩ := C.wf _ _ _ _ m
  obtain ⟨b, b', -⟩ := C'.wf _ _ _ _ m'
  have ho := fun x => w088828 D' (w964141 C') σ _ _ v x (pc D' D' C' C') m'
  obtain ⟨β, w168457, -, li, w032096, z, r⟩ := v537254 (T := w964141 C) (T' := w964141 C') m0 w095186 hx w779923 (pc D D' C C') h m m' c c' t fun x p =>
    (ho _ (w690136 h.1 ((c' x).1 p y a))).imp fun _ => And.right
  obtain ⟨v', w, -⟩ := (m0 D' (w964141 C') σ _ _ v m').1
  have d := ((w485162 D U y).2 (t y a).1).2.1
  have im : ∀ (γ : w892880 D'.n D.n ℚ), ∀ x ∈ D.X, w343542 γ *ᵥ x ∈ w398963 (U.map γ.mulVecLin) := fun γ x p => by
    rw [w211200]; exact ⟨x, (t x p).2.1, rfl⟩
  have c1 : v743419 v (U.map α.mulVecLin) (U.map β.mulVecLin) := w150641 w.c (by
    rintro _ ⟨x, p, rfl⟩
    rw [mulVecLin_apply, ← w016542, mulVec_mulVec, (w394899 w144888 w.c).1 li, ← mulVec_mulVec]
    exact w100415 (fun z q => Submodule.mem_map_of_mem q) ((w304861 w144888).1 w032096 _ (w690374.2 p)))
  let W := LinearMap.ker (toBilin' (w825663 D'.L ℝ) y'')
  have c2 := (w265582 D' v v' w).2.1 (D'.w481399 (U.map α.mulVecLin)) ((W.restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℝ).compLeft _)) fun x p => by
    have q : w776185 D' (w343542 α *ᵥ y) x := w796401.1 (w663332 p) _ (im α y a)
    obtain ⟨x', -, l⟩ := ho x q
    have := rc D' C' σ (w343542 α *ᵥ y) _ v x x' m' q l
    rw [((sp D').2 _ b).2.2 _ (w056064 h.1 d) _ (im α y a) _ (w663332 p), Complex.ofReal_zero, mul_zero, map_zero] at this
    exact ⟨x', (toBilin'_apply' _ _ _).trans (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left
      Complex.I_ne_zero)), l⟩
  have w915672 : w398963 (D'.w481399 (U.map β.mulVecLin)) ≤ W := w934931.2 fun x p => by
    have := (w304861 w.c).1 c2 _ ((w304861 w.symm.c).1 (k D' v v' w _ _ c1).2.2.2.1 _ (w690374.2 p))
    rwa [w.w136914, w690374] at this
  have zc : y'' - w343542 β *ᵥ y' ∈ w398963 (D'.w481399 (U.map β.mulVecLin)) := w796401.2 fun x p => by
    rw [w605519, neg_eq_zero]
    exact w922871 (W := ⊥) (by rintro _ ⟨x, p, rfl⟩; exact z x p) x p
  have e : y'' = w343542 β *ᵥ y' := sub_eq_zero.1 (((sp D').2 _ b').2.1 _ (by
    have := w567354 (L := D'.L) (y'' - w343542 β *ᵥ y')
    rwa [w550753, sub_mulVec, w796401.1 zc _ (im β y' a'), sub_zero] at this) (by
    rw [v027078, sub_dotProduct, ← toBilin'_apply', w915672 zc]
    exact (sub_eq_zero.2 (((sp D').2 _ b).2.2 _ (w056064 w168457 d) _ (im β y' a') _ zc).symm).ge))
  exact ⟨β, (r e).1, li, e⟩

end w581521.w234091.v747052
