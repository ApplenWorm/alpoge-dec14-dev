module
public import P.M88496
import P.M00066
import P.M23640

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : w767388 G) (hs : s.w841495 b) (h : C.v452669 J b)
include hG hs h

omit hs h in
private theorem w869315 {x n k : ℕ} (hn : n ≤ 10 ^ 9) (hk : 1 ≤ k) (hx : x ≤ G^[n] b) :
    x ≤ w126701^[k] G b :=
  hG.w775925 (k := 1) (hG.w033403 hn hx) hk

omit hs in
private theorem w011142 {c : s.σ.Γ} {w : X.K} {i : ℕ} (hw : C.w788913 J c (G^[i] b) w) (c' : s.σ.Γ) :
    C.w788913 J c' (G^[i + 11] b) w :=
  w698571.trans hG hw ((h.w940468 c' c).mono (hG.v558824 i le_rfl)) ((h.w225255 c' c).mono (hG.v558824 i le_rfl))

omit hs in
private theorem w825418 (c c' : s.σ.Γ) : C.w788913 J c (G^[14] b) (C.v969489 c') :=
  w698571.v390548 hG (i := 4) ((h.w940468 c c').mono (hG.v558824 4 le_rfl))
    ((h.w225255 c c').mono (hG.v558824 4 le_rfl)) ((w438057 X.F J).v185148.w264976 hG (i := 0) (h.w399135 c'))

omit hs in
theorem v452669.v969489 (c c' : s.σ.Γ) : C.w788913 J c (w126701 G b) (C.v969489 c') :=
  (w825418 hG h c c').mono (w869315 hG (k := 1) (by norm_num) le_rfl le_rfl)

omit hs in
private theorem w149249 (c : s.σ.Γ) (η : s.w114624) : C.w788913 J c (G^[7] b) (C.w384502 η) := by
  rcases η with c' | v
  · exact (h.w940468 c c').mono (hG.v558824 7 le_rfl)
  · have hπ : C.w788913 J c (G^[5] b) (aeval (C.w940468 s.σ.w827718) C.π) :=
      w698571.aeval hG (i := 0) (h.w940468 c _) h.poly
    have ha : (w438057 X.F J).size (C.a v.1.2.1) ≤ G^[5] b := hG.v558824 5 (h.value _)
    have hd : (w438057 X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[6] b :=
      hG.up ((w438057 X.F J).v796781 hG (i := 0) (h.value _) (h.value _)) (by omega)
    exact w698571.v964276 hG (w698571.v121055 hG hπ (w698571.const ha)) (w698571.const hd)

private theorem w735790 (c : s.σ.Γ) (η : s.w114624) : C.w788913 J c (G^[15] b) (C.w906116 η) := by
  rcases η with c' | v
  · exact w698571.pow hG (w825418 hG h c c') (hG.up (hs.model.w292778 hG (i := 0)) (by omega))
  · have hr : ∀ q, (w438057 X.F J).size (v370472.w252216 C.a q) ≤ G^[2] b := fun q => by
      unfold v370472.w252216
      exact (w119515 _ _).trans (hG.v707039 ((w438057 X.F J).v796781 hG (i := 0) (h.value _) (h.value _))
        ((w438057 X.F J).v796781 hG (i := 0) (h.value _) (h.value _)))
    have hp := (w438057 X.F J).w382097 hG (hG.up (hG.w623132 (i := 0) hs.branch.values) (by omega)) hr v
    exact (w698571.aeval hG (i := 7) (w149249 hG h c (.inr v)) hp).mono (hG.up le_rfl (by omega))

private theorem w804764 (c : s.σ.Γ) (η : s.w114624) {k : ℕ} (hk : k ≤ G^[5] b) {t : X.K}
    (ht : X.w854440 J e (la s.σ.w827718) k (G^[5] b) t) : C.w788913 J c (G^[55] b) ((C.v761929 η).triv k t) := by
  have hE : (w438057 X.F J).w284285.size (C.G s.σ.w827718) ≤ G^[15] b := hG.v558824 15 (h.w399135 _)
  have hr := (C.w400542 s.σ.w827718).w342427.w386898 hG hE (w093574 X.F X.x)
    ((w149249 hG h s.σ.w827718 η).mono (hG.up le_rfl (by omega)))
  have hk' : k ≤ G^[41] b := hG.up hk (by omega)
  have hM : C.w788913 J s.σ.w827718 (G^[41] b) (C.w906116 η) :=
    (w735790 hG hs h s.σ.w827718 η).mono (hG.up le_rfl (by omega))
  have hw := w698571.mul hG (i := 43)
    (w698571.mul hG (i := 42) (ht.small.mono (hG.up le_rfl (by omega))) (w698571.pow hG hM hk'))
    ((w698571.pow hG (w698571.v308409 hr) hk').mono (hG.up le_rfl (by omega)))
  have heq : (C.v761929 η).triv k t = t / w093574 X.F X.x (C.w940468 s.σ.w827718) ^ k * C.w906116 η ^ k *
      (w093574 X.F X.x (C.w384502 η) / w093574 X.F X.x (C.w940468 s.σ.w827718))⁻¹ ^ k := by
    obtain ⟨h1, h2⟩ := C.w933641 η
    have h0 := (C.w400542 s.σ.w827718).v915263.2.2
    have hq := right_ne_zero_of_mul_eq_one h2
    have hT := eq_inv_of_mul_eq_one_left h2
    simp only [Frame.w898769, w433795.v761929]
    rw [hT]
    field_simp
    ring
  rw [heq]
  exact w011142 hG h (i := 44) hw c

theorem v452669.triv (c : s.σ.Γ) (η : s.w114624) {k : ℕ} (hk : k ≤ b) {t : X.K}
    (ht : X.w854440 J e (la s.σ.w827718) k b t) : C.w788913 J c (w126701^[3] G b) ((C.v761929 η).triv k t) :=
  (w804764 hG hs h c η (hG.v558824 5 hk) (ht.mono (hG.v558824 5 le_rfl))).mono
    (w869315 hG (k := 3) (by norm_num) (by norm_num) le_rfl)

theorem v452669.w116414 (c : s.σ.Γ) (η : s.w114624) {f : w962455 s.σ.g → X.K}
    (hf : ∀ a, X.w854440 J e (la s.σ.w827718) a.1.1 b (f a)) (a : w852238 s.σ.g) :
    C.w788913 J c (w126701^[4] G b) (C.w116414 f η a) := by
  refine w698571.mono ?_ (w869315 hG (n := 55) (k := 4) (by norm_num) (by norm_num) le_rfl)
  rcases a with a | _ | _
  · exact w804764 hG hs h c η (w112956 hG (i := 0) hs.model.w236986 a.1) ((hf a).mono (hG.v558824 5 le_rfl))
  · exact (h.w225255 c _).mono (hG.v558824 55 le_rfl)
  · exact (w735790 hG hs h c η).mono (hG.up le_rfl (by omega))

end w433795

end w439130.w250134
