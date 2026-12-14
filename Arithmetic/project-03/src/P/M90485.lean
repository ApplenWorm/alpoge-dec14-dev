module
public import P.M88496
public import P.M55350
public import P.M55146

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem w941847 (c : s.σ.Γ) : w829881 s.σ.w095456 (C.G c) := by
  have e : (C.G c).natDegree = s.σ.w095456 := (C.w400542 c).v416253 s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.w400542 c).w342427.monic.coeff_natDegree

variable (hG : w767388 G) (hs : s.w841495 b) (h : C.v452669 J b)
include hG hs h

omit hs in
private theorem v452669.w220750 (η : s.w114624) :
    ∃ L : w390194 Empty X.F, L.w841495 (w438057 X.F J) (G^[2] b) ∧ L.w169095 s.σ.w095456 (s.w044206 η) ∧
      w309741 (C.w940468 (s.w702092 η)) (C.w225255 (s.w702092 η)) L.G ∧
      (C.v761929 η).T = L.v724479 (C.w940468 (s.w702092 η)) := by
  rcases η with c | v
  · refine ⟨⟨C.G c, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩, ⟨hG.v558824 2 (h.w399135 c),
      (w438057 X.F J).w610292 hG (i := 1), (w438057 X.F J).v827238 hG, (w438057 X.F J).v207317 hG,
      (w438057 X.F J).v207317 hG, (w438057 X.F J).v185148.v207317 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨w941847 c, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩, (C.w400542 c).w342427, ?_⟩
    simp [w390194.v724479, w390194.w393044, w433795.v761929, w433795.w384502, w119141.w702092]
  · have w713276 : C.a v.1.2.2 - C.a v.1.2.1 ≠ 0 := sub_ne_zero.2 (C.injective.ne (Ne.symm v.2.1))
    have w573381 : ∀ a, (w438057 X.F J).size (C.a a) ≤ G^[0] b := h.value
    have hr : (w438057 X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[1] b :=
      (w438057 X.F J).v796781 hG (w573381 _) (w573381 _)
    refine ⟨⟨C.G s.σ.w827718, C.π, C.a v.1.2.1, C.a v.1.2.2 - C.a v.1.2.1, (C.a v.1.2.2 - C.a v.1.2.1)⁻¹, 1,
      Empty.elim, Empty.elim⟩, ⟨hG.v558824 2 (h.w399135 _), hG.v558824 2 h.poly, hG.v558824 2 (h.value _),
      hG.up hr (by norm_num), ?_, (w438057 X.F J).v185148.v207317 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨w941847 _, C.monic, mul_inv_cancel₀ w713276⟩, (C.w400542 _).w342427, ?_⟩
    · show (w438057 X.F J).size (C.a v.1.2.2 - C.a v.1.2.1)⁻¹ ≤ _
      rw [w190876]
      exact hG.up hr (by norm_num)
    · simp [w390194.v724479, w390194.w393044, w433795.v761929, w433795.w384502, w119141.w702092,
        div_eq_inv_mul]

omit hs in
theorem v452669.w845760 (η : s.w114624) {u : X.K} (hu : C.w788913 J (s.w702092 η) b u)
    (hreg : (C.v761929 η).v024771 u) : (w438057 X.F J).v185148.size ((C.v761929 η).w021049 u) ≤ w126701 G b := by
  obtain ⟨L, hL, w800729, hxy, hT⟩ := v452669.w220750 hG h η
  have hn : 0 < s.σ.w095456 := by
    have := s.σ.two_le
    unfold v088177.w095456
    omega
  have hm : 0 < s.w044206 η := by cases η <;> simp [w119141.w044206, s.β.d_pos]
  exact hG.w033403 (n := 2 + 120) (by norm_num)
    (w390194.w841495.w845760 hG hL hn hm w800729 hxy hT (w698571.mono hu (hG.v558824 2 le_rfl)) hreg)

omit hs in
theorem v452669.w244011 (η : s.w114624) {κ : Type} [Fintype κ] (hκ : Nat.card κ ≤ b) {u : κ → X.K}
    (hu : ∀ a, C.w788913 J (s.w702092 η) b (u a)) (hreg : ∀ a, (C.v761929 η).v024771 (u a)) {γ : κ → ℕ}
    (hγ : ∀ a, γ a ≤ b) : (w438057 X.F J).v185148.size ((C.v761929 η).w021049 (∏ a, u a ^ γ a)) ≤ w126701^[2] G b := by
  have hH := hG.w812168 1
  have hu1 : ∀ a, C.w788913 J (s.w702092 η) ((w126701^[1] G)^[1] b) (u a ^ γ a) :=
    fun a => w698571.pow hH (i := 0) (hu a) (hγ a)
  have hp : C.w788913 J (s.w702092 η) ((w126701^[1] G)^[2] b) (∏ a, u a ^ γ a) :=
    w698571.v227210 hH (i := 1) (hH.w877672 (hH.v558824 1 hκ)) fun a _ => hu1 a
  have w537471 : (C.v761929 η).v024771 (∏ a, u a ^ γ a) := IsIntegral.prod _ fun a _ => (hreg a).pow _
  exact hG.w219179 (k := 1) (n := 3) (by norm_num) (hG.w970934 (k := 1) (l := 1) (i := 2) le_rfl
    (v452669.w845760 hG (h.mono (hH.v558824 2 le_rfl)) η hp w537471))

theorem v452669.w920124 (η : s.w114624) {u : X.K} (hu : C.w788913 J (s.w702092 η) b u)
    (hreg : (C.v761929 η).v024771 u) : (w438057 X.F J).w284285.size ((C.v761929 η).v167555 u) ≤ w126701^[2] G b := by
  have hH := hG.w812168 1
  have w795580 : (C.v761929 η).v838020 = s.σ.w095456 * s.w044206 η := C.w821959 η
  have hD : (C.v761929 η).v838020 ≤ (w126701^[1] G)^[4] b := by
    rw [w795580]
    exact hH.v904578 (hs.model.w292778 hH (i := 0)) (hH.up (hs.w365779 hH (i := 0) η) (by norm_num))
  have w592256 : ∀ j < (C.v761929 η).v838020,
      (w438057 X.F J).v185148.size ((C.v761929 η).w021049 (u ^ (j + 1))) ≤ (w126701^[1] G)^[6] b := by
    intro j hj
    have hp : C.w788913 J (s.w702092 η) ((w126701^[1] G)^[5] b) (u ^ (j + 1)) :=
      w698571.pow hH (i := 4) (w698571.mono hu (hH.v558824 4 le_rfl)) (le_trans (by omega) hD)
    exact hG.w970934 (k := 1) (l := 1) (i := 5) le_rfl
      (v452669.w845760 hG (h.mono (hH.v558824 5 le_rfl)) η hp (hreg.pow _))
  exact hG.w219179 (k := 1) (n := 7) (by norm_num) (hG.w970934 (k := 1) (l := 1) (i := 6) le_rfl
    (Frame.v024771.w920124 hG hreg (hD.trans (hH.up le_rfl (by norm_num))) w592256))

end w433795

end w439130.w250134
