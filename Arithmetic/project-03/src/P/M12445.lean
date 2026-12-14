module
public import P.M13499
public import P.M47451
public import P.M70769

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795.w200862

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {f : w962455 s.σ.g → X.K} {b : w201712 s X.F}
  (h : C.w200862 f b) (sc : w852238 s.σ.g → X.F) (η : s.w114624)
include h

theorem w427319 {q : w483981 (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) : b.v455516 q = v370472.w252216 C.a q := by
  rw [w201712.w427319 h.w380616.branch hq, h.value]

private theorem w925649 :
    w309741 (C.w940468 (s.w702092 η)) (C.w225255 (s.w702092 η)) (b.w399135 (s.w702092 η)) := by
  rw [h.w399135]
  exact (C.w400542 _).w342427

theorem w342427 : w309741 (C.w940468 (s.w702092 η)) (C.w225255 (s.w702092 η)) (b.v761929 sc η).G :=
  h.w925649 η

theorem w796171 : (b.v761929 sc η).w169095 s.σ.w095456 (s.w044206 η) :=
  w201712.w322866 h.w380616.branch sc η

theorem v137001 : (b.v761929 sc η).D ≠ 0 := by
  intro h0
  have h1 := h.w380616.nonzero η
  change b.denom η = 0 at h0
  rw [w974128, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

private theorem w134487 : aeval (C.w940468 (s.w702092 η)) (b.w393044 η) = C.w384502 η := by
  rcases η with c | v
  · simp [w201712.w393044, w201712.w774887, w201712.w418377, w201712.v903378, w433795.w384502,
      w119141.w702092]
  · rw [w201712.w695494 h.w380616.branch, h.poly, h.value]
    rfl

theorem w201723 : (b.v761929 sc η).v724479 (C.w940468 (s.w702092 η)) = C.w384502 η :=
  h.w134487 η

private theorem w496451 :
    aevalAeval (C.w940468 (s.w702092 η)) (C.w225255 (s.w702092 η)) (b.w611455 η) = C.w906116 η := by
  rcases η with c | v
  · simp only [w201712.w611455, map_pow, w433795.w906116, w433795.v969489, w119141.w702092, Sum.elim_inl,
      id, h.w399135]
  · rw [w201712.w453918, w201712.w844330 h.w380616.branch, h.value,
      h.w134487]
    rfl

theorem w164313 (c : w852238 s.σ.g) :
    (b.v761929 sc η).v080867 (C.w940468 (s.w702092 η)) (C.w225255 (s.w702092 η)) c = sc c • C.w116414 f η c := by
  rcases c with i | _ | _
  · have hx := h.w925649 η
    have hG : aevalAeval (C.w940468 (s.w702092 η)) (C.w225255 (s.w702092 η))
        (derivative (b.w399135 (s.w702092 η))) ≠ 0 := by
      have hm := C.w988359 (.inl (s.w702092 η))
      simp only [w433795.w906116, w433795.v969489] at hm
      rw [h.w399135]
      exact ne_zero_pow (by have := v088177.w234588 s.σ; omega) hm
    have hnum := h.w136368 (s.w702092 η) i
    simp only [w433795.v969489, ← h.w399135] at hnum
    have key := h.w380616.w615707 (sc := sc) hx hG (w093574 X.F X.x) i hnum
    rw [h.w134487, h.w496451] at key
    obtain ⟨-, hinv⟩ := C.w933641 η
    have hw : (w093574 X.F (C.w384502 η) X.x * w093574 X.F X.x (C.w384502 η)) ^ i.1.1 = 1 := by
      rw [hinv, one_pow]
    simp only [w433795.w116414, Frame.triv, w433795.v761929, LinearMap.mulRight_apply, Algebra.smul_def]
    linear_combination
      (-(b.v761929 sc η).v080867 (C.w940468 (s.w702092 η)) (C.w225255 (s.w702092 η)) (.inl i)) * hw +
        w093574 X.F (C.w384502 η) X.x ^ i.1.1 * key
  · rw [w201712.w427281, Algebra.smul_def]
    rfl
  · rw [w201712.w203847, h.w496451, Algebra.smul_def]
    rfl

end w433795.w200862

end w439130.w250134
