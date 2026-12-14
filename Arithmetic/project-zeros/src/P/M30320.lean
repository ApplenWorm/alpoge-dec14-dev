module

public import P.M68071
public import P.M28661
public import P.M04735
public import P.M62551
public import P.M80661
public import P.M81169
public import P.M59184
public import P.M89781
public import P.M73837
public import P.M74183
public import P.M10674
public import P.M65838
public import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560

variable (A : v746865) {Γ Θ G : Type} [Fintype Γ] [Fintype Θ] [Fintype G] [AddCommGroup G]

theorem w037057 {B' : w131897 → Γ} {Z : w131897 → Θ} {D : w131897 → G}
    (hU : w369767 fun ω => (B' ω, Z ω, D ω)) (ι : Γ → G) {a a₂ : A.M.F} (ha : a.v463997 = 0)
    (w741467 : v050344 (v908891 B' Z) a) (ha₂ : a₂.v463997 = 0)
    (w238949 : v050344 (v908891 (fun ω => D ω + ι (B' ω)) Z) a₂) {e o : ℝ}
    (hd : dist (a ⊞₂ w851296 A.tow058570 D) (a₂ ⊞₂ w851296 A.tow058570 D) ≤ e)
    (hip : w530770 a (w851296 A.tow058570 B') ≤ o) :
    dist (a ⊞₂ w851296 A.tow058570 B')
        (w831599 Z (a₂ ⊞₂ w851296 A.tow058570 (fun ω => D ω + ι (B' ω))) ⊞₂ w851296 A.tow058570 B') ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (w831599 Z (a ⊞₂ w851296 A.tow058570 B'))
        (w831599 Z (a₂ ⊞₂ w851296 A.tow058570 (fun ω => D ω + ι (B' ω)))) ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (a ⊞₂ w851296 A.tow058570 B') (w831599 Z (a ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 B') ≤
        2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B'))) := by
  classical
  set w643057 : w131897 → G := fun ω => D ω + ι (B' ω) with w347809
  have w721042 : w369767 (v908891 (v908891 B' Z) D) := w523873 hU (Equiv.prodAssoc Γ Θ G).symm
  let e2 : Γ × Θ × G ≃ Γ × G × Θ :=
    { toFun := fun q => (q.1, q.2.2 + ι q.1, q.2.1)
      invFun := fun q => (q.1, q.2.2, q.2.1 - ι q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have w315701 : w369767 (v908891 B' (v908891 w643057 Z)) := w523873 hU e2
  have hI1 : Indep (v908891 B' Z) D := (w250976.1 w721042).2.2
  have hI2 : Indep B' (v908891 w643057 Z) := (w250976.1 w315701).2.2
  have w922958 : Indep B' Z := hI2.mono (w656511 _) (w240671 _ _)
  have w195051 : Indep B' w643057 := hI2.mono (w656511 _) (w918754 _ _)
  have w281264 : Indep B' D := hI1.mono (w918754 _ _) (w656511 _)
  have w493937 : Loc B' := w922958.1
  have w114902 : Loc D := w281264.2.1
  have w318307 : Loc w643057 := w195051.2.1
  have w028813 : w369767 (v908891 B' D) :=
    w250976.2 ⟨w812984 (w250976.1 w721042).1, (w250976.1 w721042).2.1, w281264⟩
  have w406111 : Loc (v908891 B' D) := w028813.1
  have hf1 : w704569 (v908891 B' D) (v908891 w643057 B') := by
    intro ω ω' h
    simp only [w347809, v908891, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact ⟨h2, add_right_cancel h1⟩
  have hf2 : w704569 (v908891 w643057 B') (v908891 B' D) := by
    intro ω ω' h
    simp only [w347809, v908891, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1, h2], h1⟩
  have w523663 : w521195 (w851296 A.tow058570 B') := w386961 w493937
  have w354734 : w521195 (w851296 A.tow058570 D) := w386961 w114902
  have w570428 : w521195 (w851296 A.tow058570 w643057) := w386961 w318307
  have w953869 : v050344 B' (w851296 A.tow058570 B') := w866599 w493937
  have w900527 : v050344 D (w851296 A.tow058570 D) := w866599 w114902
  have f2 : v050344 w643057 (w851296 A.tow058570 w643057) := w866599 w318307
  have w787838 : v050344 (v908891 B' Z) (w851296 A.tow058570 B') := w953869.mono (w918754 _ _)
  have w230191 : v050344 (v908891 w643057 Z) (w851296 A.tow058570 w643057) := f2.mono (w918754 _ _)
  have w173738 : w521195 a := w518011 ha
  have w767172 : w521195 a₂ := w518011 ha₂
  have w733626 : w521195 (a ⊞₂ w851296 A.tow058570 B') := w518011 (by rw [w560912.w115079, ha, w523663.v463997, add_zero])
  have w388309 : w521195 (a₂ ⊞₂ w851296 A.tow058570 w643057) := w518011 (by rw [w560912.w115079, ha₂, w570428.v463997, add_zero])
  have fx : v050344 (v908891 B' Z) (a ⊞₂ w851296 A.tow058570 B') := w181844.w005887 w741467 w787838
  have w053938 : v050344 (v908891 w643057 Z) (a₂ ⊞₂ w851296 A.tow058570 w643057) := w181844.w005887 w238949 w230191
  have hu1 : (a ⊞₂ w851296 A.tow058570 D) ⊞₂ w851296 A.tow058570 B' =
      (a ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 D := by
    have := (w986775 hI1 w173738 w523663 w733626 w741467 w787838 w900527 (v887503.w918122 D)).2.2
    simpa only [w360789] using this
  obtain ⟨w608906, w996006⟩ := w878789 (W := A.tow058570) w281264
  have w951589 : w851296 A.tow058570 (v908891 B' D) = w851296 A.tow058570 w643057 ⊞₂ w851296 A.tow058570 B' := by
    rw [w715882 hf1 hf2]; exact (w878789 w195051.symm).1
  have w291978 : a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D) =
      (a₂ ⊞₂ w851296 A.tow058570 w643057) ⊞₂ w851296 A.tow058570 B' := by
    have := (w986775 hI2.symm w767172 w570428 w388309 w238949 w230191 (v887503.w918122 B') w953869).2.2
    rw [w951589]; simpa only [w360789, w305512] using this
  have w797454 : w530770 (a ⊞₂ w851296 A.tow058570 D) (w851296 A.tow058570 B') = w530770 a (w851296 A.tow058570 B') := by
    rw [w661912]; exact w368836.w627729 hI1.symm w354734 w900527 w741467 w787838
  have w772130 : w530770 (w851296 A.tow058570 B') a₂ = 0 := by
    have := w368836.w627729 hI2 w523663 w953869 (v887503.w918122 (v908891 w643057 Z)) w238949
    simpa only [w360789, w468558] using this
  have w742601 : 0 ≤ w225675 (w851296 A.tow058570 B') := dist_nonneg
  have hnB : w225675 (w851296 A.tow058570 B') = Real.sqrt (H B') := by
    rw [← w761826 (W := A.tow058570) w493937, Real.sqrt_sq w742601]
  have hnp : w225675 (w851296 A.tow058570 (v908891 B' D)) ^ 2 = H B' + H D := by
    rw [w608906, w909958, w761826 w493937, w761826 w114902, w996006]; ring
  have w615645 : w530770 (w851296 A.tow058570 D) (w851296 A.tow058570 (v908891 B' D)) = H D := by
    rw [w044525]; exact w040912 w406111 (w240671 _ _)
  have w526482 : w530770 (w851296 A.tow058570 B') (w851296 A.tow058570 (v908891 B' D)) = H B' := by
    rw [w044525]; exact w040912 w406111 (w918754 _ _)
  have hd' : dist (a₂ ⊞₂ w851296 A.tow058570 D) (a ⊞₂ w851296 A.tow058570 D) ≤ e := by rw [dist_comm]; exact hd
  have hlip : w530770 (w851296 A.tow058570 B') (a₂ ⊞₂ w851296 A.tow058570 D) ≤
      w530770 (w851296 A.tow058570 B') (a ⊞₂ w851296 A.tow058570 D) + Real.sqrt (H B') * e := by
    have h3 := (abs_le.1 (w366186 (w851296 A.tow058570 B') (a₂ ⊞₂ w851296 A.tow058570 D)
      (a ⊞₂ w851296 A.tow058570 D))).2
    have h4 := mul_le_mul_of_nonneg_left hd' w742601
    rw [hnB] at h3 h4
    linarith
  have hk : dist ((a₂ ⊞₂ w851296 A.tow058570 D) ⊞₂ w851296 A.tow058570 B')
      (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D)) ^ 2 ≤ 2 * o + 2 * e * Real.sqrt (H B') := by
    have e1 := v758105 ((a₂ ⊞₂ w851296 A.tow058570 D) ⊞₂ w851296 A.tow058570 B')
      (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D))
    have e2 := w909958 (a₂ ⊞₂ w851296 A.tow058570 D) (w851296 A.tow058570 B')
    have w694113 := w909958 a₂ (w851296 A.tow058570 D)
    have w033666 := w909958 a₂ (w851296 A.tow058570 (v908891 B' D))
    have w727708 := w761826 (W := A.tow058570) w114902
    have w586233 := w761826 (W := A.tow058570) w493937
    have w674330 := w828581 (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D)) (a₂ ⊞₂ w851296 A.tow058570 D) (w851296 A.tow058570 B')
    have w399631 := w828581 (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D)) a₂ (w851296 A.tow058570 D)
    have w514551 := w828581 (w851296 A.tow058570 D) a₂ (w851296 A.tow058570 (v908891 B' D))
    have w532452 := w828581 (w851296 A.tow058570 B') a₂ (w851296 A.tow058570 (v908891 B' D))
    have w760360 := w357961.w903466.w539883.w319931 a₂ (w851296 A.tow058570 (v908891 B' D))
    have c1 := w044525 ((a₂ ⊞₂ w851296 A.tow058570 D) ⊞₂ w851296 A.tow058570 B') (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D))
    have c2 := w044525 (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D)) a₂
    have w915672 := w044525 (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D)) (w851296 A.tow058570 D)
    have w905775 := w044525 (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D)) (w851296 A.tow058570 B')
    have w383179 := w044525 (a₂ ⊞₂ w851296 A.tow058570 D) (w851296 A.tow058570 B')
    have w550517 := w044525 (a ⊞₂ w851296 A.tow058570 D) (w851296 A.tow058570 B')
    have w548892 := w044525 a₂ (w851296 A.tow058570 D)
    nlinarith
  have w469865 : dist ((a₂ ⊞₂ w851296 A.tow058570 D) ⊞₂ w851296 A.tow058570 B')
      (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D)) ≤ Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hk)
  have w110546 : dist ((a ⊞₂ w851296 A.tow058570 D) ⊞₂ w851296 A.tow058570 B')
      ((a₂ ⊞₂ w851296 A.tow058570 D) ⊞₂ w851296 A.tow058570 B') ≤ e := by
    have := w933315 (a ⊞₂ w851296 A.tow058570 D) (w851296 A.tow058570 B') (a₂ ⊞₂ w851296 A.tow058570 D)
      (w851296 A.tow058570 B')
    rw [dist_self, add_zero] at this
    exact this.trans hd
  have huv : dist ((a ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 D)
      (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D)) ≤ e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [← hu1]; exact (dist_triangle _ _ _).trans (add_le_add w110546 w469865)
  have hP1 : w831599 (v908891 B' Z) ((a ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 D) =
      a ⊞₂ w851296 A.tow058570 B' := by
    rw [w661912, w106827 hI1.symm (w656511 _) w354734 w900527 fx, w181844.w845051 fx]
  have hP2 : w831599 (v908891 B' Z) (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D)) =
      w851296 A.tow058570 B' ⊞₂ w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057) := by
    rw [w291978, w661912, w680648 hI2 (w240671 _ _) w523663 w953869 w053938]
  have g1 : dist (a ⊞₂ w851296 A.tow058570 B')
      (w851296 A.tow058570 B' ⊞₂ w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := w181844.w207485 (v908891 B' Z) ((a ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 D)
      (a₂ ⊞₂ w851296 A.tow058570 (v908891 B' D))
    rw [hP1, hP2] at this
    exact this.trans huv
  have w146146 : w831599 Z (w851296 A.tow058570 B' ⊞₂ w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057)) =
      w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057) := by
    rw [w106827 w922958 (w656511 Z) w523663 w953869 (w181844.w348128 Z _),
      w181844.w845051 (w181844.w348128 Z _)]
  have g2 : dist (w831599 Z (a ⊞₂ w851296 A.tow058570 B')) (w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := w181844.w207485 Z (a ⊞₂ w851296 A.tow058570 B')
      (w851296 A.tow058570 B' ⊞₂ w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057))
    rw [w146146] at this
    exact this.trans g1
  rw [w661912 (w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057)) (w851296 A.tow058570 B')]
  refine ⟨g1, g2, ?_⟩
  have h5 : dist (w851296 A.tow058570 B' ⊞₂ w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057))
      (w831599 Z (a ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 B') ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [w661912 (w851296 A.tow058570 B')]
    have := w933315 (w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057)) (w851296 A.tow058570 B')
      (w831599 Z (a ⊞₂ w851296 A.tow058570 B')) (w851296 A.tow058570 B')
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact g2)
  have w911673 := dist_triangle (a ⊞₂ w851296 A.tow058570 B')
    (w851296 A.tow058570 B' ⊞₂ w831599 Z (a₂ ⊞₂ w851296 A.tow058570 w643057))
    (w831599 Z (a ⊞₂ w851296 A.tow058570 B') ⊞₂ w851296 A.tow058570 B')
  linarith

end w920300.v476208
