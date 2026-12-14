import P.M48895
import P.M19995
import P.M72915
import P.M36124
import P.M80292

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k : Type} [Field k] [Algebra k ℂ] {N : ℕ}

omit [Algebra k ℂ] in
theorem w494234 {K : Type} [Field K] [Algebra k K] {ι : Type} (t : Finset ι) (c : ι → K)
    (w : ι → w849910 k K) (y : K) :
    w063778 (∑ i ∈ t, c i • w i) y = ∑ i ∈ t, c i * w063778 (w i) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w063778]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [w063778, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring

theorem w794514 (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [MvPolynomial.eval_map, aeval_def]

end w439130.w772194.v795747.w337283

namespace w439130.w772194.v795747

open w337283

theorem w742397 : w892794 := by
  intro w686387 _ w600426 w875129 k K _ _ _ _ Y₀ Y n s d g hK hg w463900
  have : CharZero k := (algebraMap k ℂ).charZero
  choose w387345 b₀ hb₀ hloc using fun b => w096905.local w463900 b
  have hS : w192698 Y₀ Y g d n b₀ := ⟨hK, hg, w387345, hb₀, hloc⟩
  obtain ⟨D⟩ := w848259 hS w600426 w875129
  obtain ⟨C₀, G, hG, w860779, hC₀⟩ := w150376 Y hK w387345
  have w557215 : ∀ y ∈ C₀.w715738, y ≠ 0 ∧ ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ),
      F.IsHomogeneous e → aeval Y.x F = 0 → aeval y F = 0 := fun y hy => (hC₀ y).1 hy
  have w491010 : ∀ i l, ∃ A : Fin D.S → MvPolynomial (Fin (Y.M + 1)) ℂ, ∀ y ∈ C₀.w715738,
      MvPolynomial.eval y (∑ j, map (algebraMap k ℂ) (D.σ i j) *
        pderiv j (map (algebraMap k ℂ) (D.B l))) =
      MvPolynomial.eval y (∑ l', A l' * map (algebraMap k ℂ) (D.B l')) := by
    intro i l
    obtain ⟨A, hA, hAx⟩ := D.w990904 i l
    refine ⟨fun l' => map (algebraMap k ℂ) (A l'), fun y hy => ?_⟩
    have hH : (∑ j, D.σ i j * pderiv j (D.B l) - ∑ l', A l' * D.B l').IsHomogeneous
        (D.e + D.eB - 1) := by
      have h1 := D.w473216
      have h2 := D.w076502
      refine IsHomogeneous.sub ?_ ?_
      · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        have := (D.w051546 i j).mul ((D.w871772 l).pderiv (i := j))
        convert this using 1
        omega
      · refine IsHomogeneous.sum _ _ _ fun l' _ => ?_
        have := (hA l').mul (D.w871772 l')
        convert this using 1
        omega
    have := (w557215 y hy).2 _ _ hH (by rw [map_sub, hAx, sub_self])
    rw [map_sub, sub_eq_zero] at this
    have e1 : (∑ j, map (algebraMap k ℂ) (D.σ i j) * pderiv j (map (algebraMap k ℂ) (D.B l))) =
        map (algebraMap k ℂ) (∑ j, D.σ i j * pderiv j (D.B l)) := by
      simp only [map_sum, map_mul, pderiv_map]
    have e2 : (∑ l', map (algebraMap k ℂ) (A l') * map (algebraMap k ℂ) (D.B l')) =
        map (algebraMap k ℂ) (∑ l', A l' * D.B l') := by
      simp only [map_sum, map_mul]
    rw [e1, e2, w794514, w794514]
    exact this
  let C : Pair (Y.M + 1) n :=
    { toCone := C₀, R := D.R, P := D.P, s := D.S, e := D.e, k := D.kf
      field := fun i l => map (algebraMap k ℂ) (D.σ i l)
      value := fun i a => map (algebraMap k ℂ) (D.θ i a)
      euler := fun a => map (algebraMap k ℂ) (D.u a)
      w512112 := fun l => map (algebraMap k ℂ) (D.B l)
      degrees := ⟨fun i l => (D.w051546 i l).map _, fun i a => (D.w871159 i a).map _,
        fun a => (D.w033337 a).map _⟩
      w990904 := w491010
      fibre := w596624 w686387 hS D C₀ G hG w860779 hC₀ }
  refine ⟨C, fun a => (D.ω a).comp (LinearMap.inl K _ _), fun a => D.ω a (0, 1),
    ⟨hC₀, D.σ, D.θ, D.u, fun i l => rfl, fun i a => rfl, fun a => ⟨rfl, (D.w197113 a).symm⟩, ?_⟩,
    w067511 hS D, ?_⟩
  · intro E
    obtain ⟨c, hc⟩ := w515369 hS D E
    refine ⟨c, fun l => ?_, fun a => ?_⟩
    · have := congrArg (fun w : w849910 k K => w063778 w (Y.x l)) hc
      simp only [w494234] at this
      simp only [D.w157659]
      rw [this]
      simp [w063778]
    · rw [show ((D.ω a).comp (LinearMap.inl K _ _)) E = D.ω a (E, 0) from rfl, ← hc, map_sum]
      simp only [D.w132438, map_smul, smul_eq_mul]
      rfl
  · rintro y ⟨hy, hB⟩
    exact w034741 hS D y (w557215 y hy).2 (w557215 y hy).1 hB

end w439130.w772194.v795747
