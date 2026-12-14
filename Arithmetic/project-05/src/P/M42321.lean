module
public import P.M08075

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem w310208 {σ : Type} [Fintype σ] {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous δ) (c : F) (v : σ → F) : eval (c • v) p = c ^ δ * eval v p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 := hp (mem_support_iff.mp hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hw : Finsupp.weight 1 d = ∑ i ∈ d.support, d i := by simp [Finsupp.weight_apply, Finsupp.sum]
  rw [← w795580, hw]
  ring

private theorem w727200 {u v : Fin 2 → F} (hu : u ≠ 0) (h : v095923 u v = 0) :
    ∃ c : F, v = c • u := by
  unfold v095923 at h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> simp [h0, h1])
    have w961853 : v 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i <;> simp [w961853, h0, h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · show v 1 = v 0 / u 0 * u 1
      field_simp
      linear_combination h

namespace w247009

variable (f : w247009 F δ)

private theorem v229450 (c : F) (x : Fin 2 → F) : f.lift (c • x) = c ^ δ • f.lift x := by
  funext e
  simp [lift, w310208 (f.homogeneous e)]

private theorem w062423 {x : Fin 2 → F} (hx : x ≠ 0) : f.lift x ≠ 0 := by
  intro h
  apply hx
  have hz := f.coprime (fun i => algebraMap F (AlgebraicClosure F) (x i)) fun e => by
    have he := congrFun h e
    simp only [lift, Pi.zero_apply] at he
    have hc := eval₂_comp_left (algebraMap F (AlgebraicClosure F)) (RingHom.id F) x (f.form e)
    rw [RingHom.comp_id] at hc
    rw [aeval_eq_eval₂Hom, coe_eval₂Hom]
    calc _ = algebraMap F (AlgebraicClosure F) (eval x (f.form e)) := hc.symm
      _ = 0 := by rw [he, map_zero]
  funext i
  have := congrFun hz i
  simpa using this

private theorem w727028 {u v : Fin 2 → F} (hu : u ≠ 0) (h : v095923 u v = 0) :
    v095923 (f.lift u) (f.lift v) = 0 := by
  obtain ⟨c, rfl⟩ := w727200 hu h
  rw [v229450]
  simp only [v095923, Pi.smul_apply, smul_eq_mul]
  ring

private theorem w338563 {x : Fin 2 → F} (hx : x ≠ 0) (n : ℕ) : f.lift^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact f.w062423 ih

end w247009

theorem w989331 : w676904 := by
  intro F _ δ f x ⟨hx, i, j, hij, h⟩
  refine ⟨f.w062423 hx, i, j, hij, ?_⟩
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
    Function.iterate_succ_apply']
  exact f.w727028 (f.w338563 hx i) h

end w439130.w165611
