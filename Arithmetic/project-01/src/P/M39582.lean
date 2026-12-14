import P.M17918
import P.M15359
import P.M10635
import P.M56462
set_option autoImplicit false

namespace w675311.C
open MvPolynomial w341306 w675311.B w172155

theorem w467804 : w725441 → v100803 → w474518 → w885549 := by
  intro o ga sl
  obtain ⟨B, w010438, w236842⟩ := o.level
  obtain ⟨B', w187691, w097175, le⟩ := o.w464664 B w010438
  refine ⟨fun σ => B' σ + 1, Computable.succ.comp w187691, fun σ => ⟨Nat.succ_pos _, ?_⟩⟩
  intro N n d k R J _ _ _ _ _ _ G x y D w002935 ge fr w131407 w457948 gt e he
  have top := w236842 n (B' σ + 1) (((le n).trans (w097175 w131407)).trans (Nat.le_succ _)) k R y D (fun a h => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) gt fr.tb (Matrix.ext fr.dual)
  beta_reduce
  generalize B' σ + 1 = m at top ⊢
  obtain ⟨ρ, r1, ⟨ι₀, r2⟩, w080042⟩ := ga N n d k R J G x y D w002935 ge fr
  have on := w802443.on w002935.1 ge.1
  obtain ⟨l₀, w702372⟩ := Function.ne_iff.1 on.1
  have t0 : x l₀ ^ e * (x l₀ ^ (n + 1) * ρ ι₀) ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ w702372) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ w702372) r2))
  obtain ⟨S, hS⟩ := w515110 (f := fun g : {g // GT.v703907 D m g} => x l₀ ^ e * (x l₀ ^ (n + 1) * ρ ι₀) ^ m * g.1) (fun z => by
      have := v509967 (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w ⟨g, g', p, _, q⟩ =>
        q.trans (by rw [show g = 0 from (mul_eq_zero.1 (congrFun z ⟨g, p⟩)).resolve_left t0, zero_div])))) fr.dual
      exact mul_ne_zero t0 one_ne_zero (congrFun z ⟨1, fun O _ _ => ⟨1, isEmptyElim, by simp⟩⟩))
    (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w ⟨g, g', p, p', q⟩ => ⟨⟨g, p⟩, ⟨g', p'⟩, q.trans (mul_div_mul_left _ _ t0).symm⟩))) fr.dual
  have w456038 : ∀ i (u : Fin N × (Fin (N - (n + 1)) → J)) (O : ValuationSubring R) l, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) →
      (x u.1 ^ (n + 1) * ρ u.2) ^ m * (S i).1 / x l ^ (m * ((N - (n + 1)) * (d - 1))) ∈ O := fun i u O l w628036 n0 h => by
    have := mul_mem (pow_mem (pow_mem (h u.1) (n + 1)) m) ((w080042 m (S i).1).1 (fun O' q => by
      obtain ⟨a, v, w⟩ := (S i).2 O' q.1 q.2
      refine ⟨fun j => v j, fun j => (v j).2, ?_⟩
      rw [w, map_mul, map_pow]
      exact mul_le_mul' (O'.valuation_le_one a) le_rfl) O l u.2 w628036 n0 h)
    rwa [mul_left_comm, ← mul_pow, div_pow, mul_div_assoc', mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero _ n0), div_pow, ← pow_mul', mul_comm (ρ _), ← mul_div_assoc,
      mul_comm (S i).1] at this
  choose h h1 h2 using fun i (u : Fin N × (Fin (N - (n + 1)) → J)) => sl N n d k R J G x y D w002935 ge fr w457948 e (m * ((N - (n + 1)) * (d - 1)))
    ((x u.1 ^ (n + 1) * ρ u.2) ^ m * (S i).1) he (fun O l w628036 h => by
      by_cases n0 : x l = 0
      · obtain ⟨l', a, b⟩ := w979360.w641148 O on.1
        have := w456038 i u O l' w628036 a b
        generalize m * ((N - (n + 1)) * (d - 1)) = s at this ⊢
        rcases s with _ | s
        · rwa [pow_zero] at this ⊢
        · rw [n0, zero_pow s.succ_ne_zero, div_zero]
          exact zero_mem O
      · exact w456038 i u O l w628036 n0 h) u.1
  obtain ⟨p, w, q⟩ := v749107 (fun a => w979360.v113546 (D a) x) (fun j => on.2 _ (Ideal.subset_span ⟨j, rfl⟩)) w702372 (h := fun i => h i (l₀, ι₀)) (by
    simpa only [h2, mul_assoc] using hS)
  refine ⟨h, fun i u => ⟨h1 i u, fun u' κ z hz => ?_⟩, p, (l₀, ι₀), w, q⟩
  have w005041 : ∀ ι, (v015178 G ι κ).IsHomogeneous ((N - (n + 1)) * (d - 1)) := fun ι => w023005 fun i j => (w002935.1 (ι i)).pderiv
  obtain ⟨l, n0⟩ := Function.ne_iff.1 hz.1
  obtain ⟨s, t⟩ := (ge.1.2 (v569708 n m e G (h i) u u' κ) _ ((((isHomogeneous_X_pow _ _).mul (h1 i u)).mul ((w005041 _).pow _)).sub
    (((isHomogeneous_X_pow _ _).mul (h1 i u')).mul ((w005041 _).pow _)))).2 (by
      have := congrArg (· ^ m) (r1 u.2 u'.2 κ)
      simp only [v569708, map_sub, map_mul, map_pow, aeval_X, h2, mul_pow] at this ⊢
      linear_combination x u.1 ^ (e + m * (n + 1)) * x u'.1 ^ (e + m * (n + 1)) * (S i).1 * this) l
  have := (Ideal.span_le (I := RingHom.ker (eval z))).2 (Set.range_subset_iff.2 hz.2) t
  rw [RingHom.mem_ker, map_mul, map_pow, eval_X] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ n0)

end w675311.C
