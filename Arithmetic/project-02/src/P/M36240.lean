import P.M01964

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704 MvPolynomial
open scoped Classical

namespace w487480

variable {v : AbsoluteValue w687479 ℝ}

theorem v812981 (w573381 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → w687479) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w573381 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w949058 (w573381 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → w687479)
    (h : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w573381 _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def w767388 (v : AbsoluteValue w687479 ℝ) (f : Polynomial w687479) : Prop := ∀ n, v (f.coeff n) ≤ 1

theorem w739556 (w573381 : IsNonarchimedean v) {f g : Polynomial w687479} (hf : w767388 v f)
    (hg : w767388 v g) : w767388 v (f * g) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact v812981 w573381 _ _ zero_le_one fun x _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (hg _)).trans (hf _)

theorem w733462 : w767388 v 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

theorem w131182 (w573381 : IsNonarchimedean v) {x y : w687479} (hy : v y = 1)
    (hxy : v (x - y) = 1) : w767388 v (Lagrange.basisDivisor x y) := by
  intro n
  rw [Lagrange.basisDivisor, Polynomial.coeff_C_mul, map_mul, map_inv₀, hxy, inv_one, one_mul,
    Polynomial.coeff_sub, sub_eq_add_neg]
  refine (w573381 _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.coeff_X]
    split_ifs <;> simp
  · rw [map_neg_eq_map, Polynomial.coeff_C]
    split_ifs <;> simp [hy]

theorem w673166 (w573381 : IsNonarchimedean v) {s : ℕ} {b : Fin s → w687479} (hb : w061923 v b)
    (w : Fin s → w687479) (hw : ∀ i, v (w i) < 1) (n : ℕ) :
    v ((Lagrange.interpolate Finset.univ b w).coeff n) < 1 := by
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine w949058 w573381 _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  have w926297 : w767388 v (Lagrange.basis Finset.univ b i) := by
    unfold Lagrange.basis
    refine Finset.prod_induction _ (w767388 v) (fun _ _ => w739556 w573381) w733462 fun j hj => ?_
    exact w131182 w573381 (hb.1 j) (hb.2 i j (Finset.ne_of_mem_erase hj).symm)
  exact (mul_le_of_le_one_right (v.nonneg _) (w926297 n)).trans_lt (hw i)

end w487480

open w487480 in
theorem w487480 : w322660 := by
  intro L F _ _ _ P s r b u η v l hb hu hab hunit a i
  obtain ⟨w573381, t, ht, w013595⟩ := hab
  have w308160 : ∀ x : F, 0 ≤ l x := fun x => by
    exact l.1.nonneg x
  have hp0 : ((P.p l : ℕ) : w687479) ≠ 0 := Nat.cast_ne_zero.mpr (P.prime l).ne_zero
  have hvp : v ((P.p l : ℕ) : w687479) < 1 := by
    have h := w013595 ((P.p l : ℕ) : F)
    rw [up, map_natCast] at h
    rw [h]
    exact Real.rpow_lt_one (w308160 _) (P.lt l) ht
  have hS := hu.fin v w573381 (P.p l) (P.prime l) hvp
  have hinj : Set.InjOn b (Finset.univ : Finset (Fin s)) := hb.inj.injOn
  have hw : ∀ k, v (((P.p l : ℕ) : w687479) * u a k) < 1 := fun k => hS.unit a k (hunit.1 k)
  have hinv : ∀ (γ : w687479 ≃ₐ[F] w687479) (n : ℕ),
      γ ((Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : w687479) * u a k).coeff n) =
        (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : w687479) * u a k).coeff n := by
    intro γ n
    have w428092 : (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : w687479) * u a k).map
        (γ : w687479 →+* w687479) =
        Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : w687479) * u a k := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ ?_
      · rw [Polynomial.degree_map]
        exact Lagrange.degree_interpolate_lt _ hinj
      · intro j _
        obtain ⟨k, hk⟩ := hb.w050415 γ.symm j
        have hk' : γ (b k) = b j := by rw [← hk]; simp
        have hk'' : (γ : w687479 →+* w687479) (b k) = b j := hk'
        rw [← hk'', Polynomial.eval_map, Polynomial.eval₂_at_apply,
          Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k)]
        simp [hu.w163620 γ k j hk' a]
    have h := congrArg (fun f => f.coeff n) w428092
    simpa [Polynomial.coeff_map] using h
  have hcoeff : ∀ n, v ((Lagrange.interpolate Finset.univ b
      fun k => ((P.p l : ℕ) : w687479) * u a k).coeff n) ≤ v (up (P.π l)) := by
    intro n
    obtain ⟨c, hc⟩ := (L.plain F).2.2.1 _ fun γ => hinv γ n
    have hlt := w673166 w573381 hunit _ hw n
    rw [← hc, w013595] at hlt ⊢
    have hc1 : l c < 1 := lt_of_not_ge fun h1 => (Real.one_le_rpow h1 ht.le).not_gt hlt
    rw [w013595]
    exact Real.rpow_le_rpow (w308160 _) (P.top l c hc1) ht.le
  have w107972 : v (((P.p l : ℕ) : w687479) * u a i) ≤ v (up (P.π l)) := by
    rw [← Lagrange.eval_interpolate_at_node (fun k => ((P.p l : ℕ) : w687479) * u a k) hinj
      (Finset.mem_univ i), Polynomial.eval_eq_sum_range]
    refine v812981 w573381 _ _ (v.nonneg _) fun n _ => ?_
    rw [map_mul, map_pow, hunit.1 i, one_pow, mul_one]
    exact hcoeff n
  have hpos : 0 < v ((P.p l : ℕ) : w687479) := v.pos hp0
  rw [up, map_div₀, map_natCast, map_div₀, le_div_iff₀ hpos, mul_comm, ← map_mul]
  exact w107972

end w439130.w893729.v010040
