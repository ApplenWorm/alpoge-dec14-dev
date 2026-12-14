module
public import P.M96165

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

def w962950 (R : ℕ) {n : ℕ} (v : v973332 fun _ : Option (Fin 3) => n) : v973332 fun _ : w689035 R => n :=
  ⟨(Sum.inl 0, v.1.2), v.2⟩

def w033935 (R : ℕ) {n : ℕ} (v : v973332 fun _ : Option (Fin 3) => n) : v973332 fun _ : w502142 R => n :=
  ⟨(Option.elim v.1.1 (w982302 R 0) (w982302 R), v.1.2), v.2⟩

private theorem w772912 {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {w103486 : ι' → ℕ} (ω : ι → ℝ) (ω' : ι' → ℝ)
    (f : v973332 dep → v973332 w103486) (a : v174850 dep)
    (hf : ∀ v ∈ a.support, ω' (f v).1.1 * w269440 p (f v) = ω v.1.1 * w269440 p v) :
    v957260 p ω' (Finsupp.mapDomain f a) = v957260 p ω a := by
  simp only [v957260, Finsupp.weight_apply]
  refine (Finsupp.sum_mapDomain_index
    (h := fun (i : {v : ι' × ℕ // v.2 < w103486 v.1}) (c : ℕ) => c • (ω' i.1.1 * w269440 p (dep := w103486) i))
    (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)).trans ?_
  exact Finsupp.sum_congr fun v w573381 => by rw [hf v w573381]

private theorem w927584 {p : ℕ} [Fact p.Prime] {n : ℕ} (a : v174850 fun _ : Option (Fin 3) => n) :
    v957260 p w763860 (a.filter fun v => v.1.1 = none) = v957260 p w763860 a := by
  classical
  conv_rhs => rw [← Finsupp.filter_add_filter_not a (fun v => v.1.1 = none)]
  rw [w763942]
  suffices h : v957260 p w763860 (a.filter fun v => ¬ v.1.1 = none) = 0 by rw [h, add_zero]
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v w573381 => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at w573381
  have h0 : w763860 v.1.1 = 0 := by simp [w763860, w573381.2]
  rw [h0, zero_mul, smul_zero]

theorem w701706 : w319296 := by
  classical
  intro p _ n d k R F Q E hd _ w348608 hQ
  obtain ⟨hE, hg⟩ := Submodule.mem_inf.1 hQ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w731111 : ∀ l, w763860 l ≤ w501474 d l := fun l => by
    unfold w763860 w501474; split_ifs <;> linarith
  have hw1 : ∀ l, (1 : Option (Fin 3) → ℝ) l ≤ w501474 d l := fun l => by
    unfold w501474; split_ifs <;> simp [hd']
  have hw0 : ∀ l, 0 ≤ w501474 d l := fun l => by
    unfold w501474; split_ifs <;> linarith
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have w387345 : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : w080701.w702044 p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [w387345, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have w931121 : v957260 p (w501474 d) a = E := w423200.1 hE a ha
  have w535100 : 1 ≤ v957260 p w763860 a := w910113.1 hg a ha
  set w412269 := a.filter fun v => v.1.1 = none with w164036
  set w460306 := a.filter fun v => ¬ v.1.1 = none with w411099
  have hsplit : v957260 p (w501474 d) a = v957260 p (w501474 d) w412269 + v957260 p (w501474 d) w460306 := by
    rw [← w763942, w164036, w411099, Finsupp.filter_add_filter_not]
  have w940296 : 0 ≤ v957260 p (w501474 d) w412269 := w073840 hw0 w412269
  have w786152 : v957260 p w763860 w412269 ≤ k := by
    rw [w927584]
    exact (w946431 w731111 a).trans (w931121.trans_le w348608)
  have w880584 : v957260 p 1 w460306 ≤ k := by
    refine (w946431 hw1 w460306).trans ?_
    linarith
  rw [w498093, aeval_monomial, map_one, one_mul,
    ← Finsupp.prod_filter_mul_prod_filter_not (fun v => v.1.1 = none)]
  refine Submodule.mul_mem_mul ?_ ?_
  ·
    have w795580 : v957260 p 1 (Finsupp.mapDomain (w962950 R) w412269) = v957260 p w763860 w412269 := by
      refine w772912 w763860 1 (w962950 R (n := n)) w412269 fun v w573381 => ?_
      rw [w164036, Finsupp.support_filter, Finset.mem_filter] at w573381
      have h1 : w763860 v.1.1 = 1 := by simp [w763860, w573381.2]
      rw [h1, Pi.one_apply]
      rfl
    refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain (w962950 R) w412269) 1,
      Submodule.mem_inf.2 ⟨w910113.2 fun b hb => ?_, w606670.2 fun b hb => ?_⟩, ?_⟩
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [w795580, w927584]
      exact w535100
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [w795580]
      exact w786152
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine Finsupp.prod_congr fun v w573381 => ?_
      rw [w164036, Finsupp.support_filter, Finset.mem_filter] at w573381
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : l = none := w573381.2
      rfl
  ·
    have key : monomial (Finsupp.mapDomain (w033935 R) w460306) (1 : w080701.w702044 p) ∈
        w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k := by
      refine w606670.2 fun b hb => ?_
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [w772912 1 1 (w033935 R (n := n)) w460306 fun v _ => rfl]
      exact w880584
    convert key using 1
    rw [monomial_eq, C_1, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finsupp.prod_congr fun v w573381 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at w573381
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 w573381.2
    rfl

end w439130.v447140
