import P.M04844

set_option autoImplicit false
noncomputable section
namespace w230523
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def v644959 {R : Type} [CommRing R] (P : Matrix (ι × ι) (ι × ι) R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun x := of fun i j => (P *ᵥ w427383 x) (i, j)
  map_add' x y := by
    ext i j
    exact congrFun (mulVec_add P (w427383 x) (w427383 y)) (i, j)
  map_smul' c x := by
    ext i j
    exact congrFun (mulVec_smul P c (w427383 x)) (i, j)

omit [DecidableEq ι] in
theorem w370555 (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : w427383 (w343542 (v644959 P x)) = w343542 P *ᵥ w427383 (w343542 x) := by
  ext p
  simp [w427383, w343542, v644959, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem w637513 (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) : w277309 (v644959 P x) = v644959 (w277309 P) (w277309 x) := by
  ext i j
  simp [w427383, w277309, v644959, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem w084188 (c : ℚ) (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : v644959 (c • P) x = c • v644959 P x := by
  ext i j
  exact congrFun (smul_mulVec c P (w427383 x)) (i, j)

omit [DecidableEq ι] in
theorem w542386 (x : Matrix ι ι ℚ) : ∃ (e : ℕ) (z : Matrix ι ι ℤ), 0 < e ∧ (e : ℚ) • x = w277309 z := by
  classical
  have h : ∀ i j, ∃ z : ℤ, ((∏ p : ι × ι, (x p.1 p.2).den : ℕ) : ℚ) * x i j = z := fun i j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p : ι × ι => (x p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨m * (x i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using h
  exact ⟨_, of z, Finset.prod_pos fun p _ => Rat.den_pos _, Matrix.ext hz⟩

def w283160 {R : Type} (P : Matrix (ι × ι) (ι × ι) R) (j' j : ι) : Matrix ι ι R := of fun i' i => P (i', j') (i, j)

omit [DecidableEq ι] in
theorem w789558 (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) (i' j' : ι) :
    v644959 P x i' j' = ∑ j, (w283160 P j' j * x) i' j := by
  simp only [v644959, w283160, w427383, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply]
  exact Finset.sum_comm

theorem w358459 {J : Matrix ι ι ℝ} {P : Matrix (ι × ι) (ι × ι) ℝ} (h : w236842 J * P = P * w236842 J) (j' j : ι) :
    J * w283160 P j' j = w283160 P j' j * J := by
  ext i' i
  simpa [w236842, w283160, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun (congrFun h (i', j')) (i, j)

theorem w033666 (w531433 : w799655) (r1 : w588463) (e1 : w926895) : w608183 := by
  intro ι _ _
  obtain ⟨c, e1⟩ := e1 (ι × ι)
  refine ⟨c, fun E J X C w455305 hE w214124 w513829 env => ?_⟩
  obtain ⟨W, ⟨⟨w247127, w187560, -⟩, -⟩, w638097⟩ := env.least
  obtain ⟨P, p1, p2, w042049, w182631, w682313⟩ := e1 _ _ W X ((w531433 ι E J 0).2.1 w455305) ((w531433 ι E J 0).2.2.1 hE) (fun p q => by
    rw [w236842, blockDiagonal_apply]
    split_ifs
    exacts [w513829 _ _, abs_zero.trans_le w214124]) w247127 w187560
  obtain ⟨e, Q, e0, hQ⟩ := w542386 P
  have fix : ∀ x ∈ C, v644959 P x = x := fun x hx => w148765 (Matrix.ext fun i j =>
    congrFun ((w370555 P x).trans (p2 _ ((w638097 _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • v644959 P (w277309 z) = w277309 (v644959 Q z) := fun z => by rw [w637513, ← hQ, w084188]
  refine ⟨v644959 P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((w638097 _).1 (w370555 P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := w042049 (w427383 (w343542 x)) (w427383 (w343542 y))
    rw [← w370555, ← w370555, w666244 w531433, w666244 w531433] at this
    exact_mod_cast this
  · convert w682313 (a, b) (i, j)
    simp [v644959, w427383, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : w236842 J * w343542 (w277309 Q) = w343542 (w277309 Q) * w236842 J := by
      have : w343542 (w277309 Q) = (e : ℝ) • w343542 P := by
        rw [← hQ]
        ext p q
        simp [w343542]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show w236842 J * w343542 P = _ from w182631]
    have w087246 : v644959 Q 1 = (e : ℤ) • 1 := w096662 (by rw [← int, w693582, w086039, fix 1 C.one_mem, Int.cast_natCast])
    have w269440 : ∀ i j, (e : ℤ) * N ∣ (v644959 Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * w283160 Q j l) i l := by
        rw [show (e : ℤ) • u = u * v644959 Q 1 by rw [w087246, Matrix.mul_smul, mul_one], mul_apply]
        simp only [w789558, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, w789558, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (w283160 Q j l) (w358459 c1 j l) i l)
    choose m hm using w269440
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← w693582]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

end w230523
