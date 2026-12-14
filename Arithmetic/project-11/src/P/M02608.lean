import P.M59699

noncomputable section

namespace w403962.w506519

open MvPolynomial w548559

section Degree

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : w759676.w440855 K R s H)

theorem w992719 {x : R} {a : ℕ} (hx : x ∈ Φ.space a) (n : ℕ) : x ^ n ∈ Φ.space (a * n) := by
  induction n with
  | zero => simpa using Φ.one_mem
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul_mem ih hx

theorem w792247 {ι : Type} (t : Finset ι) (y : ι → R) (e : ι → ℕ)
    (h : ∀ i ∈ t, y i ∈ Φ.space (e i)) : ∏ i ∈ t, y i ∈ Φ.space (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one_mem
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul_mem (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w738484 (a : K) : algebraMap K R a ∈ Φ.space 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Φ.one_mem

theorem w147286 (p : ℕ) [Fact p.Prime] [CharP K p] {σ : Type} {x : σ → R}
    (hx : ∀ i, x i ∈ Φ.space 1) (Q : MvPolynomial σ (WittVector p K)) :
    w759676.w474016 p K x Q ∈ Φ.space Q.totalDegree := by
  classical
  rw [w759676.w474016, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => Φ.mono (le_totalDegree hd) ?_
  simpa [Finsupp.sum] using Φ.mul_mem (w738484 Φ _)
    (w792247 Φ d.support _ _ fun i _ => w992719 Φ (hx i) (d i))

private theorem w585398 {σ S : Type} [CommRing S] (i : σ) (P : MvPolynomial σ S) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

end Degree

section Edge

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H g : ℕ} {Φ : w759676.w440855 K R s H} {y : R} {ξ : Fin s → R}

private theorem w413328 (E : w759676.w727860 p K Φ g y ξ) (o : Option (Fin s)) :
    w759676.w474016 p K
        (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.space (g - 1) := by
  refine Φ.mono ?_ (w147286 Φ p (fun o => ?_) _)
  · have := w585398 o E.P
    have := E.w015335
    omega
  · cases o with
    | none => exact E.mem.1
    | some i => exact E.mem.2.1 i

theorem w782932 (E : w759676.w727860 p K Φ g y ξ) (hg : 0 < g) :
    E.w094605 ∈ Φ.space g := by
  refine neg_mem (Φ.mono ?_ (Φ.mul_mem E.mem.2.2.1 (w413328 E (some E.i₀))))
  omega

theorem w698058 (E : w759676.w727860 p K Φ g y ξ) (hg : 0 < g) :
    E.w608686 ∈ Φ.space g := by
  refine neg_mem (Φ.mono ?_ (Φ.mul_mem E.mem.2.2.2 (w413328 E none)))
  omega

omit [CharP K p] in
theorem w376939 (E : w759676.w727860 p K Φ g y ξ) :
    E.w094605 * E.w608686 = 1 := by
  simp only [w759676.w727860.w094605, w759676.w727860.w608686]
  linear_combination
    (E.u' * w759676.w474016 p K
        (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.w625676 +
      E.w896026

end Edge

section Weight

variable (p : ℕ) [Fact p.Prime]

theorem w726351 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v)
    (b : σ →₀ ℕ) : Finsupp.weight w b ≤ Finsupp.weight w' b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem v551194 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

omit [Fact p.Prime] in
theorem w268167 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) :
    w759676.w272743 p i v ≤ w759676.w087422 p v := by
  unfold w759676.w272743 w759676.w087422
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

private theorem w163867 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (w759676.w087422 p) b := by
  have w573381 : 0 < w759676.w087422 p v :=
    Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [v551194]
  calc b v ≤ b v * w759676.w087422 p v := Nat.le_mul_of_pos_right _ w573381
    _ ≤ ∑ u, b u * w759676.w087422 p u :=
      Finset.single_le_sum (f := fun u => b u * w759676.w087422 p u) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)

theorem w453686 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (w759676.w087422 p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((w163867 p b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell

variable (p : ℕ) [Fact p.Prime] {s m : ℕ}

def v448075 (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (w759676.w272743 p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (w759676.w087422 p) b ≤ w₀ ∧
      w₀ ≤ Finsupp.weight (w759676.w087422 p) b + y * p ^ m

variable (l : ℕ)

omit [Fact p.Prime] in
theorem w294155 {y y' w₀ : ℕ} (h : y ≤ y') {b : Fin s × Fin m →₀ ℕ} (hb : v448075 p l y w₀ b) :
    v448075 p l y' w₀ b := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨fun i => (h1 i).trans ?_, h2, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem w591329 {w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (w759676.w087422 p) b ≤ w₀) : v448075 p l (w₀ + l) w₀ b := by
  have hT : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine ⟨fun i => ?_, hb, ?_⟩
  · have hd : Finsupp.weight (w759676.w272743 p i) b ≤ w₀ :=
      (w726351 (w268167 p i) b).trans hb
    have hT' : (1 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast hT
    have hd' : ((Finsupp.weight (w759676.w272743 p i) b : ℕ) : ℤ) ≤ w₀ := by exact_mod_cast hd
    have hw : (w₀ : ℤ) ≤ w₀ * (p : ℤ) ^ m := le_mul_of_one_le_right (by positivity) hT'
    have hl : (0 : ℤ) ≤ l * (p : ℤ) ^ m := by positivity
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  · calc w₀ ≤ (w₀ + l) * p ^ m := (Nat.le_add_right w₀ l).trans (Nat.le_mul_of_pos_right _ hT)
      _ ≤ _ := Nat.le_add_left _ _

theorem w822113 {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (w759676.w087422 p) b ≤ w₀) (hc : ¬ v448075 p l c w₀ b) :
    ∃ y, c < y ∧ y ≤ w₀ + l ∧ v448075 p l y w₀ b ∧ ¬ v448075 p l (y - 1) w₀ b := by
  classical
  have hex : ∃ y, v448075 p l y w₀ b := ⟨_, w591329 p l hb⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex (w591329 p l hb), Nat.find_spec hex,
    Nat.find_min hex ?_⟩
  · by_contra h
    exact hc (w294155 p l (not_lt.1 h) (Nat.find_spec hex))
  · by_contra h
    exact hc (w294155 p l (by omega) (Nat.find_spec hex))

omit [Fact p.Prime] in
theorem w257956 {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : v448075 p l c w₀ b) :
    w₀ ≤ (m * s * (l + c) + c) * p ^ m := by
  obtain ⟨h1, -, h3⟩ := hb
  have w795580 (i : Fin s) : Finsupp.weight (w759676.w272743 p i) b ≤ (l + c) * p ^ m := by
    have h := (abs_le.1 (h1 i)).2
    have : ((Finsupp.weight (w759676.w272743 p i) b : ℕ) : ℤ) ≤
        (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have w167635 (v : Fin s × Fin m) :
      w759676.w087422 p v ≤ m * ∑ i, w759676.w272743 p i v := by
    rw [show ∑ i, w759676.w272743 p i v = p ^ ((v.2 : ℕ) + 1) by simp [w759676.w272743]]
    exact Nat.mul_le_mul_right _ v.2.isLt
  have hwt : Finsupp.weight (w759676.w087422 p) b ≤
      m * ∑ i, Finsupp.weight (w759676.w272743 p i) b := by
    refine (w726351 w167635 b).trans_eq ?_
    simp only [v551194, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
  have hsum : ∑ i, Finsupp.weight (w759676.w272743 p i) b ≤ s * ((l + c) * p ^ m) :=
    (Finset.sum_le_sum fun i _ => w795580 i).trans (by simp)
  calc w₀ ≤ Finsupp.weight (w759676.w087422 p) b + c * p ^ m := h3
    _ ≤ m * (s * ((l + c) * p ^ m)) + c * p ^ m :=
      Nat.add_le_add_right (hwt.trans (Nat.mul_le_mul_left _ hsum)) _
    _ = _ := by ring

end Shell

end w403962.w506519
