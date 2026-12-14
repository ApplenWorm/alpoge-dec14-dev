module
public import P.M34917
public import P.M82621
public import P.M82382
public import P.M25435
public import P.M53012
public import P.M00413

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061 Polynomial w655421
open scoped Polynomial.Bivariate

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
  {x y : ∀ o, K o} {G : (w314732 F H)[X][Y]}

private def w827786 {R : Type*} [CommRing R] (G : R[X]) (n : ℕ) : R[X] :=
  X ^ n + ∑ j : Fin n, C (G.coeff j) * X ^ (j : ℕ)

private theorem w481094 {R : Type*} [CommRing R] (G : R[X]) (n : ℕ) : (w827786 G n).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private theorem w743348 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (G : R[X])
    (hG : (G.map f).Monic) : (w827786 G (G.map f).natDegree).map f = G.map f := by
  conv_rhs => rw [hG.as_sum]
  simp [w827786, Polynomial.map_sum, Finset.sum_range]

private theorem w060629 {R : Type*} [CommRing R] {α : Type*} [Fintype α] (P : α → R[X][Y]) :
    ∃ B : ℕ, ∀ p j i, ((P p).coeff j).coeff i ≠ 0 → j < B ∧ i < B := by
  classical
  refine ⟨∑ p, ((P p).natDegree + ∑ j ∈ (P p).support, ((P p).coeff j).natDegree + 1), fun p j i h => ?_⟩
  have hj : j ∈ (P p).support := mem_support_iff.2 fun h0 => h (by simp [h0])
  have h1 := le_natDegree_of_ne_zero (mem_support_iff.1 hj)
  have h2 := le_natDegree_of_ne_zero h
  have h3 := Finset.single_le_sum (f := fun j => ((P p).coeff j).natDegree) (fun _ _ => Nat.zero_le _) hj
  have h4 := Finset.single_le_sum
    (f := fun p => (P p).natDegree + ∑ j ∈ (P p).support, ((P p).coeff j).natDegree + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  constructor <;> omega

private theorem w402141 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x y : A) {D : ℕ}
    {q : R[X][Y]} (hq : w856334 D q) :
    aevalAeval x y q = ∑ p : Fin (D + 1) × Fin (D + 1), (q.coeff p.2).coeff p.1 • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hi : ∀ j, (q.coeff j).natDegree < D + 1 := fun j => by
    by_cases h : q.coeff j = 0
    · simp [h]
    · have := hq _ j (leadingCoeff_ne_zero.2 h)
      omega
  have hj : q.natDegree < D + 1 := by
    by_cases h0 : q = 0
    · simp [h0]
    · have := hq _ _ (leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 h0))
      omega
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hj]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  simp_rw [aeval_eq_sum_range' (hi _), Finset.sum_mul, smul_mul_assoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.sum_range]

private theorem w442004 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x y : A)
    (i j : ℕ) (a : R) : aevalAeval x y (monomial j (monomial i a)) = algebraMap R A a * x ^ i * y ^ j := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_monomial]

namespace w179269

variable (hG : ∀ o, w309741 (x o) (y o) (G.map (mapRingHom (w314732.v080867 o))))
include hG

theorem w227578 {ι : Type} [Fintype ι] (u : ι → ∀ o, K o) (hu : ∀ i, u i ∈ w179269 F H x y) :
    ∃ (n : ℕ) (M : Matrix (Fin n) ι (w314732 F H)), ∀ o (c : ι → F o),
      ∑ i, c i • u i o = 0 ↔ (M.map (w314732.v080867 o)).mulVec c = 0 := by
  classical
  obtain ⟨P, Q, hPQ⟩ := w387302 u hu
  let k : Ω → Fin (G.natDegree + 1) := fun o =>
    ⟨(G.map (mapRingHom (w314732.v080867 o))).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩
  let R : ι × Fin (G.natDegree + 1) → (w314732 F H)[X][Y] := fun p => P p.1 %ₘ w827786 G p.2
  obtain ⟨B, hB⟩ := w060629 R
  let ind : Fin (G.natDegree + 1) → w314732 F H := fun m =>
    ⟨fun o => if k o = m then 1 else 0, w314732.w819992 (fun _ : Unit => 1) fun o => by
      by_cases h : k o = m <;> simp [h]⟩
  let e := Fintype.equivFin (Fin (G.natDegree + 1) × Fin B × Fin B)
  refine ⟨_, Matrix.of fun r i => ind (e.symm r).1 * ((R (i, (e.symm r).1)).coeff (e.symm r).2.1).coeff (e.symm r).2.2,
    fun o c => ?_⟩
  set φ := mapRingHom (w314732.v080867 (F := F) (H := H) o)
  have w295639 := (hG o).monic
  have hR : ∀ i, (R (i, k o)).map φ = (P i).map φ %ₘ G.map φ := fun i => by
    rw [← w743348 φ G w295639]
    exact map_modByMonic φ (w481094 G _)
  have w000881 : ∀ i, u i o * w822991 x y o Q = aevalAeval (x o) (y o) ((R (i, k o)).map φ) := fun i => by
    rw [(hPQ o).2 i, w576631, hR i]
    conv_lhs => rw [← modByMonic_add_div ((P i).map φ) (G.map φ)]
    rw [map_add, map_mul, (hG o).aeval_eq_zero, zero_mul, add_zero]
  set S := ∑ i, c i • (R (i, k o)).map φ
  have hS : (∑ i, c i • u i o) * w822991 x y o Q = aevalAeval (x o) (y o) S := by
    simp only [S, Finset.sum_mul, smul_mul_assoc, w000881, map_sum, map_smul]
  have w795580 : S.degree < (G.map φ).natDegree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_)
    refine (degree_smul_le _ _).trans_lt ?_
    rw [hR i, ← degree_eq_natDegree w295639.ne_zero]
    exact degree_modByMonic_lt _ w295639
  have h1 : ∑ i, c i • u i o = 0 ↔ S = 0 := by
    constructor
    · intro h0
      exact (hG o).w135402 w795580 (by rw [← hS, h0, zero_mul])
    · intro h0
      have h2 : (∑ i, c i • u i o) * w822991 x y o Q = 0 := by rw [hS, h0, map_zero]
      exact (mul_eq_zero.1 h2).resolve_right (hPQ o).1
  have hc : ∀ j a, (S.coeff j).coeff a = ∑ i, c i * (((R (i, k o)).coeff j).coeff a).1 o := fun j a => by
    simp [S, finsetSum_coeff, coeff_map, φ]
  have h2 : S = 0 ↔ ∀ j a, ∑ i, c i * (((R (i, k o)).coeff j).coeff a).1 o = 0 := by
    constructor
    · intro h0 j a
      rw [← hc, h0]
      simp
    · intro h0
      ext j a
      rw [hc, h0]
      simp
  rw [h1, h2, funext_iff]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, w314732.w297772,
    Pi.zero_apply, Subring.coe_mul, Pi.mul_apply]
  constructor
  · intro h r
    generalize e.symm r = t
    obtain ⟨m, j, a⟩ := t
    by_cases hm : k o = m
    · subst hm
      simpa [ind, mul_comm] using h j a
    · simp [ind, hm]
  · intro h j a
    by_cases w110581 : j < B ∧ a < B
    · simpa [ind, mul_comm] using h (e ⟨k o, ⟨j, w110581.1⟩, ⟨a, w110581.2⟩⟩)
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [show ((R (i, k o)).coeff j).coeff a = 0 from by_contra fun w713276 => w110581 (hB _ _ _ w713276)]
      simp

theorem w454350 {ι : Type} [Fintype ι] (u : ι → ∀ o, K o) (hu : ∀ i, u i ∈ w179269 F H x y)
    {w : ∀ o, K o} (hw : w ∈ w179269 F H x y)
    (h : ∀ o, w o ∈ Submodule.span (F o) (Set.range fun i => u i o)) :
    ∃ c : ι → w314732 F H, ∀ o, w o = ∑ i, (c i).1 o • u i o := by
  classical
  obtain ⟨n, M, hM⟩ := w227578 hG (Option.elim' w u) fun i => by cases i <;> simp [hw, hu]
  have hrel : ∀ o (c : ι → F o), w o = ∑ i, c i • u i o ↔
      ((M.submatrix id some).map (w314732.v080867 o)).mulVec c = fun r => (M r none).1 o := fun o c => by
    have := hM o (Option.elim' (-1) c)
    simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some, neg_one_smul] at this
    rw [neg_add_eq_zero] at this
    rw [this, funext_iff, funext_iff]
    refine forall_congr' fun r => ?_
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      Option.elim'_none, Option.elim'_some, w314732.w297772, Pi.zero_apply, mul_neg, mul_one]
    rw [neg_add_eq_zero, eq_comm]
  obtain ⟨c, hc⟩ := w314732.w732009 (M.submatrix id some) (fun r => M r none) fun o => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (F o)).1 (h o)
    exact ⟨c, (hrel o c).1 hc.symm⟩
  refine ⟨c, fun o => (hrel o _).2 ?_⟩
  funext r
  have := congrArg (fun v => w314732.v080867 o (v r)) hc
  simpa [RingHom.map_mulVec, Function.comp_def] using this

theorem w484172 {ι κ : Type} [Fintype ι] [Finite κ] (u : κ → ι → ∀ o, K o)
    (hu : ∀ j i, u j i ∈ w179269 F H x y) :
    ∃ z : ι → ι → w314732 F H, ∀ o (c : ι → F o), (∀ j, ∑ i, c i • u j i o = 0) ↔
      c ∈ Submodule.span (F o) (Set.range fun a i => (z a i).1 o) := by
  obtain ⟨_⟩ := nonempty_fintype κ
  choose n M hM using fun j => w227578 hG (u j) (hu j)
  obtain ⟨z, hz⟩ := w314732.w436381 (Matrix.of fun (p : Σ j, Fin (n j)) i => M p.1 p.2 i)
  refine ⟨z, fun o c => ?_⟩
  rw [hz o, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  simp only [hM]
  exact ⟨fun h => funext fun p => congr_fun (h p.1) p.2, fun h j => funext fun r => congr_fun h ⟨j, r⟩⟩

omit hG in
theorem v059528 {ι : Type} [Finite ι] (u : ι → ∀ o, K o) (hu : ∀ i, u i ∈ w179269 F H x y) {r : ℕ}
    (hr : ∀ o, Module.finrank (F o) (Submodule.span (F o) (Set.range fun i => u i o)) = r) :
    ∃ b : Fin r → ∀ o, K o, (∀ a, b a ∈ w179269 F H x y) ∧ ∀ o,
      LinearIndependent (F o) (fun a => b a o) ∧
        Submodule.span (F o) (Set.range fun a => b a o) = Submodule.span (F o) (Set.range fun i => u i o) := by
  choose J w513829 using fun o => w229648 (k := F o) (fun i => u i o) (hr o)
  exact ⟨fun a o => u (J o a) o, fun a => w754039 u hu fun o => J o a, w513829⟩

theorem w222502 {u v w : ∀ o, K o} (hu : u ∈ w179269 F H x y)
    (w573381 : v ∈ w179269 F H x y) (hw : w ∈ w179269 F H x y) {n D : ℕ}
    (h : ∀ o, ∃ q : (F o)[X][Y], q.degree < n ∧ w856334 D q ∧ w o = aevalAeval (u o) (v o) q) :
    ∃ q : (w314732 F H)[X][Y], q.degree < n ∧ w856334 D q ∧ ∀ o, w o = w822991 u v o q := by
  classical
  let cond : Fin (D + 1) × Fin (D + 1) → Prop := fun p => (p.1 : ℕ) + p.2 ≤ D ∧ (p.2 : ℕ) < n
  let m : Fin (D + 1) × Fin (D + 1) → ∀ o, K o := fun p o =>
    if cond p then u o ^ (p.1 : ℕ) * v o ^ (p.2 : ℕ) else 0
  have hm : ∀ p, m p ∈ w179269 F H x y := fun p => by
    by_cases hp : cond p
    · simp only [m, hp, ite_true]
      exact mul_mem (pow_mem hu _) (pow_mem w573381 _)
    · simp only [m, hp, ite_false]
      exact zero_mem _
  obtain ⟨c, hc⟩ := w454350 hG m hm hw fun o => by
    obtain ⟨q, w146431, w814094, hq⟩ := h o
    rw [hq, w402141 _ _ w814094]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hp : cond p
    · have hmem : (fun p => m p o) p ∈ Submodule.span (F o) (Set.range fun p => m p o) :=
        Submodule.subset_span ⟨p, rfl⟩
      simp only [m, hp, ite_true] at hmem
      exact Submodule.smul_mem _ _ hmem
    · have h0 : (q.coeff p.2).coeff p.1 = 0 := by
        by_contra w713276
        refine hp ⟨w814094 _ _ w713276, ?_⟩
        by_contra hlt
        exact w713276 (by rw [coeff_eq_zero_of_degree_lt (w146431.trans_le (by exact_mod_cast not_lt.1 hlt))]; simp)
      simp [h0]
  let g : Fin (D + 1) × Fin (D + 1) → w314732 F H := fun p => if cond p then c p else 0
  refine ⟨∑ p, monomial (p.2 : ℕ) (monomial (p.1 : ℕ) (g p)), ?_, ?_, fun o => ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [coeff_monomial]
    split_ifs with hpj
    · have hp : ¬ cond p := fun hp => by omega
      simp [g, hp]
    · rfl
  · intro i j w713276
    rw [finsetSum_coeff, finsetSum_coeff] at w713276
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
    rw [coeff_monomial] at hp
    split_ifs at hp with h1
    · rw [coeff_monomial] at hp
      split_ifs at hp with h2
      · have hcp : cond p := by
          by_contra hcp
          exact hp (by simp [g, hcp])
        omega
      · exact absurd rfl hp
    · simp at hp
  · rw [hc o, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [w576631, Polynomial.map_monomial, coe_mapRingHom, Polynomial.map_monomial,
      w442004]
    by_cases hp : cond p <;> simp [m, g, hp, Algebra.smul_def, mul_assoc]

theorem w950489 (d : ∀ o, Derivation (F o) (K o) (K o)) {w : ∀ o, K o}
    (hw : w ∈ w179269 F H x y) : (fun o => d o (w o) / d o (x o)) ∈ w179269 F H x y := by
  classical
  have w004449 : (fun o => d o (x o) / d o (x o)) ∈ w179269 F H x y := by
    have h := w754039 (F := F) (H := H) (x := x) (y := y) (fun b : Bool => if b then (1 : ∀ o, K o) else 0)
      (fun b => by cases b <;> simp [one_mem, zero_mem]) (fun o => decide (d o (x o) ≠ 0))
    convert h using 1
    funext o
    by_cases h0 : d o (x o) = 0 <;> simp [h0]
  have w937673 : ∀ o, w822991 x y o (derivative G) ≠ 0 := fun o h0 => by
    have w295639 := (hG o).monic
    rw [w576631, ← derivative_map] at h0
    have hd := (hG o).w135402 (by
      rw [← degree_eq_natDegree w295639.ne_zero]
      exact degree_derivative_lt w295639.ne_zero) h0
    exact (hG o).v708298.ne' (derivative_eq_zero.1 hd)
  have hY : (fun o => d o (y o) / d o (x o)) ∈ w179269 F H x y := by
    have hm := mul_mem (neg_mem (v863220 (v132512 (x := x) (y := y) (w295056 G))
      (v132512 (x := x) (y := y) (derivative G)))) w004449
    convert hm using 1
    funext o
    have hc := w249817 (d o) (x o) (y o) (G.map (mapRingHom (w314732.v080867 o)))
    rw [(hG o).aeval_eq_zero, map_zero, w959459, derivative_map, ← w576631,
      ← w576631] at hc
    have h2 : w822991 x y o (derivative G) * (w822991 x y o (w295056 G) / w822991 x y o (derivative G)) =
        w822991 x y o (w295056 G) := mul_div_cancel₀ _ (w937673 o)
    have hdy : d o (y o) = -(w822991 x y o (w295056 G) / w822991 x y o (derivative G)) * d o (x o) := by
      apply mul_left_cancel₀ (w937673 o)
      linear_combination (-1 : K o) * hc + d o (x o) * h2
    simp only [Pi.mul_apply, Pi.neg_apply, hdy]
    ring
  have w081924 : ∀ P Q : (w314732 F H)[X][Y],
      (fun o => d o (w822991 x y o P) / d o (x o)) ∈ w179269 F H x y →
      (fun o => d o (w822991 x y o Q) / d o (x o)) ∈ w179269 F H x y →
      (fun o => d o (w822991 x y o (P + Q)) / d o (x o)) ∈ w179269 F H x y := fun P Q hP hQ => by
    convert add_mem hP hQ using 1
    funext o
    simp only [map_add, add_div, Pi.add_apply]
  have hmul : ∀ P Q : (w314732 F H)[X][Y],
      (fun o => d o (w822991 x y o P) / d o (x o)) ∈ w179269 F H x y →
      (fun o => d o (w822991 x y o Q) / d o (x o)) ∈ w179269 F H x y →
      (fun o => d o (w822991 x y o (P * Q)) / d o (x o)) ∈ w179269 F H x y := fun P Q hP hQ => by
    convert add_mem (mul_mem (v132512 (x := x) (y := y) P) hQ) (mul_mem (v132512 (x := x) (y := y) Q) hP) using 1
    funext o
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, Pi.add_apply, Pi.mul_apply]
    ring
  have hC : ∀ a : (w314732 F H)[X],
      (fun o => d o (w822991 x y o (C a)) / d o (x o)) ∈ w179269 F H x y := fun a => by
    induction a using Polynomial.induction_on with
    | C c =>
      convert zero_mem (w179269 F H x y) using 1
      funext o
      simp
    | add p q hp hq => rw [C_add]; exact w081924 _ _ hp hq
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, C_mul]
      exact hmul _ _ h (by simpa only [w286152] using w004449)
  have key : ∀ P : (w314732 F H)[X][Y],
      (fun o => d o (w822991 x y o P) / d o (x o)) ∈ w179269 F H x y := fun P => by
    induction P using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact w081924 _ _ hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      exact hmul _ _ h (by simpa only [w808481] using hY)
  obtain ⟨P, Q, h⟩ := id hw
  convert v863220 (sub_mem (key P) (mul_mem hw (key Q))) (v132512 (x := x) (y := y) Q) using 1
  funext o
  have h1 : d o (w o) * w822991 x y o Q + w o * d o (w822991 x y o Q) = d o (w822991 x y o P) := by
    rw [← (h o).2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [← h1, eq_div_iff (h o).1]
  ring

end w179269

end w439130.w250134
