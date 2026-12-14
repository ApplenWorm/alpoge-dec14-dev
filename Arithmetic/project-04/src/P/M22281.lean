import P.M91589

noncomputable section

open Finset

namespace w439130.w705092.v746865

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

private lemma w576091 (E : Derivation k K K) {w : K} {c z : Fin n → K}
    (h : KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) :
    E w = ∑ i, c i * E (z i) := by
  have := congrArg E.liftKaehlerDifferential h
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D] using this

private lemma w589504 {y : Fin d → K} {A : Subalgebra k K} [IsFractionRing A K]
    {z : Fin n → K} {a : Fin n → ℕ} (hc : w806482 k y A z a) (E : Derivation k K K)
    (hE : ∀ i, E (z i) = 0) : E = 0 := by
  have hA : ∀ w ∈ A, E w = 0 := by
    intro w hw
    obtain ⟨c, -, w351557⟩ := hc.span w hw
    simp [w576091 E w351557, hE]
  ext x
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective A x
  simp [Derivation.leibniz_div, hA _ u.2, hA _ v.2]

private lemma w034837 {y : Fin d → K} {A : Subalgebra k K} [IsFractionRing A K]
    (D : Module.Basis (Fin n) K (Derivation k K K)) {z : Fin n → K} {a : Fin n → ℕ}
    (hc : w806482 k y A z a) : v511422 D z ≠ 0 := by
  intro h0
  obtain ⟨v, w573381, w975856⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (show (Matrix.of fun i j => D j (z i)).det = 0 from h0)
  apply w573381
  have hE : (∑ j, v j • D j) = 0 := by
    apply w589504 hc
    intro i
    have := congrFun w975856 i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  funext j
  exact Fintype.linearIndependent_iff.mp D.linearIndependent v hE j

private lemma w040020 {z : Fin n → K} (D : Fin n → Derivation k K K)
    (h : v511422 D z ≠ 0) : ∃ δ : Fin n → Derivation k K K, ∀ i m, δ i (z m) = if m = i then 1 else 0 := by
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D j (z i) with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  refine ⟨fun i => ∑ j, M⁻¹ j i • D j, fun i m => ?_⟩
  have := congrFun (congrFun (Matrix.mul_nonsing_inv M hu) m) i
  simpa [Matrix.mul_apply, Matrix.one_apply, hM, mul_comm] using this

private lemma w950304 {y : Fin d → K} {A : Subalgebra k K} {z : Fin n → K} {a : Fin n → ℕ}
    (hc : w806482 k y A z a) {δ : Fin n → Derivation k K K}
    (hδ : ∀ i m, δ i (z m) = if m = i then 1 else 0) {w : K} (hw : w ∈ A) :
    (∀ i, δ i w ∈ A) ∧ ∀ E : Derivation k K K, E w = ∑ i, δ i w * E (z i) := by
  obtain ⟨c, w970366, w351557⟩ := hc.span w hw
  have key : ∀ i, δ i w = c i := fun i => by
    rw [w576091 (δ i) w351557]
    simp [hδ]
  exact ⟨fun i => key i ▸ w970366 i, fun E => by simp_rw [key]; exact w576091 E w351557⟩

private lemma w513540 {A : Subalgebra k K} (C : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, C i j ∈ A) : C.det ∈ A := by
  have := RingHom.map_det (algebraMap A K) (Matrix.of fun i j => (⟨C i j, h i j⟩ : A))
  have e : (algebraMap A K).mapMatrix (Matrix.of fun i j => (⟨C i j, h i j⟩ : A)) = C := by
    ext; rfl
  rw [e] at this
  rw [← this]
  exact SetLike.coe_mem _

private lemma w245680 (r : K) (x : Fin d → K) :
    w938749 (fun j => r * x j) = r ^ (∑ i : Fin d, (univ.erase i).card) * w938749 x := by
  simp only [w938749, ← mul_sub, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

private lemma w592315 {x : Fin d → K} (hx : Function.Injective x) : w938749 x ≠ 0 := by
  simp only [w938749, prod_ne_zero_iff, mem_univ, mem_erase, ne_eq, sub_eq_zero]
  intro i _ j hji h
  exact hji.1 (hx h).symm

private lemma w752175 (E : Derivation k K K) (x : Fin n → K) (b : Fin n → ℕ)
    (hx : ∀ i, x i ≠ 0) : E (∏ i, x i ^ b i) = (∏ i, x i ^ b i) * ∑ i, b i * E (x i) / x i := by
  suffices ∀ s : Finset (Fin n),
      E (∏ i ∈ s, x i ^ b i) = (∏ i ∈ s, x i ^ b i) * ∑ i ∈ s, b i * E (x i) / x i from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, Derivation.leibniz, ih, Derivation.leibniz_pow]
    have hxj := hx j
    rcases hb : b j with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

private lemma w124149 {y : Fin d → K} (hy : Function.Injective y) {A : Subalgebra k K}
    {z z' : Fin n → K} {a a' : Fin n → ℕ} (hc : w806482 k y A z a) (hc' : w806482 k y A z' a') :
    (∏ i, z' i ^ a' i) / ∏ i, z i ^ a i ∈ A := by
  obtain ⟨l, hl, -, h1, -⟩ := hc.monomial
  obtain ⟨l', hl', w985037, -, h2'⟩ := hc'.monomial
  have hinj : Function.Injective fun j => y j / y l := fun i j h => hy ((div_left_inj' hl).mp h)
  have hg0 := w592315 hinj
  have hP : ∏ i, z i ^ a i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc.mem i).2
  have hr0 : y l / y l' ≠ 0 := div_ne_zero hl hl'
  have hg : w938749 (fun j => y j / y l') =
      (y l / y l') ^ (∑ i : Fin d, (univ.erase i).card) * w938749 (fun j => y j / y l) := by
    rw [← w245680]
    congr 1
    funext j
    field_simp
  have e : (∏ i, z' i ^ a' i) / ∏ i, z i ^ a i = (∏ i, z' i ^ a' i) / w938749 (fun j => y j / y l') *
      (y l / y l') ^ (∑ i : Fin d, (univ.erase i).card) * (w938749 (fun j => y j / y l) / ∏ i, z i ^ a i) := by
    rw [hg]
    field_simp
  rw [e]
  exact mul_mem (mul_mem h2' (pow_mem (w985037 l) _)) h1

private lemma w160446 {y : Fin d → K} {A : Subalgebra k K} {z : Fin n → K}
    {a : Fin n → ℕ} (hc : w806482 k y A z a) {t : Fin n → K} (ht : ∀ m, t m ∈ A)
    (hS : ∑ m, t m / z m ∈ A) (j : Fin n) : t j / z j ∈ A := by
  apply hc.coprime j (t j) (ht j)
  have e2 : ∑ m ∈ univ.erase j, t m / z m * ∏ p ∈ univ.erase j, z p =
      ∑ m ∈ univ.erase j, t m * ∏ p ∈ (univ.erase j).erase m, z p := by
    refine sum_congr rfl fun m hm => ?_
    rw [← mul_prod_erase _ _ hm]
    field_simp [(hc.mem m).2]
  have e : t j * (∏ m ∈ univ.erase j, z m) / z j = (∑ m, t m / z m) * (∏ m ∈ univ.erase j, z m) -
      ∑ m ∈ univ.erase j, t m * ∏ p ∈ (univ.erase j).erase m, z p := by
    rw [← e2, ← add_sum_erase (s := univ) (f := fun m => t m / z m) (mem_univ j), add_mul, sum_mul]
    ring
  rw [e]
  exact sub_mem (mul_mem hS (prod_mem fun m _ => (hc.mem m).1))
    (sum_mem fun m _ => mul_mem (ht m) (prod_mem fun p _ => (hc.mem p).1))

theorem w039331 : w265376 := by
  intro k K _ _ _ _ n d y A _ D z z' a a' hy hc hc'
  have w513829 := w034837 D hc
  obtain ⟨δ, hδ⟩ := w040020 (⇑D) w513829
  have w354342 := fun w (hw : w ∈ A) => w950304 hc hδ hw
  set C : Matrix (Fin n) (Fin n) K := Matrix.of fun m i => δ i (z' m) with hC
  have hCA : ∀ m i, C m i ∈ A := fun m i => (w354342 _ (hc'.mem m).1).1 i
  have hM : v511422 D z' = C.det * v511422 D z := by
    unfold v511422
    rw [← Matrix.det_mul]
    congr 1
    ext m j
    simp [C, Matrix.mul_apply, (w354342 _ (hc'.mem m).1).2 (D j)]
  refine ⟨w513829, by rw [hM, mul_div_cancel_right₀ _ w513829]; exact w513540 C hCA, ?_⟩
  set ρ : Fin n → K := fun i => if 0 < a i then z i else 1 with w782590
  set ρ' : Fin n → K := fun i => if 0 < a' i then z' i else 1 with w253750
  have w138407 : v516291 a z = ∏ i, ρ i := prod_filter _ _
  have w538201 : v516291 a' z' = ∏ i, ρ' i := prod_filter _ _
  have w401770 : ∀ i, ρ i ≠ 0 := fun i => by
    simp only [w782590]; split_ifs
    exacts [(hc.mem i).2, one_ne_zero]
  have w475158 : ∀ i, ρ' i ≠ 0 := fun i => by
    simp only [w253750]; split_ifs
    exacts [(hc'.mem i).2, one_ne_zero]
  have w574023 : ∀ i, ρ i ∈ A := fun i => by
    simp only [w782590]; split_ifs
    exacts [(hc.mem i).1, one_mem _]
  have hP : ∏ i, z i ^ a i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc.mem i).2
  have hP' : ∏ i, z' i ^ a' i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc'.mem i).2
  have hf := w124149 hy hc hc'
  have hf' := w124149 hy hc' hc
  have key : ∀ m i, 0 < a' m → δ i (z' m) * ρ i / z' m ∈ A := by
    intro m i ha'
    set E : Derivation k K K := ρ i • δ i with w730890
    have w950536 : ∀ w, E w = ρ i * δ i w := fun w => by simp [w730890]
    have w129952 : ∀ w ∈ A, E w ∈ A := fun w hw => by
      rw [w950536]; exact mul_mem (w574023 i) ((w354342 w hw).1 i)
    have w011886 : E (∏ j, z j ^ a j) / ∏ j, z j ^ a j = a i * ρ i / z i := by
      rw [w752175 E z a fun j => (hc.mem j).2, mul_div_cancel_left₀ _ hP]
      simp [w950536, hδ, ite_div]
    have w743327 : (a i : K) * ρ i / z i ∈ A := by
      by_cases hai : 0 < a i
      · have : (a i : K) * ρ i / z i = a i := by
          simp only [w782590, hai, ↓reduceIte]; field_simp [(hc.mem i).2]
        rw [this]; exact natCast_mem _ _
      · have : a i = 0 := by omega
        simp [this]
    have hS : ∑ j, (a' j : K) * E (z' j) / z' j ∈ A := by
      have w615139 := E.leibniz ((∏ j, z' j ^ a' j) / ∏ j, z j ^ a j) (∏ j, z j ^ a j)
      rw [div_mul_cancel₀ _ hP, smul_eq_mul, smul_eq_mul] at w615139
      have e : ∑ j, (a' j : K) * E (z' j) / z' j = E (∏ j, z j ^ a j) / (∏ j, z j ^ a j) +
          E ((∏ j, z' j ^ a' j) / ∏ j, z j ^ a j) * ((∏ j, z j ^ a j) / ∏ j, z' j ^ a' j) := by
        rw [← mul_div_cancel_left₀ (∑ j, (a' j : K) * E (z' j) / z' j) hP',
          ← w752175 E z' a' fun j => (hc'.mem j).2, w615139]
        field_simp
      rw [e, w011886]
      exact add_mem w743327 (mul_mem (w129952 _ hf) hf')
    have ht := w160446 hc' (t := fun j => (a' j : K) * E (z' j))
      (fun j => mul_mem (natCast_mem _ _) (w129952 _ (hc'.mem j).1)) hS m
    have w083233 : ((a' m : ℕ) : K) ≠ 0 := by
      rw [← map_natCast (algebraMap k K)]
      exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ha'.ne')
    have hinv : ((a' m : ℕ) : K)⁻¹ ∈ A := by
      rw [← map_natCast (algebraMap k K), ← map_inv₀]
      exact Subalgebra.algebraMap_mem _ _
    have e : δ i (z' m) * ρ i / z' m = ((a' m : ℕ) : K)⁻¹ * ((a' m : K) * E (z' m) / z' m) := by
      rw [w950536]; field_simp
    rw [e]
    exact mul_mem hinv ht
  have entry : ∀ m i, (ρ' m)⁻¹ * C m i * ρ i ∈ A := by
    intro m i
    by_cases ha' : 0 < a' m
    · have e : (ρ' m)⁻¹ * C m i * ρ i = δ i (z' m) * ρ i / z' m := by
        simp only [w253750, ha', ↓reduceIte, hC, Matrix.of_apply]; field_simp [(hc'.mem m).2]
      rw [e]; exact key m i ha'
    · simp only [w253750, ha', ↓reduceIte, inv_one, one_mul]
      exact mul_mem (hCA m i) (w574023 i)
  have w240417 : v511422 D z' / v516291 a' z' / (v511422 D z / v516291 a z) =
      (Matrix.diagonal (fun m => (ρ' m)⁻¹) * C * Matrix.diagonal ρ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hM, w138407, w538201,
      prod_inv_distrib]
    have h1 : ∏ i, ρ i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => w401770 i
    have h2 : ∏ i, ρ' i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => w475158 i
    field_simp
  rw [w240417]
  apply w513540
  intro m i
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using entry m i

end w439130.w705092.v746865
