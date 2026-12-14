module
public import P.M59263

@[expose] public section

noncomputable section
namespace w439130.w364882.Order
open MvPolynomial w439130.V.w618655

section Ring
variable {K ι : Type} [Field K] [CharZero K] {y : ι → K}

theorem w523950 (a : MvPolynomial ι ℚ) : aeval y a ∈ w978860 y := by
  rw [w978860, Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩

theorem w298428 {r : K} (hr : r ∈ w978860 y) : ∃ a : MvPolynomial ι ℚ, aeval y a = r := by
  rw [w978860, Algebra.adjoin_range_eq_range_aeval] at hr; exact hr

theorem w034204 (a : MvPolynomial ι ℤ) : aeval y a ∈ w978860 y := by
  have h := aeval_map_algebraMap (R := ℤ) (A := ℚ) y a
  rw [← h]; exact w523950 _

theorem w269882 {r : K} (hr : r ∈ w978860 y) : r ∈ gen y :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ hr

variable {g : ℕ} {z : Fin g → K} {O : Subring K}

theorem w132469 (hO : (O : Set K) = Submodule.span (w978860 y) (Set.range z)) {r : K}
    (hr : r ∈ w978860 y) : r ∈ O := by
  have h1 : (1 : K) ∈ Submodule.span (w978860 y) (Set.range z) := by
    rw [← SetLike.mem_coe, ← hO]; exact O.one_mem
  have h2 := Submodule.smul_mem _ (⟨r, hr⟩ : w978860 y) h1
  rw [← SetLike.mem_coe, hO]
  simpa [Subalgebra.smul_def] using h2

theorem w702140 (hO : (O : Set K) = Submodule.span (w978860 y) (Set.range z)) {x : K} :
    x ∈ O ↔ ∃ a : Fin g → K, (∀ k, a k ∈ w978860 y) ∧ x = ∑ k, a k * z k := by
  rw [← SetLike.mem_coe, hO, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

end Ring

section Trace
variable (E : w198150) (θ : E.K)

open Classical in
def w960078 (x : E.K) : E.K :=
  if h : x ∈ IntermediateField.adjoin (gen E.y) {θ} then
    ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) ⟨x, h⟩ : gen E.y) : E.K)
  else 0

theorem w461273 (v : IntermediateField.adjoin (gen E.y) {θ}) :
    w960078 E θ v = ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) v : gen E.y) : E.K) := by
  simp [w960078, v.2]

theorem w491228 {g : ℕ} (a w : Fin g → E.K) (ha : ∀ k, a k ∈ gen E.y)
    (hw : ∀ k, w k ∈ IntermediateField.adjoin (gen E.y) {θ}) :
    w960078 E θ (∑ k, a k * w k) = ∑ k, a k * w960078 E θ (w k) := by
  have hmem : ∑ k, a k * w k = ((∑ k, (⟨a k, ha k⟩ : gen E.y) •
      (⟨w k, hw k⟩ : IntermediateField.adjoin (gen E.y) {θ}) : IntermediateField.adjoin (gen E.y) {θ}) : E.K) := by
    push_cast; rfl
  rw [hmem, w461273, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  exact congrArg _ (w461273 E θ ⟨w k, hw k⟩).symm

end Trace


section w891722
variable (E : w198150) {G : ℕ → ℕ}

theorem w239912 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    w960078 E θ v = ∑ j, (((IntermediateField.adjoin.powerBasis hθ).basis.repr
      (v * (IntermediateField.adjoin.powerBasis hθ).basis j) j : gen E.y) : E.K) := by
  classical
  rw [w461273, Algebra.trace_eq_matrix_trace (IntermediateField.adjoin.powerBasis hθ).basis, Matrix.trace]
  push_cast
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]

theorem v723934 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (i : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis i : IntermediateField.adjoin (gen E.y) {θ}) : E.K) =
      θ ^ (i : ℕ) := by
  rw [(IntermediateField.adjoin.powerBasis hθ).basis_eq_pow]
  push_cast
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]

theorem v093863 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    (v : E.K) ∈ Submodule.span (gen E.y)
      (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
  rw [← (IntermediateField.adjoin.powerBasis hθ).basis.sum_repr v]
  push_cast
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [v723934]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem w939408 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ})
    (a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K) (ha : ∀ i, a i ∈ gen E.y)
    (w573381 : (v : E.K) = ∑ i, a i * θ ^ (i : ℕ)) (j : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis.repr v j : gen E.y) : E.K) = a j := by
  have hv' : v = (IntermediateField.adjoin.powerBasis hθ).basis.equivFun.symm fun i => ⟨a i, ha i⟩ := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply, w573381]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [v723934, Algebra.smul_def]
    rfl
  rw [← Module.Basis.equivFun_apply, hv', LinearEquiv.apply_symm_apply]

theorem w975137 (hG : w767388 G) (hS : w991617 G) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {s : ℕ}
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hθs : w854558 s E.y θ)
    (w795580 : (minpoly (gen E.y) θ).natDegree ≤ s) {x : E.K} (hx : x ∈ IntermediateField.adjoin (gen E.y) {θ})
    (hxs : w854558 s E.y x) : w854558 (G^[5] s) E.y (w960078 E θ x) := by
  classical
  obtain ⟨⟨w571516, hR, -, -, -, hSp, -⟩, -⟩ := hS
  have hn : (IntermediateField.adjoin.powerBasis hθ).dim ≤ s := by
    rw [IntermediateField.adjoin.powerBasis_dim]; exact w795580
  have hsG : ∀ i j, i ≤ j → G^[i] s ≤ G^[j] s := fun i j hij => hG.w324033 hij le_rfl
  have w462571 : ∀ j : ℕ, j ≤ s → w854558 (G s) E.y (θ ^ j) := fun j hj => by
    have h := w722959 hR E (w := fun _ : Unit => θ) (fun _ => hθs)
      (w586498 (w766518 () j) hj)
    simpa using h
  have w986095 : ∀ i, w854558 (G s) E.y (E.y i) := (w571516 E s θ θ hθs hθs).2.2.2.2.1
  have w417284 : s ≤ G s := (hG.v269580 s).le
  have w639332 : ∀ j : Fin (IntermediateField.adjoin.powerBasis hθ).dim, ∃ a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K, (∀ i, a i ∈ gen E.y ∧ w854558 (G^[3] s) E.y (a i)) ∧
      x * θ ^ (j : ℕ) = ∑ i, a i * θ ^ (i : ℕ) := fun j => by
    have hxj : w854558 (G^[2] s) E.y (x * θ ^ (j : ℕ)) :=
      (w571516 E (G s) x _ (w968506 hxs w417284) (w462571 j (j.2.le.trans hn))).2.1
    have hfy : E.w889322 (G^[2] s) E.y := ⟨hτ.trans (hsG 0 2 (by norm_num)), hτ.trans (hsG 0 2 (by norm_num)),
      fun i => w968506 (w986095 i) (hsG 1 2 (by norm_num))⟩
    have hfp : E.w889322 (G^[2] s) (fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) :=
      ⟨hτ.trans (hsG 0 2 (by norm_num)), by simpa using hn.trans (hsG 0 2 (by norm_num)),
        fun i => w968506 (w462571 i (i.2.le.trans hn)) (hsG 1 2 (by norm_num))⟩
    have hmem : x * θ ^ (j : ℕ) ∈ Submodule.span (gen E.y) (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
      have := v093863 E hθ (⟨x, hx⟩ * (IntermediateField.adjoin.powerBasis hθ).basis j)
      rwa [MulMemClass.coe_mul, v723934] at this
    obtain ⟨a, ha, hxa⟩ := hSp E (G^[2] s) E.τ (Fin (IntermediateField.adjoin.powerBasis hθ).dim) E.y _ _ hfy hfp hxj hmem
    exact ⟨a, fun i => ⟨(ha i).1, by simpa [Function.iterate_succ_apply'] using (ha i).2⟩, hxa⟩
  choose a ha hxa using w639332
  have w592256 : w960078 E θ x = ∑ j, a j j := by
    have h := w239912 E hθ ⟨x, hx⟩
    simp only at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine w939408 E hθ _ (a j) (fun i => (ha j i).1) ?_ j
    push_cast
    rw [v723934]
    exact hxa j
  rw [w592256]
  have h := w634242 hR E (fun j : Fin (IntermediateField.adjoin.powerBasis hθ).dim => (ha j j).2) (hs1.trans (hG.w016201 3 s))
  refine w968506 h ?_
  rw [show G^[5] s = G (G^[4] s) from Function.iterate_succ_apply' G 4 s]
  refine hG.1 ?_
  rw [Fintype.card_fin]
  exact hG.v707039 le_rfl (hn.trans (hG.w016201 3 s))

end w891722

end w439130.w364882.Order
