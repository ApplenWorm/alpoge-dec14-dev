import P.M02216
import P.M35441

set_option autoImplicit false
noncomputable section
namespace w299695.U.w554999
open w810138 Matrix Complex w810138.w994896
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

section
variable {n κ R : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing R] (e : n × Fin j ≃ κ)
def w236842 (R : Type) [CommRing R] : (Fin j → Matrix n n R) →ₐ[R] Matrix κ κ R := .ofLinearMap
  { toFun := fun A => (blockDiagonal A).submatrix e.symm e.symm
    map_add' := fun A B => by rw [blockDiagonal_add]; rfl
    map_smul' := fun c A => by rw [blockDiagonal_smul]; rfl }
  (by show (blockDiagonal 1).submatrix _ _ = 1; rw [blockDiagonal_one, submatrix_one_equiv])
  fun A B => by
    show (blockDiagonal fun k => A k * B k).submatrix _ _ = (blockDiagonal A).submatrix _ _ * (blockDiagonal B).submatrix _ _
    rw [blockDiagonal_mul, submatrix_mul_equiv]
theorem w863049 (A : Fin j → Matrix n n R) (p q : n) (i k : Fin j) :
    w236842 e R A (e (p, i)) (e (q, k)) = if i = k then A i p q else 0 := by
  show blockDiagonal A (e.symm (e _)) (e.symm (e _)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal_apply]
theorem w037137 (A : Fin j → Matrix n n R) : (w236842 e R A)ᵀ = w236842 e R fun i => (A i)ᵀ := by
  show ((blockDiagonal A).submatrix _ _)ᵀ = _
  rw [transpose_submatrix, blockDiagonal_transpose]; rfl
theorem w613309 {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (A : Fin j → Matrix n n R) :
    (w236842 e R A).map f = w236842 e R' fun i => (A i).map f := by
  show ((blockDiagonal A).map f).submatrix e.symm e.symm = _
  rw [blockDiagonal_map _ _ h]; rfl
theorem w783288 : Function.Injective (w236842 e R) := fun A B h => funext fun i => Matrix.ext fun p q => by
  simpa [w863049] using congrFun (congrFun h (e (p, i))) (e (q, i))
theorem w974903 {A : Fin j → Matrix n n R} (h : ∀ i, IsUnit (A i).det) : (w236842 e R A)⁻¹ = w236842 e R fun i => (A i)⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, ← map_one (w236842 e R)]; exact congrArg _ (funext fun i => mul_nonsing_inv _ (h i)))
omit [DecidableEq n] [DecidableEq κ] in
theorem w768854 (x y : κ → R) : x ⬝ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ fun p => y (e (p, i)) := by
  rw [dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right]; rfl
theorem w609784 (A : Fin j → Matrix n n R) (x y : κ → R) :
    x ⬝ᵥ w236842 e R A *ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ A i *ᵥ fun p => y (e (p, i)) := by
  rw [w768854 e]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun p => ?_)
  rw [mulVec, w768854 e, Finset.sum_eq_single i (fun k _ h => by simp [dotProduct, w863049, h.symm]) (by simp)]
  simp [dotProduct, mulVec, w863049]
theorem w711438 {A : Fin j → Matrix n n ℝ} (h : ∀ i, (A i).PosDef) : (w236842 e ℝ A).PosDef := by
  refine .of_dotProduct_mulVec_pos ((w037137 e A).trans (congrArg _ (funext fun i => (h i).1))) fun x hx => ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
  rw [w609784]
  exact Finset.sum_pos' (fun i _ => (h i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ i, (h i).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p, ha⟩)⟩
end

def v357555 (g j : ℕ) : Fin g × Fin j ≃ Fin (j * g) := (Equiv.prodComm _ _).trans finProdFinEquiv
def e2 (g j : ℕ) : w613553 g × Fin j ≃ w613553 (j * g) := (Equiv.sumProdDistrib _ _ _).trans ((v357555 g j).sumCongr (v357555 g j))
abbrev φ (R : Type) [CommRing R] : (Fin j → v460876 g R) →ₐ[R] v460876 (j * g) R := w236842 (e2 g j) R
theorem w083674 (τ : Fin j → w300491 g) : w283160 τ = w236842 (v357555 g j) ℂ τ := rfl
variable {R : Type} [CommRing R]
theorem w219905 (a b c d : Fin j → Matrix (Fin g) (Fin g) R) : φ R (fun i => fromBlocks (a i) (b i) (c i) (d i)) =
    fromBlocks (w236842 (v357555 g j) R a) (w236842 (v357555 g j) R b) (w236842 (v357555 g j) R c) (w236842 (v357555 g j) R d) := by
  ext (x | x) (y | y) <;> rfl
theorem w613836 : φ R (fun _ : Fin j => J (Fin g) R) = J (Fin (j * g)) R :=
  (w219905 0 (-1) 1 0).trans (by rw [map_zero, map_neg, map_one]; rfl)
theorem w505702 (A : Fin j → v460876 g R) : w238469 (φ R A) ↔ ∀ i, w238469 (A i) := by
  rw [w238469, w037137, ← w613836, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (w783288 _), funext_iff]; rfl
theorem w912201 (A : Fin j → v460876 g ℚ) : toR (φ ℚ A) = φ ℝ fun i => toR (A i) := w613309 _ _ Rat.cast_zero A
theorem w419421 {τ : Fin j → w300491 g} (h : ∀ i, τ i ∈ w499241 g) : w283160 τ ∈ w499241 (j * g) :=
  ⟨(w037137 (v357555 g j) τ).trans (congrArg _ (funext fun i => (h i).1)), by rw [w083674, w613309 _ _ zero_im]; exact w711438 _ fun i => (h i).2⟩
theorem w609088 {τ : Fin j → w300491 g} (h : ∀ i, τ i ∈ w499241 g) : w040329 (w283160 τ) = φ ℝ fun i => w040329 (τ i) := by
  refine Eq.trans ?_ (w219905 _ _ _ _).symm
  rw [w040329, w083674, w613309 _ _ zero_im, w613309 _ _ zero_re, w974903 _ fun i => (h i).2.det_pos.ne'.isUnit]
  simp only [← map_mul, ← map_add, ← map_neg]
  rfl
def w754387 (γ : Fin j → w467740 g) : w467740 (j * g) := ⟨φ ℤ fun i => (γ i).1, SymplecticGroup.mem_iff.2 (by
  rw [← w613836, w037137, ← map_mul, ← map_mul]; exact congrArg _ (funext fun i => SymplecticGroup.mem_iff.1 (γ i).2))⟩
theorem w114345 (w079641 : v972529) (γ : Fin j → w467740 g) {τ : Fin j → w300491 g} (h : ∀ i, τ i ∈ w499241 g) :
    v089970 (w754387 γ).1 (w283160 τ) = w283160 fun i => v089970 (γ i).1 (τ i) := by
  have e : (w754387 γ).1.map (Int.cast : ℤ → ℂ) = _ := (w613309 _ _ Int.cast_zero _).trans
    ((congrArg _ (funext fun i => (fromBlocks_toBlocks _).symm)).trans (w219905 _ _ _ _))
  rw [v089970, den, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, w083674, w083674]
  simp only [← map_mul, ← map_add]
  rw [w974903, ← map_mul]
  · rfl
  · exact fun i => (((w079641 g).2.1 (γ i)).2 _ (h i)).1.isUnit
theorem w978808 {κ : Type} (j : ℕ) (f : Fin j → κ → ℂ) (h : ∀ i, Summable fun k => ‖f i k‖) :
    (Summable fun n : Fin j → κ => ‖∏ i, f i (n i)‖) ∧ ∑' n : Fin j → κ, ∏ i, f i (n i) = ∏ i, ∑' k, f i k := by
  induction j with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    rw [← (Fin.consEquiv fun _ => κ).summable_iff, ← (Fin.consEquiv fun _ => κ).tsum_eq, Fin.prod_univ_succ, ← b,
      tsum_mul_tsum_of_summable_norm (h 0) a]
    have e : ∀ x : κ × (Fin j → κ), f 0 x.1 * ∏ i : Fin j, f i.succ (x.2 i) = ∏ i, f i (Fin.consEquiv (fun _ => κ) x i) :=
      fun x => by rw [Fin.prod_univ_succ]; rfl
    have s := Summable.mul_norm (f := f 0) (g := fun n : Fin j → κ => ∏ i : Fin j, f i.succ (n i)) (h 0) a
    exact ⟨s.congr fun x => congrArg norm (e x), tsum_congr fun x => (e x).symm⟩
theorem w467128 {τ : Fin j → w300491 g} (h : ∀ i, τ i ∈ w499241 g) (y : w613553 (j * g) → ℂ) :
    w864701 (w283160 τ) y = ∏ i, w864701 (τ i) (y ∘ Sum.map (v276258 i) (v276258 i)) := by
  refine Eq.trans ?_ (w978808 j _ fun i => w942234 (h i) _).2
  rw [← ((finProdFinEquiv.symm.arrowCongr (Equiv.refl ℤ)).trans (Equiv.curry _ _ _)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [term, w083674, w609784, w768854 (v357555 g j), w768854 (v357555 g j) (y ∘ .inr), Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ex, Finset.mul_sum, exp_sum]
  rfl

theorem w683382 (w079641 : v972529) : w554999 := fun _ _ => ⟨fun _ h => ⟨w419421 h, fun M c => by
    simp only [w814753, w416130]; exact w467128 h _⟩,
  ⟨fun R _ => φ R, fun _ _ => ⟨w783288 _, w505702⟩, w912201, fun _ => w609088⟩, fun γ => ⟨w754387 γ, fun _ => w114345 w079641 γ⟩⟩

theorem w990276 (𝔩 : Lie g) (Y : v460876 g ℝ) : Y ∈ w398963 𝔩 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      convert 𝔩.smul_mem (l 1) hA using 1
      ext a b
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ a b => intro l; rw [Matrix.map_add _ (map_add l)]; exact add_mem (a l) (b l)
    | smul c x _ a => exact fun l => a (l.comp (LinearMap.mulLeft ℚ c))
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    have e : Y = ∑ k ∈ Finset.univ.biUnion fun q : w613553 g × w613553 g => (b.repr (Y q.1 q.2)).support, b k • toR (Y.map (b.coord k)) := by
      ext p q
      conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun q : w613553 g × w613553 g => (b.repr (Y q.1 q.2)).support) (Finset.mem_univ (p, q)))
        (fun i a => a • b i) fun _ _ => zero_smul _ _]
      simp only [Matrix.sum_apply, Matrix.smul_apply, toR, map_apply, smul_eq_mul, Rat.smul_def, mul_comm]
      rfl
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
theorem w627527 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : w398963 𝔩 ≤ w398963 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem w345341 (𝔩 : Lie g) (A : v460876 g ℚ) (h : A ∈ 𝔩) : toR A ∈ w398963 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem w894610 {τ : Fin j → w300491 g} (h : ∀ i, τ i ∈ w499241 g) (Y : Fin j → v460876 g ℝ) :
    φ ℝ Y ∈ v034485 (w283160 τ) ↔ ∀ i, Y i ∈ v034485 (τ i) := by
  show w040329 (w283160 τ) * φ ℝ Y + φ ℝ Y * w040329 (w283160 τ) = 0 ↔ _
  rw [w609088 h, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (w783288 _), funext_iff]; rfl

end w299695.U.w554999
