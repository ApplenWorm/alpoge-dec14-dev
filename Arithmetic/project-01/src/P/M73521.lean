import Mathlib
set_option autoImplicit false

namespace w675311.B.w588463
open MvPolynomial Set Matrix
variable {k A L σ T : Type} [Field k] [CommRing A] [Field L] [Algebra k L]

theorem w958323 (δ : Derivation k L L) {W : Set L} (t : IntermediateField.adjoin k W = ⊤) (h : ∀ w ∈ W, δ w = 0) (z : L) : δ z = 0 := by
  obtain ⟨r, a, s, b, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (t.ge (IntermediateField.mem_top (x := z)))
  rw [δ.leibniz_div, show δ r = 0 from Derivation.eqOn_adjoin (D2 := 0) h a, show δ s = 0 from Derivation.eqOn_adjoin (D2 := 0) h b]
  simp
theorem v791575 {O : ValuationSubring L} {w : L} (h : O.valuation w = 1) : w ≠ 0 ∧ w⁻¹ ∈ O :=
  ⟨(map_ne_zero O.valuation).1 (h.trans_ne one_ne_zero), (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
theorem fin {O : ValuationSubring L} {g w : L} {m : ℕ} (n : w ≠ 0) (h : g / w ^ m ∈ O) : O.valuation g ≤ O.valuation w ^ m := by
  rwa [← O.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 n)) m)] at h
variable [Fintype σ] [DecidableEq σ]
theorem w951576 (δ : Derivation k L L) (φ : A →+* L) {x : σ → L} (hφ : ∀ c, δ (φ c) = 0) {c : ℕ} (F : Fin c → MvPolynomial σ A) (κ : Fin c → σ) (hF : ∀ i, eval₂ φ x (F i) = 0)
    (n : eval₂ φ x (Matrix.of fun i j => pderiv (κ j) (F i)).det ≠ 0) (off : ∀ j, j ∉ range κ → δ (x j) = 0) (j : σ) : δ (x j) = 0 := by
  have ch : ∀ f, δ (eval₂ φ x f) = ∑ j, eval₂ φ x (pderiv j f) * δ (x j) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => simp [hφ]
    | add p q a b => simp [a, b, add_mul, Finset.sum_add_distrib]
    | mul_X p j a => simp [a, add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_assoc, apply_ite]
  have inj : Function.Injective κ := fun i j u => by_contra fun s => n (by rw [det_zero_of_column_eq s fun r => by simp [u], eval₂_zero])
  refine (em _).elim (fun ⟨a, e⟩ => e ▸ congrFun (eq_zero_of_mulVec_eq_zero (v := fun a => δ (x (κ a))) (((eval₂Hom φ x).map_det _).symm.trans_ne n) (funext fun i => ?_)) a) (off j)
  have u := ch (F i)
  rw [hF, map_zero, ← Finset.sum_add_sum_compl (Finset.univ.image κ), Finset.sum_image fun _ _ _ _ h => inj h, Finset.sum_eq_zero (s := _ᶜ) fun j m => by
    rw [off j fun ⟨r, v⟩ => Finset.mem_compl.1 m (Finset.mem_image.2 ⟨r, Finset.mem_univ _, v⟩), mul_zero], add_zero] at u
  exact u.symm
theorem w614634 (D : σ → Derivation k L L) {η z : σ → L} (du : ∀ a b, D a (η b) = if a = b then 1 else 0)
    (h : ∀ δ : Derivation k L L, (∀ w, (∀ u, D u w = 0) → δ w = 0) → (∀ v, δ (z v) = 0) → ∀ w, δ w = 0) : (Matrix.of fun u v => D u (z v)).det ≠ 0 := fun e => by
  obtain ⟨c, c0, q⟩ := exists_vecMul_eq_zero_iff.2 e
  have s : ∀ w, (∑ u, c u • D u) w = ∑ u, c u * D u w := fun w => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := L) (M := L)) (fun u => c u • D u) Finset.univ) w).trans (Finset.sum_apply _ _ _)
  refine c0 (funext fun u => ?_)
  simpa [s, du] using h (∑ u, c u • D u) (fun w p => by simp [s, p]) (fun v => (s _).trans (congrFun q v)) (η u)
theorem w093941 [Fintype T] [DecidableEq T] (M : Matrix (T ⊕ σ) (T ⊕ σ) L) (h : ∀ a v, M a (.inl v) = if a = .inl v then 1 else 0) : M.det = (Matrix.of fun u v => M (.inr u) (.inr v)).det := by
  have e : M = fromBlocks 1 M.toBlocks₁₂ 0 (Matrix.of fun u v => M (.inr u) (.inr v)) := by
    ext (a | a) (b | b)
    · simp [h, Matrix.one_apply]
    · rfl
    · simp [h]
    · rfl
  exact (congrArg det e).trans (by rw [det_fromBlocks_zero₂₁, det_one, one_mul])
end w675311.B.w588463
