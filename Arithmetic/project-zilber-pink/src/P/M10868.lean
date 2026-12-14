import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w038516
open Polynomial Matrix
open scoped Classical

theorem v015178 {n : Type} [Fintype n] [DecidableEq n] (w : n → ℂ[X]) :
    (∃ v : n → ℂ, v ≠ 0 ∧ ∑ j, v j • w j = 0) ↔ ∀ f : n → ℕ, (Matrix.of fun i j => (w j).coeff (f i)).det = 0 := by
  refine ⟨fun ⟨v, a, e⟩ f => Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, a, funext fun i => ?_⟩, fun h => by_contra fun c => ?_⟩
  · simpa [mulVec, dotProduct, mul_comm] using congrArg (coeff · (f i)) e
  have t : ⊤ ≤ Submodule.span ℂ (Set.range fun (t : ℕ) (j : n) => (w j).coeff t) := by
    by_contra l
    obtain ⟨g, w586492, o⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun e => l e.ge)
    refine c ⟨fun j => g fun i => if j = i then 1 else 0, fun z => w586492 (LinearMap.ext fun x => ?_), Polynomial.ext fun t => ?_⟩
    · rw [g.pi_apply_eq_sum_univ]; exact Finset.sum_eq_zero fun j _ => by rw [congrFun z j]; simp
    · have := o (Submodule.subset_span ⟨t, rfl⟩)
      rw [LinearMap.mem_ker, g.pi_apply_eq_sum_univ] at this
      simpa [mul_comm] using this
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ fun (t : ℕ) (j : n) => (w j).coeff t
  have e := ((Module.Basis.mk li (s ▸ t)).indexEquiv (Pi.basisFun ℂ n)).symm
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective))).ne_zero (h (a ∘ e))

theorem v456779 {P : ℂ[X]} (p : P ≠ 0) (k : ℕ) :
    P.roots.toFinset.card ≤ k ↔ ∃ B : ℂ[X], B ≠ 0 ∧ B.natDegree ≤ k ∧ P ∣ B * P.derivative := by
  refine ⟨fun c => ?_, fun ⟨B, b, d, e⟩ => (Finset.card_le_card fun r m => ?_).trans ((Multiset.toFinset_card_le _).trans (B.card_roots'.trans d))⟩
  · have m := monic_prod_X_sub_C (fun x : ℂ => x) P.roots.toFinset
    refine ⟨_, m.ne_zero, by simpa [natDegree_prod_of_monic, monic_X_sub_C] using c, ?_⟩
    by_cases z : P.derivative = 0
    · simp [z]
    refine (IsAlgClosed.splits P).dvd_of_roots_le_roots p (Multiset.le_iff_count.2 fun r => ?_)
    rw [roots_mul (mul_ne_zero m.ne_zero z), roots_prod_X_sub_C, Multiset.count_add, count_roots, count_roots]
    by_cases h : P.IsRoot r
    · rw [derivative_rootMultiplicity_of_root h, Multiset.count_eq_one_of_mem (Finset.nodup _) (by simpa [p] using h)]; omega
    · simp [rootMultiplicity_eq_zero h]
  · have h : P.IsRoot r := by simpa [p] using m
    have z : P.derivative ≠ 0 := fun z => by
      have := eq_C_of_derivative_eq_zero z
      rw [this] at h p; exact not_isRoot_C _ _ (C_ne_zero.1 p) h
    have := rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero b z) e r
    have q := (rootMultiplicity_pos p).2 h
    rw [rootMultiplicity_mul (mul_ne_zero b z), derivative_rootMultiplicity_of_root h] at this
    simpa [b] using (rootMultiplicity_pos b).1 (show 0 < B.rootMultiplicity r by omega)

def w002935 {S : Type} [CommRing S] (k : ℕ) (P P' : S[X]) : Fin (k + 1) ⊕ Fin (k + 1) → S[X] :=
  Sum.elim (fun i => X ^ i.1 * P) fun i => X ^ i.1 * P'

theorem v616128 {P : ℂ[X]} (p : P ≠ 0) (k : ℕ) :
    P.roots.toFinset.card ≤ k ↔ ∃ v : Fin (k + 1) ⊕ Fin (k + 1) → ℂ, v ≠ 0 ∧ ∑ j, v j • w002935 k P P.derivative j = 0 := by
  have s : ∀ v : Fin (k + 1) ⊕ Fin (k + 1) → ℂ, ∑ j, v j • w002935 k P P.derivative j =
      ofFn (k + 1) (v ∘ .inl) * P + ofFn (k + 1) (v ∘ .inr) * P.derivative := fun v => by
    simp [w002935, ofFn_eq_sum_monomial, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]
  simp_rw [v456779 p, s]
  refine ⟨fun ⟨B, b, d, A, e⟩ => ⟨Sum.elim (toFn _ (-A)) (toFn _ B), fun z => b ?_, ?_⟩, fun ⟨v, z, e⟩ => ⟨ofFn (k + 1) (v ∘ .inr), fun b => z ?_,
    Nat.lt_succ_iff.1 (ofFn_natDegree_lt (by omega) _), -ofFn (k + 1) (v ∘ .inl), by linear_combination e⟩⟩
  · rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_iff.2 d), show toFn _ B = 0 from congrArg (· ∘ Sum.inr) z, map_zero]
  · have a : (-A).natDegree ≤ k := by
      by_cases a : A = 0
      · simp [a]
      have := congrArg natDegree e
      have l := natDegree_mul_le (p := B) (q := P.derivative)
      have l' := natDegree_derivative_le P
      rw [natDegree_mul p a] at this
      rw [natDegree_neg]; omega
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_iff.2 d),
      ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_iff.2 a)]
    linear_combination e
  · rw [b, zero_mul, add_zero, mul_eq_zero, or_iff_left p] at e
    have i := fun u => (map_eq_zero_iff (ofFn (R := ℂ) (k + 1)) (injective_ofFn _) (x := u)).1
    exact funext (Sum.forall.2 ⟨congrFun (i _ e), congrFun (i _ b)⟩)

theorem v537254 {S : Type} [CommRing S] {U U' : S[X]} {φ ψ : S →+* ℂ} {k : ℕ} (Z : S → Prop) (z0 : Z 0) (w617143 : ∀ i, Z (U.coeff i))
    (w020316 : ∀ i, Z (U'.coeff i)) (e : (U.map φ).derivative = U'.map φ) (e' : (U.map ψ).derivative = U'.map ψ)
    (h : ∀ M : Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) S, (∀ i j, Z (M i j)) → φ M.det = 0 → ψ M.det = 0)
    (n : U.map φ ≠ 0) (n' : U.map ψ ≠ 0) (c : (U.map φ).roots.toFinset.card ≤ k) : (U.map ψ).roots.toFinset.card ≤ k := by
  have m : ∀ (χ : S →+* ℂ) (f : Fin (k + 1) ⊕ Fin (k + 1) → ℕ), (Matrix.of fun i j => (w002935 k (U.map χ) (U'.map χ) j).coeff (f i)).det =
      χ (Matrix.of fun i j => (w002935 k U U' j).coeff (f i)).det := fun χ f => by
    rw [χ.map_det]; congr 1; ext i j
    rcases j with j | j <;> simp [w002935, coeff_X_pow_mul', apply_ite χ]
  rw [v616128 n, v015178, e] at c
  rw [v616128 n', v015178, e']
  refine fun f => (m _ f).trans (h _ (fun i j => ?_) ((m _ f).symm.trans (c f)))
  rcases j with j | j <;> simp only [w002935, of_apply, Sum.elim_inl, Sum.elim_inr, coeff_X_pow_mul'] <;> split_ifs <;> simp only [*]

end w399838.v999912.w038516
