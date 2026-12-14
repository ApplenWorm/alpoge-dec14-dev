import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w399838.w891873
open Matrix MvPolynomial
open scoped Classical
variable {k σ τ ρ ι κ : Type} [CommRing k] {a b n : ℕ}

def w879198 (a : ℕ) (A : Matrix ρ ι k) : Prop := ∀ r (f : Fin r → ρ) (g : Fin r → ι), (A.submatrix f g).det ≠ 0 → r ≤ a
theorem w237065 [Fintype ρ] (h : Fintype.card ρ ≤ a) (A : Matrix ρ ι k) : w879198 a A := fun r f _ z => ((Fintype.card_fin r).ge.trans
  (Fintype.card_le_of_injective f fun _ _ e => by_contra fun c => z (det_zero_of_row_eq c (funext fun _ => by simp [e])))).trans h
theorem w537181 [Fintype ι] (h : Fintype.card ι ≤ a) (A : Matrix ρ ι k) : w879198 a A := fun r _ g z => ((Fintype.card_fin r).ge.trans
  (Fintype.card_le_of_injective g fun _ _ e => by_contra fun c => z (det_zero_of_column_eq c fun _ => by simp [e]))).trans h
theorem v015178 [IsDomain k] [Fintype ι] {A : Matrix ρ ι k} (h : w879198 a A) : ∃ r ≤ a, ∃ (f : Fin r → ρ) (g : Fin r → ι),
    (A.submatrix f g).det ≠ 0 ∧ ∀ z, A.submatrix f id *ᵥ z = 0 → A *ᵥ z = 0 := by
  let P r := ∃ (f : Fin r → ρ) (g : Fin r → ι), (A.submatrix f g).det ≠ 0
  obtain ⟨f, g, z⟩ := Nat.findGreatest_spec (P := P) a.zero_le ⟨Fin.elim0, Fin.elim0, by simp⟩
  refine ⟨_, Nat.findGreatest_le a, f, g, z, fun x e => funext fun i => (mul_eq_zero.1 ?_).resolve_right z⟩
  have hc : ∀ j, ∑ l, (-1) ^ l.1 * (A.submatrix (Fin.cons i f ∘ l.succAbove) g).det * A (Fin.cons (α := fun _ => ρ) i f l) j = 0 := fun j =>
    (Finset.sum_congr rfl fun l _ => mul_right_comm _ _ _).trans ((det_succ_column_zero (A.submatrix (Fin.cons i f) (Fin.cons j g))).symm.trans
      (by_contra fun c => Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) (h _ _ _ c) ⟨_, _, c⟩))
  have : ∑ l, (-1) ^ l.1 * (A.submatrix (Fin.cons i f ∘ l.succAbove) g).det * (A *ᵥ x) (Fin.cons (α := fun _ => ρ) i f l) = 0 := by
    simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]
  simp only [Fin.sum_univ_succ, Fin.cons_succ, show ∀ l, (A *ᵥ x) (f l) = 0 from congrFun e, mul_zero, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul] at this
  exact (mul_comm _ _).trans this
def w779333 (a : ℕ) (A : Matrix ρ ι (MvPolynomial σ k)) : Prop := ∀ i j, (A i j).totalDegree ≤ a
section
variable {A A' : Matrix ρ ι (MvPolynomial σ k)} {B : Matrix ι κ (MvPolynomial σ k)} {x : MvPolynomial σ k}
theorem w779333.mono (h : w779333 a A) (l : a ≤ b) : w779333 b A := fun i j => (h i j).trans l
theorem w779333.v121055 (h : w779333 a A) (h' : w779333 a A') : w779333 a (A - A') := fun i j => (totalDegree_sub _ _).trans (max_le (h i j) (h' i j))
theorem w779333.smul (h : w779333 a A) (l : x.totalDegree ≤ b) : w779333 (b + a) (x • A) := fun i j => (totalDegree_mul _ _).trans (add_le_add l (h i j))
theorem w779333.v481252 [Fintype ι] (h : w779333 a A) {y : ι → _} (h' : ∀ j, (y j).totalDegree ≤ b) (i) : ((A *ᵥ y) i).totalDegree ≤ a + b :=
  totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (add_le_add (h i l) (h' l))
theorem w779333.mul [Fintype ι] (h : w779333 a A) (h' : w779333 b B) : w779333 (a + b) (A * B) := fun i j => h.v481252 (fun l => h' l j) i
theorem w770000 [DecidableEq ι] : w779333 0 (1 : Matrix ι ι (MvPolynomial σ k)) := fun i j => by rw [one_apply]; split_ifs <;> simp
theorem w779333.det {M : Matrix (Fin n) (Fin n) (MvPolynomial σ k)} (h : w779333 a M) : M.det.totalDegree ≤ n * a := by
  rw [det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : k →+* MvPolynomial σ k), totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => h _ i).trans (by simp))
theorem w779333.v179057 {M : Matrix (Fin n) (Fin n) (MvPolynomial σ k)} (h : w779333 a M) : w779333 (n * a) M.adjugate := fun i j => by
  rw [adjugate_apply]
  exact w779333.det fun i' j' => by rw [updateRow_apply, Pi.single_apply]; split_ifs <;> simp [h i' j']
end
theorem w754562 {g : σ → MvPolynomial τ k} (h : ∀ i, (g i).totalDegree ≤ b) (p : MvPolynomial σ k) :
    (aeval g p).totalDegree ≤ p.totalDegree * b := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m q => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine ((totalDegree_finsetProd _ _).trans ?_).trans (Nat.mul_le_mul_right b (le_totalDegree q))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))
def w943200 (a : ℕ) (p : Polynomial (MvPolynomial σ k)) : Prop := p.natDegree ≤ a ∧ ∀ l, (p.coeff l).totalDegree ≤ a
theorem w943200.mono {p : Polynomial (MvPolynomial σ k)} (h : w943200 a p) (l : a ≤ b) : w943200 b p := ⟨h.1.trans l, fun i => (h.2 i).trans l⟩
theorem w145191 (p : MvPolynomial (Fin (n + 1)) k) : w943200 p.totalDegree (finSuccEquiv k n p) :=
  ⟨(natDegree_finSuccEquiv p).trans_le (degreeOf_le_totalDegree p 0), fun l => (eq_or_ne _ 0).elim (fun z => by simp [z])
    fun z => le_self_add.trans (totalDegree_coeff_finSuccEquiv_add_le p l z)⟩
theorem w198042 {p : MvPolynomial (Fin (n + 1)) k} (h : w943200 a (finSuccEquiv k n p)) : p.totalDegree ≤ 2 * a := Finset.sup_le fun m q => by
  rw [← m.cons_tail, Finsupp.sum_cons, two_mul]
  exact add_le_add ((monomial_le_degreeOf 0 q).trans ((natDegree_finSuccEquiv p).ge.trans h.1))
    ((le_totalDegree (mem_support_coeff_finSuccEquiv.2 (m.cons_tail.symm ▸ q))).trans (h.2 (m 0)))
def v156606 (e : ℕ) (c : k) : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  aeval (Fin.cons (X 0) fun i => C c * X 0 ^ e ^ (i.1 + 1) + X i.succ)
theorem w222008 (e : ℕ) {c c' : k} (h : c + c' = 0) : (v156606 (n := n) e c).comp (v156606 e c') = .id _ _ := algHom_ext (Fin.cases (by simp [v156606]) fun i => by
  simp [v156606, eq_neg_of_add_eq_zero_left h])
theorem w938581 [Nontrivial k] (e : ℕ) (c : k) (p : MvPolynomial (Fin (n + 1)) k) : (v156606 (e + 1) c p).totalDegree ≤ p.totalDegree * (e + 1) ^ n :=
  have o := Nat.one_le_pow' n e
  w754562 (Fin.cases (by simpa using o) fun i => (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by
    simpa using Nat.pow_le_pow_right e.succ_pos i.2)) (by simpa using o))) p
theorem w269440 {Δ : Polynomial (MvPolynomial σ k)} (m : Δ.Monic) (d : w943200 b Δ) : ∀ n e (p : Polynomial _), p.natDegree ≤ n →
    (∀ l, (p.coeff l).totalDegree ≤ e) → ∃ g, (p - Δ * g).natDegree ≤ b ∧ g.natDegree ≤ n ∧ ∀ l, (g.coeff l).totalDegree ≤ e + n * b
  | 0, _, _, h, _ => ⟨0, by simp [Nat.le_zero.1 h], by simp, by simp⟩
  | n + 1, e, p, h, q => by
    obtain o | o := le_total (n + 1) Δ.natDegree
    · exact ⟨0, by simpa using h.trans (o.trans d.1), by simp, by simp⟩
    obtain ⟨j, o⟩ := Nat.exists_eq_add_of_le o
    obtain ⟨g, g1, g2, w731638⟩ := w269440 m d n (e + b) (p - Δ * .monomial j (p.coeff (n + 1))) (Polynomial.natDegree_le_pred
      ((Polynomial.natDegree_sub_le _ _).trans (max_le h (Polynomial.natDegree_mul_le.trans (o ▸ add_le_add le_rfl (Polynomial.natDegree_monomial_le _)))))
      (by rw [Polynomial.coeff_sub, o, Polynomial.coeff_mul_monomial, m.coeff_natDegree, one_mul, sub_self])) fun l => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_mul]
        refine (totalDegree_sub _ _).trans (max_le ((q l).trans le_self_add) (totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_))
        rw [Polynomial.coeff_monomial, add_comm]
        exact add_le_add (by split_ifs <;> simp [q]) (d.2 _)
    refine ⟨_, by rwa [sub_sub, ← mul_add] at g1, (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_monomial_le _).trans
      (by omega)) (g2.trans n.le_succ)), fun l => ?_⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial]
    exact (totalDegree_add _ _).trans (max_le (by split_ifs; exacts [(q _).trans le_self_add, by simp]) ((w731638 l).trans_eq (by ring)))
section
open Polynomial
variable [Fintype ι] {A : Matrix ρ ι (Polynomial k)} {y : ι → Polynomial k}
theorem v253188 (h : ∀ i j, (A i j).natDegree ≤ a) (l : ∀ j, (y j).natDegree ≤ b) (i) : ((A *ᵥ y) i).natDegree ≤ a + b :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans (add_le_add (h i j) (l j))
theorem v040221 [IsDomain k] [Fintype ρ] {B : Matrix ι ρ (Polynomial k)} {Δ : Polynomial k} (m : Δ.Monic) (h : ∀ i j, (A i j).natDegree ≤ a)
    (q : ∀ i j, (B i j).natDegree ≤ a) (d : Δ.natDegree ≤ a) (l : ∀ i, ((A *ᵥ y) i).natDegree ≤ a) :
    ∃ u : ι → Polynomial k, ∀ j, (y j - (Δ * u j - (B *ᵥ A *ᵥ u) j)).natDegree ≤ 2 * a := by
  obtain ⟨u, r, rfl, s⟩ : ∃ u r : ι → Polynomial k, y = Δ • u + r ∧ ∀ j, (r j).natDegree ≤ Δ.natDegree := ⟨fun j => y j /ₘ Δ, fun j => y j %ₘ Δ,
    funext fun j => (modByMonic_add_div (y j) Δ).symm.trans (add_comm _ _), fun j => natDegree_modByMonic_le _ m⟩
  refine ⟨u, fun j => ?_⟩
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_sub_cancel, two_mul]
  refine (natDegree_add_le _ _).trans (max_le ((s j).trans (d.trans le_self_add)) (v253188 q (fun i => ?_) j))
  obtain z | z := eq_or_ne ((A *ᵥ u) i) 0
  · simp [z]
  have := (natDegree_sub_le _ _).trans (max_le ((l i).trans le_self_add) (v253188 h s i))
  rw [mulVec_add, Pi.add_apply, add_sub_cancel_right, mulVec_smul, Pi.smul_apply, smul_eq_mul, natDegree_mul m.ne_zero z] at this
  omega
end
variable {k : Type} [Field k]
theorem w683317 {Δ : MvPolynomial (Fin (n + 1)) k} (z : Δ ≠ 0) (d : Δ.totalDegree ≤ b) :
    ∃ ψ : MvPolynomial (Fin (n + 1)) k ≃+* Polynomial (MvPolynomial (Fin n) k), (∀ p, w943200 (p.totalDegree * (b + 1) ^ n) (ψ p)) ∧
      (∀ a p, w943200 a p → (ψ.symm p).totalDegree ≤ 2 * a * (b + 1) ^ n) ∧ ∃ c, (ψ (C c * Δ)).Monic := by
  obtain ⟨ψ, h1, h2⟩ : ∃ ψ : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k),
      (∀ p, ψ p = finSuccEquiv k n (v156606 (b + 1) 1 p)) ∧ ∀ p, ψ.symm p = v156606 (b + 1) (-1) ((finSuccEquiv k n).symm p) :=
    ⟨(AlgEquiv.ofAlgHom _ _ (w222008 (b + 1) (add_neg_cancel 1)) (w222008 _ (neg_add_cancel 1))).trans _, fun _ => AlgEquiv.trans_apply _ _ _,
      fun _ => AlgEquiv.symm_trans_apply _ _ _⟩
  refine ⟨ψ.toRingEquiv, fun p => show w943200 _ (ψ p) from h1 p ▸ (w145191 _).mono (w938581 b 1 p), fun a p h => (congrArg _ (h2 p)).trans_le
    ((w938581 b (-1) _).trans (Nat.mul_le_mul_right _ (w198042 (by rwa [AlgEquiv.apply_symm_apply])))), ?_⟩
  have x : ∀ i, (ψ (X i)).Monic ∧ (ψ (X i)).natDegree = (b + 1) ^ i.1 := Fin.cases (by simp [h1, v156606, finSuccEquiv_X_zero]) fun i => by
    rw [show ψ (X i.succ) = .X ^ (b + 1) ^ (i.1 + 1) + .C (X i) by simp [h1, v156606, finSuccEquiv_X_zero, finSuccEquiv_X_succ]]
    exact ⟨Polynomial.monic_X_pow_add_C _ (by positivity), Polynomial.natDegree_X_pow_add_C⟩
  have y : ∀ m : Fin (n + 1) →₀ ℕ, (∏ i, ψ (X i) ^ m i).Monic ∧ (∏ i, ψ (X i) ^ m i).natDegree = ∑ i, m i * (b + 1) ^ i.1 := fun m =>
    ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => (x i).1.pow _, by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (x i).1.pow _]; simp only [(x _).1.natDegree_pow, (x _).2]⟩
  obtain ⟨m, q, t⟩ := Δ.support.exists_max_image (fun m => ∑ i, m i * (b + 1) ^ i.1) (support_nonempty.2 z)
  have e : ψ Δ = ∑ m ∈ Δ.support, .C (C (Δ.coeff m)) * ∏ i, ψ (X i) ^ m i :=
    (DFunLike.congr_fun (aeval_unique ψ.toAlgHom) Δ).trans (eval₂_eq' _ _ _)
  have l : ∀ m ∈ Δ.support, ∀ i, m i < b + 1 := fun m q i => Nat.lt_succ_of_le
    ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans d))
  refine ⟨(Δ.coeff m)⁻¹, ?_⟩
  change (ψ _).Monic
  rw [map_mul, show ψ (C _) = .C (C _) from ψ.commutes _]
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ ((Polynomial.natDegree_C_mul_le _ _).trans (e.symm ▸
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m' q' => (Polynomial.natDegree_C_mul_le _ _).trans ((y m').2.trans_le (t m' q')))) ?_
  rw [Polynomial.coeff_C_mul, e, Polynomial.finset_sum_coeff, Finset.sum_eq_single m (fun m' q' c => ?_) (absurd q), Polynomial.coeff_C_mul,
    ← (y m).2, (y m).1.coeff_natDegree, mul_one, ← map_mul, inv_mul_cancel₀ (mem_support_iff.1 q), map_one]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt ((y m').2.trans_lt ((t m' q').lt_of_ne fun o => c (Finsupp.ext fun i =>
    congrArg Fin.val (congrFun (finFunctionFinEquiv.injective (a₁ := fun i => ⟨m' i, l m' q' i⟩) (a₂ := fun i => ⟨m i, l m q i⟩)
      (Fin.ext (by simpa only [finFunctionFinEquiv_apply] using o))) i)))), mul_zero]

def hb : ℕ → ℕ → ℕ
  | 0, s => s
  | n + 1, s => 2 * hb n (8 * (((s + 1) ^ 2) ^ (s + 1)) ^ 4) ^ 3
theorem w762649 : ∀ n s, s ≤ hb n s
  | 0, _ => le_rfl
  | n + 1, s => ((((s.le_succ.trans (Nat.le_self_pow two_ne_zero _)).trans (Nat.le_self_pow s.succ_ne_zero _)).trans (Nat.le_self_pow four_ne_zero _)).trans
      ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (w762649 n _))).trans ((Nat.le_self_pow three_ne_zero _).trans (Nat.le_mul_of_pos_left _ two_pos))
theorem w423948 : ∀ n s t, s ≤ t → 16 ≤ t → hb n s ≤ (2 ^ ·)^[3 * n] t
  | 0, _, _, h, _ => h
  | n + 1, s, t, h, l => by
    have a : ∀ t, 16 ≤ t → 2 * t ^ 3 ≤ 2 ^ t := fun t l => Nat.le_induction (by norm_num) (fun t l i => by
      rw [pow_succ 2]; nlinarith [Nat.mul_le_mul_right (t * t) l]) t l
    have b : ∀ m t, t ≤ (2 ^ ·)^[m] t := fun m t => Function.id_le_iterate_of_id_le (f := (2 ^ ·)) (fun _ => Nat.lt_two_pow_self.le) m t
    rw [hb, show 3 * (n + 1) = 1 + (3 * n + 2) by ring, Function.iterate_add_apply, Function.iterate_add_apply]
    refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (w423948 n _ _ ?_ (l.trans (b 2 t))) 3)).trans (a _ (l.trans ((b 2 t).trans (b _ _))))
    calc _ ≤ 2 ^ 3 * (((2 ^ s) ^ 2) ^ (s + 1)) ^ 4 := by gcongr; exacts [le_rfl, Nat.lt_two_pow_self]
      _ ≤ 2 ^ 2 ^ t := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (.trans (by nlinarith [Nat.mul_le_mul_right (t * t) l, Nat.mul_le_mul h h]) (a t l))
theorem w317913 {n s R : ℕ} (h : n ≤ R) (h' : s ≤ R) (l : 16 ≤ R) : hb n s ≤ ack 5 R := by
  have a : ∀ m, (2 ^ ·)^[m] R ≤ ack 4 (R + m) := fun m => Nat.rec (lt_ack_right 4 R).le (fun m i => by
    rw [Function.iterate_succ_apply', Nat.add_succ, ack_succ_succ, ack_three, pow_add]
    refine (Nat.pow_le_pow_right two_pos i).trans ?_
    generalize ack (3 + 1) (R + m) = x
    have := Nat.one_le_two_pow (n := x)
    omega) m
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show R ≠ 0 by omega)
  refine ((w423948 n s _ h' l).trans (a _)).trans ((ack_mono_right 4 (.trans ?_ (ack_mono_left R (show 3 ≤ 5 by norm_num)))).trans_eq (ack_succ_succ 4 R).symm)
  have := R.lt_two_pow_self
  simp only [ack_three, pow_add]; omega
def w943703 {k : Type} [CommRing k] [Fintype ι] (A : Matrix ρ ι (MvPolynomial σ k)) (a : ℕ) : Set (ι → MvPolynomial σ k) :=
  {z | A *ᵥ z = 0 ∧ ∀ j, (z j).totalDegree ≤ a}
theorem w232604 {n s : ℕ} (h : n + 1 ≤ s) : (s * s + s + 1) * (s * s + 1) ^ n ≤ ((s + 1) ^ 2) ^ (s + 1) :=
  (Nat.mul_le_mul (by nlinarith) ((Nat.pow_le_pow_left (by nlinarith) n).trans (Nat.pow_le_pow_right (by positivity) (by omega)))).trans_eq
    (pow_succ' _ s).symm
theorem w006725 {s r E T β : ℕ} (d : ℕ) (h : (s * s + s + 1) * E ≤ T) (e : 1 ≤ E) (l : r ≤ s) (b : 8 * T ^ 4 ≤ β) : E ≤ T ∧ s * s + s + 1 ≤ T ∧ T ≤ T ^ 4 ∧
    (s * s + 2 * (d * T + d * T * T) * T) * T ≤ 4 * T ^ 4 * (d + 1) ∧ r * (3 * T + 1) ≤ 8 * T ^ 4 ∧ d ≤ s * s + 2 * (d * T + d * T * T) * T ∧
    β ≤ β ^ 3 ∧ 2 * β * T ≤ 2 * β ^ 3 ∧ 4 * T ^ 4 * (d + 1) + 1 ≤ β * (d + 1) := by
  have w823203 : s * s + s + 1 ≤ T := by nlinarith
  have w748634 : T ≤ T ^ 4 := Nat.le_self_pow four_ne_zero T
  have w874698 : T ^ 2 ≤ T ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w583709 : β ^ 2 ≤ β ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w673434 := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (show 0 < T by omega) (show 3 ≤ 4 by norm_num))
  exact ⟨by nlinarith, w823203, w748634, by nlinarith [Nat.mul_le_mul_right T (show s * s ≤ T by omega)],
    by nlinarith [Nat.mul_le_mul (show r ≤ T by omega) (show 3 * T + 1 ≤ 4 * T by omega)],
    by nlinarith [Nat.zero_le (d * T * T * T), Nat.mul_le_mul_left d (Nat.one_le_pow 2 T (by omega))], Nat.le_self_pow three_ne_zero β,
    by nlinarith [Nat.mul_le_mul_left β (show T ≤ β by omega)], by nlinarith [Nat.mul_le_mul_right (d + 1) (show 4 * T ^ 4 + 1 ≤ β by omega)]⟩
set_option maxHeartbeats 800000 in
theorem w012868 (n : ℕ) : ∀ (s d : ℕ) {ρ ι : Type} [Fintype ι] (A : Matrix ρ ι (MvPolynomial (Fin n) k)) (y : ι → _), n ≤ s → w879198 s A → w779333 s A →
    (∀ i, ((A *ᵥ y) i).totalDegree ≤ d) → ∃ y₀, (∀ j, (y₀ j).totalDegree ≤ hb n s * (d + 1)) ∧
      y - y₀ ∈ Submodule.span (MvPolynomial (Fin n) k) (w943703 A (hb n s)) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ y _ _ _ _ => ⟨y, fun j => by rw [eq_C_of_isEmpty (y j)]; simp, by simp⟩
  | succ n ih =>
    intro s d ρ ι _ A₀ y₀ h1 h2 h3 h4
    obtain ⟨r, w398963, f₀, g₀, z, ke⟩ := v015178 h2
    have l : w779333 s (A₀.submatrix f₀ g₀) := fun _ _ => h3 _ _
    have l' := Nat.mul_le_mul_right s w398963
    obtain ⟨ψ, p1, p2, c, m⟩ := w683317 z (l.det.trans l')
    obtain ⟨Δ, B, m, d1, q, e⟩ : ∃ (Δ : MvPolynomial (Fin (n + 1)) k) (B : Matrix ι (Fin r) (MvPolynomial (Fin (n + 1)) k)), (ψ Δ).Monic ∧
        Δ.totalDegree ≤ s * s ∧ w779333 (s * s) B ∧ A₀.submatrix f₀ id * B = Δ • 1 := ⟨_, _, m, (totalDegree_mul _ _).trans (by simpa using l.det.trans l'),
      ((w779333.mul (a := 0) (A := (1 : Matrix ι ι _).submatrix id g₀) (fun i j => w770000 i (g₀ j)) l.v179057).smul (totalDegree_C c).le).mono (by omega), by
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one, mul_adjugate, smul_smul]⟩
    replace h3 : w779333 s (A₀.submatrix f₀ id) := fun _ _ => h3 _ _
    replace h4 : ∀ i, ((A₀.submatrix f₀ id *ᵥ y₀) i).totalDegree ≤ d := fun i => h4 (f₀ i)
    generalize A₀.submatrix f₀ id = A at ke h3 h4 e
    have t1 := w232604 h1
    have t0 := Nat.one_le_pow' n (s * s)
    rw [hb]
    generalize ((s + 1) ^ 2) ^ (s + 1) = T, (s * s + 1) ^ n = E at p1 p2 t1 t0
    have w277002 := w762649 n (8 * T ^ 4)
    replace ih := @ih (8 * T ^ 4) (4 * T ^ 4 * (d + 1))
    generalize hb n (8 * T ^ 4) = β at ih w277002
    obtain ⟨t2, w823203, w748634, w673434, w105799, t8, w747348, w583709, w462446⟩ := w006725 d t1 t0 w398963 w277002
    have w042049 : ∀ p, p.totalDegree ≤ s * s + s → w943200 T (ψ p) := fun p h => (p1 p).mono ((Nat.mul_le_mul_right _ (h.trans (Nat.le_succ _))).trans t1)
    have mv : ∀ {ρ ι : Type} [Fintype ι] (A : Matrix ρ ι _) y, A.map ψ *ᵥ (ψ ∘ y) = ψ ∘ (A *ᵥ y) := fun A y =>
      funext fun i => (ψ.toRingHom.map_mulVec A y i).symm
    have a1 := fun i j => w042049 _ ((h3 i j).trans le_add_self)
    choose g g1 g2 w731638 using fun i => have := (p1 _).mono (Nat.mul_le_mul (h4 i) t2); w269440 m (w042049 _ (d1.trans le_self_add)) _ _ _ this.1 this.2
    replace g2 := fun i => (p2 _ _ ⟨(g2 i).trans le_self_add, w731638 i⟩).trans (Nat.mul_le_mul_left _ t2)
    obtain ⟨g, rfl⟩ := ψ.surjective.comp_left g
    obtain ⟨y, rfl⟩ : ∃ y, y₀ = y + B *ᵥ g := ⟨_, (sub_add_cancel _ _).symm⟩
    have w223984 : ∀ i, (A *ᵥ y) i = (A *ᵥ (y + B *ᵥ g)) i - Δ * g i := fun i => by simp [mulVec_add, e, smul_mulVec]
    simp only [Function.comp_apply, RingEquiv.symm_apply_apply, ← map_mul, ← map_sub, ← w223984] at g1 g2
    obtain ⟨u, o⟩ := v040221 (A := A.map ψ) (B := B.map ψ) (y := ψ ∘ y) m (fun i j => (a1 i j).1) (fun i j => (w042049 _ ((q i j).trans le_self_add)).1)
      (w042049 _ (d1.trans le_self_add)).1 fun i => mv A y ▸ g1 i
    obtain ⟨u, rfl⟩ := ψ.surjective.comp_left u
    obtain ⟨P, p, e, o⟩ : ∃ P : Matrix ι ι _, w779333 (s * s + s) P ∧ A * P = 0 ∧ ∀ j, (ψ ((y - P *ᵥ u) j)).natDegree ≤ 2 * T :=
      ⟨_, ((w770000.smul d1).mono (by omega)).v121055 (q.mul h3), by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e], fun j => by
        have := o j
        simp only [mv] at this
        simpa [sub_mulVec, smul_mulVec] using this⟩
    let f (w : ι × Fin (2 * T + 1) → MvPolynomial (Fin n) k) (j : ι) := ψ.symm (∑ l, .monomial l.1 (w (j, l)))
    let A' := of fun (i : Fin r × Fin (3 * T + 1)) (j : ι × Fin (2 * T + 1)) => (ψ (A i.1 j.1) * .X ^ j.2.1).coeff i.2
    have f1 : ∀ w i, (A' *ᵥ w) i = (ψ ((A *ᵥ f w) i.1)).coeff i.2 := fun w i => by
      simp [A', f, mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, ← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm (ψ _), mul_comm (w _)]
    have f2 : ∀ w j, (ψ (f w j)).natDegree ≤ 2 * T := fun w j => by
      rw [ψ.apply_symm_apply]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => (Polynomial.natDegree_monomial_le _).trans l.is_le
    have w207706 : ∀ a w, 2 * T ≤ a → (∀ j, (w j).totalDegree ≤ a) → ∀ j, (f w j).totalDegree ≤ 2 * a * T := fun a w t h j => (p2 a _
      ⟨(ψ.apply_symm_apply _ ▸ f2 w j :).trans t, fun l => by
        rw [Polynomial.finset_sum_coeff]
        exact totalDegree_finsetSum_le fun i _ => by rw [Polynomial.coeff_monomial]; split_ifs <;> simp [h]⟩).trans (Nat.mul_le_mul_left _ t2)
    have w816711 : f (fun j => (ψ ((y - P *ᵥ u) j.1)).coeff j.2) = y - P *ᵥ u := funext fun j => ψ.symm_apply_eq.2
      ((Polynomial.as_sum_range' _ _ (Nat.lt_succ_of_le (o j))).trans (Finset.sum_range _)).symm
    obtain ⟨w, w247127, w187560⟩ := ih A' (fun j => (ψ ((y - P *ᵥ u) j.1)).coeff j.2) (by omega)
      (w237065 (by simpa using w105799) _) (fun i j => by
        simp only [A', of_apply, Polynomial.coeff_mul_X_pow']; split_ifs; exacts [((a1 _ _).2 _).trans (by omega), by simp]) fun i => by
        rw [f1, w816711, mulVec_sub, mulVec_mulVec, e, zero_mulVec, sub_zero, w223984]
        exact (((p1 _).2 _).trans (Nat.mul_le_mul ((totalDegree_sub _ _).trans (max_le ((h4 _).trans t8)
          ((totalDegree_mul _ _).trans (add_le_add d1 (g2 _))))) t2)).trans w673434
    have w337210 : ∀ v ∈ Submodule.span (MvPolynomial (Fin n) k) (w943703 A' β),
        f v ∈ Submodule.span (MvPolynomial (Fin (n + 1)) k) (w943703 A₀ (2 * β ^ 3)) := fun v h => by
      induction h using Submodule.span_induction with
      | mem v h =>
        refine Submodule.subset_span ⟨ke _ (funext fun i => ψ.map_eq_zero_iff.1 (Polynomial.ext fun l => ?_)),
          fun j => (w207706 β v (by omega) h.2 j).trans w583709⟩
        obtain o | o := lt_or_ge l (3 * T + 1)
        · exact (f1 v (i, ⟨l, o⟩)).symm.trans (congrFun h.1 _)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((mv A (f v) ▸ v253188 (A := A.map ψ) (y := ψ ∘ f v) (fun i j => (a1 i j).1) (f2 v) i :).trans_lt
            (by omega))
      | zero => exact (show f 0 = 0 from funext fun j => by simp [f]) ▸ zero_mem _
      | add v w _ _ i j => exact (show f (v + w) = f v + f w from funext fun j => by simp [f, Finset.sum_add_distrib]) ▸ add_mem i j
      | smul c v _ i => exact (show f (c • v) = ψ.symm (.C c) • f v from funext fun j => by
          simp only [f, Pi.smul_apply, smul_eq_mul, ← map_mul, Finset.mul_sum, Polynomial.C_mul_monomial]) ▸ Submodule.smul_mem _ _ i
    refine ⟨f w + B *ᵥ g, fun j => (totalDegree_add _ _).trans (max_le ((w207706 _ w (.trans (by omega) (Nat.le_mul_of_pos_right β (Nat.succ_pos _))) w247127 j).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left β w462446)) (show T ≤ β by omega)).trans_eq (by ring))) ((q.v481252 g2 j).trans (((Nat.le_mul_of_pos_right _ (by omega)).trans w673434).trans
        (Nat.mul_le_mul_right _ (by omega))))), ?_⟩
    convert add_mem (w337210 _ w187560) (show P *ᵥ u ∈ _ from ?_) using 1
    · rw [show ∀ v, f (v - w) = f v - f w from fun v => funext fun j => by simp [f], w816711]; abel
    refine Submodule.span_mono ?_ (range_mulVecLin P ▸ LinearMap.mem_range_self P.mulVecLin u)
    rintro _ ⟨j, rfl⟩
    exact ⟨ke _ (funext fun i => Matrix.ext_iff.2 e i j), fun i => (p i j).trans (by omega)⟩
theorem w351622 [Fintype σ] [Fintype ι] {s : ℕ} {A : Matrix ρ ι (MvPolynomial σ k)} (h1 : Fintype.card σ ≤ s) (h2 : w879198 s A) (h3 : w779333 s A) :
    (∀ x, A *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) (w943703 A (hb (Fintype.card σ) s))) ∧
    ∀ x d, (∀ i, ((A *ᵥ x) i).totalDegree ≤ d) → ∃ y, A *ᵥ y = A *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ hb (Fintype.card σ) s * (d + 1) := by
  obtain ⟨φ, t⟩ : ∃ φ : MvPolynomial σ k ≃+* MvPolynomial (Fin (Fintype.card σ)) k, ∀ p, (φ p).totalDegree = p.totalDegree :=
    ⟨(renameEquiv k (Fintype.equivFin σ)).toRingEquiv, totalDegree_renameEquiv _⟩
  have mv : ∀ y, A.map φ *ᵥ (φ ∘ y) = φ ∘ (A *ᵥ y) := fun y => funext fun i => (φ.toRingHom.map_mulVec A y i).symm
  have : ∀ x d, (∀ i, ((A *ᵥ x) i).totalDegree ≤ d) → ∃ y, A *ᵥ y = A *ᵥ x ∧ (∀ j, (y j).totalDegree ≤ hb (Fintype.card σ) s * (d + 1)) ∧
      x - y ∈ Submodule.span (MvPolynomial σ k) (w943703 A (hb (Fintype.card σ) s)) := fun x d h => by
    obtain ⟨y, a, b⟩ := w012868 _ s d (A.map φ) (φ ∘ x) h1 (fun r f g z => h2 r f g fun c => z ((φ.map_det (A.submatrix f g)).symm.trans
      (by rw [c, map_zero]))) (fun i j => (t _).trans_le (h3 i j)) fun i => mv x ▸ (t _).trans_le (h i)
    obtain ⟨y, rfl⟩ := φ.surjective.comp_left y
    have : φ.symm ∘ (φ ∘ x - φ ∘ y) ∈ Submodule.span (MvPolynomial σ k) (w943703 A (hb (Fintype.card σ) s)) := by
      generalize φ ∘ x - φ ∘ y = v at b
      induction b using Submodule.span_induction with
      | mem v h =>
        obtain ⟨v, rfl⟩ := φ.surjective.comp_left v
        refine Set.mem_of_eq_of_mem (funext fun j => φ.symm_apply_apply (v j)) ?_
        exact Submodule.subset_span ⟨funext fun i => φ.injective ((congrFun ((mv v).symm.trans h.1) i).trans (map_zero φ).symm),
          fun j => (t _).ge.trans (h.2 j)⟩
      | zero => exact (funext fun _ => map_zero φ.symm : φ.symm ∘ (0 : ι → _) = 0) ▸ zero_mem _
      | add v w _ _ i j => exact (funext fun _ => map_add φ.symm _ _ : φ.symm ∘ (v + w) = φ.symm ∘ v + φ.symm ∘ w) ▸ add_mem i j
      | smul c v _ i => exact (funext fun _ => map_mul φ.symm _ _ : φ.symm ∘ (c • v) = φ.symm c • φ.symm ∘ v) ▸ Submodule.smul_mem _ _ i
    rw [show φ.symm ∘ (φ ∘ x - φ ∘ y) = x - y from funext fun j => φ.symm_apply_eq.2 (map_sub φ _ _).symm] at this
    exact ⟨y, (sub_eq_zero.1 ((mulVec_sub A x y).symm.trans ((Submodule.span_le (p := LinearMap.ker A.mulVecLin)).2 (fun _ h => h.1) this))).symm,
      fun j => (t _).ge.trans (a j), this⟩
  refine ⟨fun x h => ?_, fun x d h => (this x d h).imp fun _ h => ⟨h.1, h.2.1⟩⟩
  obtain ⟨y, a, b, c⟩ := this x 0 fun i => by simp [h]
  simpa using add_mem c (Submodule.subset_span ⟨a.trans h, by simpa using b⟩)

end w399838.w891873
