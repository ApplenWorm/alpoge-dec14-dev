import P.M45727
set_option autoImplicit false
noncomputable section
namespace w258468.w329800.S
open MvPolynomial Set
open Fintype (card)
theorem v558972 {N δ d c : ℕ} (h : d ≤ N) (e : (δ + 2) ^ 2 ^ (N + 16) = c) : δ ≤ c ∧ (2 * ((N + 1) * (c + 2) ^ N) + 4) ^ ((d + 1 + 1) * (c + 1) ^ N) ≤ 2 ^ (δ + 2) ^ 2 ^ (2 * N + 24) := by
  have a : N + 16 < c := (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).trans_le (e ▸ Nat.pow_le_pow_left (Nat.le_add_left 2 δ) _)
  refine ⟨(Nat.le_add_right δ 2).trans (e ▸ Nat.le_self_pow (Nat.two_pow_pos _).ne' _), (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_⟩
  rw [← pow_mul, show 2 * N + 24 = N + 16 + (N + 8) by omega, pow_add 2 (N + 16), pow_mul (δ + 2), e]
  clear e
  have b : (c + 2) ^ N ≤ c ^ (2 * N) := pow_mul c 2 N ▸ Nat.pow_le_pow_left (by nlinarith) N
  have p : 0 < c * c ^ (2 * N) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have w747348 := Nat.mul_le_mul (show N + 1 ≤ c by omega) b
  have w583709 := Nat.mul_le_mul (show d + 1 + 1 ≤ c by omega) ((Nat.pow_le_pow_left (show c + 1 ≤ c + 2 by omega) N).trans b)
  have w462446 : 2 * ((N + 1) * (c + 2) ^ N) + 4 ≤ c * (c * c ^ (2 * N)) := le_trans (by omega) (Nat.mul_le_mul_right _ (show 6 ≤ c by omega))
  refine Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul w462446 w583709).trans ((show _ = c ^ (4 * N + 3) by ring).trans_le (Nat.pow_le_pow_right (by omega) ?_)))
  have := Nat.lt_two_pow_self (n := N)
  rw [pow_add]
  omega
variable {k L W π ρ σ : Type} [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W]
abbrev ev (p : π → k) : MvPolynomial π L →+* L := eval (algebraMap k L ∘ p)
variable (k) in
theorem w884758 (G : σ → MvPolynomial π L) : ∃ T : Set (MvPolynomial π k), (∀ A ∈ T, ∃ s, A.totalDegree ≤ (G s).totalDegree) ∧ ∀ p, (∀ s, ev p (G s) = 0) ↔ ∀ A ∈ T, eval p A = 0 := by
  refine ⟨range fun q : σ × Module.Dual k L => ∑ α ∈ (G q.1).support, monomial α (q.2 ((G q.1).coeff α)), forall_mem_range.2 fun q => ⟨q.1, totalDegree_finsetSum_le fun α m =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree m)⟩, fun p => ?_⟩
  rw [forall_mem_range, Prod.forall]
  refine forall_congr' fun s => (Module.forall_dual_apply_eq_zero_iff k _).symm.trans (forall_congr' fun l => Eq.congr_left ?_)
  rw [eval_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eval_monomial, mul_comm (l _), ← smul_eq_mul (α.prod _), ← map_smul, Algebra.smul_def, mul_comm, Finsupp.prod, map_prod]
  simp only [map_pow, Function.comp_apply]
theorem w403806 {ι : Type} [Fintype ι] {Z : Set (π → k)} (h : w848704.w508020 univ Z) (G : ι → σ → MvPolynomial π L) (c : ∀ p ∈ Z, ∃ i, ∀ s, ev p (G i s) = 0) : ∃ i, ∀ p ∈ Z, ∀ s, ev p (G i s) = 0 := by
  choose T _ hT using fun i => w884758 k (G i)
  simp only [hT] at c ⊢
  by_contra! n
  choose p m A a b using n
  refine Finset.prod_induction A (s := Finset.univ) (fun A => ¬ ∀ x ∈ Z, eval x A = 0) (fun A B x y z => (h.2.2 A B z).elim x y) (fun z => h.2.1.elim fun x q => by simpa using z x q)
    (fun i _ z => b i (z _ (m i))) fun x q => (c x q).elim fun i y => ?_
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (y _ (a i))
theorem v454453 {N c : ℕ} (ξ : Fin N → L) (a : MvPolynomial (Fin N) k) (h : a.totalDegree ≤ c) : ∃ t : (Fin N → Fin (c + 1)) → k, ∑ l, t l • ∏ i, ξ i ^ (l i : ℕ) = aeval ξ a := by
  refine (Submodule.mem_span_range_iff_exists_fun k).1 ?_
  rw [aeval_def, eval₂_eq']
  exact sum_mem fun α m => Algebra.smul_def (a.coeff α) (∏ i, ξ i ^ α i) ▸ Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun i => ⟨α i, Nat.lt_succ_of_le (((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree a i)).trans h)⟩, rfl⟩)
theorem w620623 (w : σ → W) (top : IntermediateField.adjoin k (range w) = ⊤) (r : σ → L) (h : ∀ P : MvPolynomial σ k, aeval r P = 0 ↔ aeval w P = 0) : ∃ g : W →ₐ[k] L, ∀ o, g (w o) = r o := by
  have : IsFractionRing (aeval w : _ →ₐ[k] W).range W := .of_field _ _ fun x => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff k w x).1 (top.ge trivial)
    exact ⟨⟨_, p, rfl⟩, ⟨_, q, rfl⟩, e⟩
  have s := (aeval w : _ →ₐ[k] W).rangeRestrict_surjective
  obtain ⟨f, e⟩ : ∃ f : (aeval w : MvPolynomial σ k →ₐ[k] W).range →ₐ[k] L, ∀ P, f ((aeval w : _ →ₐ[k] W).rangeRestrict P) = aeval r P :=
    ⟨_, AlgHom.liftOfSurjective_apply _ s (aeval r) fun P q => RingHom.mem_ker.2 ((h P).2 (congrArg Subtype.val (RingHom.mem_ker.1 q)))⟩
  have i : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x q => by
    obtain ⟨P, rfl⟩ := s x
    exact Subtype.ext ((h P).1 ((e P).symm.trans q))
  refine ⟨IsFractionRing.liftAlgHom i, fun o => ?_⟩
  have a : algebraMap _ W ((aeval w : MvPolynomial σ k →ₐ[k] W).rangeRestrict (X o)) = w o := aeval_X w o
  rw [← a, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (e _).trans (aeval_X r o)
variable [Fintype σ]
theorem hom (R : MvPolynomial σ k) {e : ℕ} (h : R.totalDegree ≤ e) (A : Option σ → MvPolynomial π L) (a : ∀ o, (A o).totalDegree ≤ 1) : ∃ H : MvPolynomial π L, H.totalDegree ≤ e ∧
    ∀ φ : π → L, eval φ (A none) ≠ 0 → (eval φ H = 0 ↔ aeval (fun o => eval φ (A (some o)) / eval φ (A none)) R = 0) := by
  have l : ∀ α ∈ R.support, ∑ o, α o ≤ e := fun α m => (Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)
  have t : ∀ o n, (A o ^ n).totalDegree ≤ n := fun o n => (totalDegree_pow _ n).trans ((Nat.mul_le_mul_left n (a o)).trans_eq (mul_one n))
  refine ⟨∑ α ∈ R.support, C (algebraMap k L (R.coeff α)) * ((∏ o, A (some o) ^ α o) * A none ^ (e - ∑ o, α o)), totalDegree_finsetSum_le fun α m => (totalDegree_mul _ _).trans ?_, fun φ n => ?_⟩
  · rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun o _ => t _ _)) (t _ _)).trans_eq (Nat.add_sub_cancel' (l α m)))
  refine (Eq.congr_left ?_).trans (mul_eq_zero_iff_right (pow_ne_zero e n))
  rw [aeval_def, eval₂_eq', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α m => ?_
  simp only [map_mul, eval_C, map_prod, map_pow, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_sub₀ _ n (l α m)]
  ring
theorem w142261 [CharZero k] [DecidableEq σ] (D : σ → Derivation k L L) {r : σ → L} {b : L} (h : (Matrix.of fun s t => b * D s (r t)).det ≠ 0) : AlgebraicIndependent k r := by
  have ch : ∀ s (P : MvPolynomial σ k), D s (aeval r P) = ∑ t, D s (r t) * aeval r (pderiv t P) := fun s P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add a b u v => simp [u, v, mul_add, Finset.sum_add_distrib]
    | mul_X a i u => simp [u, pderiv_X, Pi.single_apply, apply_ite (aeval r), mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm, mul_comm, add_comm]
  suffices ∀ n (P : MvPolynomial σ k), (∀ α ∈ P.support, ∑ t, α t < n) → aeval r P = 0 → P = 0 from algebraicIndependent_iff.2 fun P => this _ P fun α m =>
    Nat.lt_succ_of_le ((Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m))
  intro n
  induction n with
  | zero => exact fun P l _ => support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun α m => (l α m).not_ge (Nat.zero_le _))
  | succ n ih =>
    intro P l e
    have v := Matrix.eq_zero_of_mulVec_eq_zero h (v := fun t => aeval r (pderiv t P)) (_root_.funext fun s => by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, ← ch, e, map_zero, mul_zero, Pi.zero_apply])
    have z := fun t => ih _ (fun α m => by
      have := l _ (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv (i := t) P α ▸ mem_support_iff.1 m)))
      simpa [Finset.sum_add_distrib, Finsupp.single_apply] using this) (congrFun v t)
    have c : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff σ P).2 fun α m t => by_contra fun q => by
      have := coeff_pderiv (i := t) P (α - Finsupp.single t 1)
      rw [z t, Finsupp.sub_add_single_one_cancel q] at this
      exact mul_ne_zero (mem_support_iff.1 m) (Nat.cast_add_one_ne_zero _) this.symm)
    rw [c, aeval_C, map_eq_zero] at e
    rw [c, e, C_0]
variable [Fintype ρ]
def w384715 (β : ρ → L) (o : π) : MvPolynomial (π × ρ) L := ∑ l, C (β l) * X (o, l)
theorem w845960 (β : ρ → L) (o : π) : (w384715 β o).totalDegree ≤ 1 := (IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X L (o, l)).C_mul _).totalDegree_le
theorem w889090 (β : ρ → L) (o : π) (p : π × ρ → k) : ev p (w384715 β o) = ∑ l, p (o, l) • β l := by simp [w384715, Algebra.smul_def, mul_comm]
theorem w665122 (δ : Derivation k L L) (β : ρ → L) (o : π) (p : π × ρ → k) : ev p (w384715 (δ ∘ β) o) = δ (ev p (w384715 β o)) := by simp [w889090]

theorem v122109 [CharZero k] [DecidableEq σ] [Finite (W →ₐ[k] L)] (β : ρ → L) {w : Option σ → W} {Z : Set (Option (Option σ) × ρ → k)} (h : w848704.w508020 univ Z)
    (c : ∀ p ∈ Z, ev p (w384715 β none) ≠ 0 → (AlgebraicIndependent k fun s => ev p (w384715 β (some (some s))) / ev p (w384715 β none)) → ∃ g : W →ₐ[k] L, ∀ o, g (w o) = ev p (w384715 β (some o)) / ev p (w384715 β none))
    {q : Option (Option σ) × ρ → k} (m : q ∈ Z) (n : ev q (w384715 β none) ≠ 0) (D : σ → Derivation k L L) (d : ∀ s t, D s (ev q (w384715 β (some (some t))) / ev q (w384715 β none)) = if s = t then 1 else 0) :
    ∃ g : W →ₐ[k] L, ∀ p ∈ Z, ∀ o, ev p (w384715 β (some o)) = g (w o) * ev p (w384715 β none) := by
  have := Fintype.ofFinite (W →ₐ[k] L)
  obtain ⟨J, w513829⟩ : ∃ J : MvPolynomial (Option (Option σ) × ρ) L, ∀ p : _ → k, ev p (w384715 β none) ≠ 0 →
      ev p J = (Matrix.of fun s t => ev p (w384715 β none) ^ 2 * D s (ev p (w384715 β (some (some t))) / ev p (w384715 β none))).det :=
    ⟨(Matrix.of fun s t => w384715 β none * w384715 (D s ∘ β) (some (some t)) - w384715 β (some (some t)) * w384715 (D s ∘ β) none).det, fun p n => by
      rw [RingHom.map_det]
      refine congrArg _ (Matrix.ext fun s t => ?_)
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, w665122, Derivation.leibniz_div, smul_eq_mul]
      field_simp⟩
  obtain ⟨_ | g, hg⟩ := w403806 h (fun (i : Option (W →ₐ[k] L)) (o : Option σ) => i.elim (w384715 β none * J) fun g => w384715 β (some o) - C (g (w o)) * w384715 β none) fun p x => by
    by_cases y : ev p (w384715 β none * J) = 0
    · exact ⟨none, fun _ => y⟩
    rw [map_mul] at y
    obtain ⟨g, e⟩ := c p x (left_ne_zero_of_mul y) (w142261 D (w513829 p (left_ne_zero_of_mul y) ▸ right_ne_zero_of_mul y))
    exact ⟨some g, fun o => by rw [Option.elim_some, map_sub, map_mul, eval_C, e, div_mul_cancel₀ _ (left_ne_zero_of_mul y), sub_self]⟩
  · have := hg q m none
    have e : (Matrix.of fun s t => ev q (w384715 β none) ^ 2 * D s (ev q (w384715 β (some (some t))) / ev q (w384715 β none))) = ev q (w384715 β none) ^ 2 • (1 : Matrix σ σ L) := Matrix.ext fun s t => by
      rw [Matrix.of_apply, d, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Option.elim_none, map_mul, w513829 q n, e, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact absurd this (mul_ne_zero n (pow_ne_zero _ (pow_ne_zero _ n)))
  · exact ⟨g, fun p x o => by simpa only [Option.elim_some, map_sub, map_mul, eval_C, sub_eq_zero] using hg p x o⟩
end w258468.w329800.S
