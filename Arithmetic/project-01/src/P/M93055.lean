import P.M13943
set_option autoImplicit false

noncomputable section
namespace w957154.w117625
open MvPolynomial Set w957154.A Classical Submodule

theorem v279909 {α : Type} [Fintype α] {G : (α → ℂ) → Prop} (op : ∀ b, G b → ∀ b', {t : ℂ | ¬ G (b + t • b')}.Finite) {U : Set ℂ} (u : U.Infinite)
    (a : α → ℂ) {b₀ : α → ℂ} (g : G b₀) : ∃ b, G b ∧ ∀ i, b i - a i ∈ U := by
  suffices h : ∀ s : Finset α, ∃ b, G b ∧ ∀ i ∈ s, b i - a i ∈ U from (h Finset.univ).imp fun b h => ⟨h.1, fun i => h.2 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨b₀, g, fun i m => absurd m (by simp)⟩
  | insert j s n ih =>
    obtain ⟨b, gb, hb⟩ := ih
    obtain ⟨z, w617143, w020316⟩ := (u.diff ((op b gb (Pi.single j 1)).image (· + (b j - a j)))).nonempty
    refine ⟨b + (z - (b j - a j)) • Pi.single j 1, by_contra fun c => w020316 ⟨_, c, sub_add_cancel _ _⟩, fun i m => ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [Pi.single_eq_same, mul_one]
      exact (by ring : z = b i + (z - (b i - a i)) - a i) ▸ w617143
    · rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem m n), mul_zero, add_zero]
      exact hb i m
theorem v852754 : {ζ : ℂ | IsOfFinOrder ζ}.Infinite := by
  choose ζ h using fun n : ℕ => (⟨_, Complex.isPrimitiveRoot_exp (n + 1) n.succ_ne_zero⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (n + 1))
  exact infinite_of_injective_forall_mem (f := ζ) (fun a b e => Nat.succ_injective ((h a).unique (e ▸ h b))) fun n =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨n + 1, n.succ_pos, (h n).pow_eq_one⟩

variable {R : Type} [CommRing R] [Algebra ℂ R] {S S' Q Z : Submodule ℂ R}
theorem w955998 {α : Type} [Fintype α] {V N : Submodule ℂ R} (f : V.FG) {q q' : α → R} (h : V ≤ span ℂ (range q) * N) (h' : span ℂ (range q') * N ≤ V) :
    {t : ℂ | ¬ V ≤ span ℂ (range (q + t • q')) * N}.Finite := by
  have : Module.Finite ℂ V := Module.Finite.iff_fg.2 f
  obtain ⟨Φ, e⟩ : ∃ Φ : (α → R) → (α → N) →ₗ[ℂ] R, ∀ q w, Φ q w = ∑ i, q i * w i :=
    ⟨fun q => ∑ i, (LinearMap.mulLeft ℂ (q i)).comp (N.subtype.comp (LinearMap.proj i)), fun q w => by
      rw [LinearMap.sum_apply]
      rfl⟩
  have m : ∀ q w, Φ q w ∈ span ℂ (range q) * N := fun q w => by
    rw [e]
    exact sum_mem fun i _ => Submodule.mul_mem_mul (subset_span ⟨i, rfl⟩) (w i).2
  have l : span ℂ (range q) * N ≤ LinearMap.range (Φ q) := Submodule.mul_le.2 fun a ha y hy => by
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℂ).1 ha
    refine ⟨fun i => c i • ⟨y, hy⟩, ?_⟩
    rw [e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_smul_comm (c i) (q i) y).trans (smul_mul_assoc (c i) (q i) y).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : V →ₗ[ℂ] α → N, (Φ q).comp σ = V.subtype := by
    choose w hw using fun j => LinearMap.mem_range.1 (l (h (Module.finBasis ℂ V j).2))
    exact ⟨(Module.finBasis ℂ V).constr ℂ w, (Module.finBasis ℂ V).ext fun j => (congrArg (Φ q) ((Module.finBasis ℂ V).constr_basis ℂ w j)).trans (hw j)⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Module.End ℂ V, ∀ v, (θ v : R) = Φ q' (σ v) := ⟨((Φ q').comp σ).codRestrict V fun v => h' (m _ _), fun _ => rfl⟩
  refine ((Module.End.finite_spectrum (-θ)).preimage inv_injective.injOn).subset fun t c => spectrum.mem_iff.2 fun u => c fun v w573381 => ?_
  by_cases t0 : t = 0
  · rw [t0, zero_smul, add_zero]
    exact h w573381
  obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).1 u).2 ⟨v, w573381⟩
  rw [sub_neg_eq_add] at hy
  have a : t⁻¹ • (y : R) + θ y = v := congrArg Subtype.val hy
  have b : Φ q (σ y) = y := LinearMap.congr_fun hσ y
  have d : Φ (q + t • q') (σ y) = Φ q (σ y) + t • Φ q' (σ y) := by
    simp only [e, Pi.add_apply, Pi.smul_apply, add_mul, smul_mul_assoc, Finset.sum_add_distrib, Finset.smul_sum]
  have := smul_mem _ t⁻¹ (m (q + t • q') (σ y))
  rwa [d, smul_add, inv_smul_smul₀ t0, b, ← hθ, a] at this
theorem w668737 (h : S ≤ S' ⊔ Z) (z : Z ≤ S) (n : ℕ) : S ^ (n + 1) ≤ S' * S ^ n ⊔ Z ^ (n + 1) := by
  induction n with
  | zero => rwa [zero_add, pow_one, pow_zero, mul_one, pow_one]
  | succ n ih =>
    refine ((pow_succ _ _).trans_le (mul_le_mul' ih le_rfl)).trans ?_
    rw [Submodule.sup_mul, mul_assoc, ← pow_succ]
    refine sup_le le_sup_left ((mul_le_mul' le_rfl h).trans ?_)
    rw [Submodule.mul_sup, ← pow_succ, mul_comm]
    exact sup_le_sup_right (mul_le_mul' le_rfl (pow_le_pow_left' z _)) _
theorem w436521 {e n : ℕ} (l : S' ≤ S) (h : S ^ (e + 1) ≤ S' * S ^ e) (h' : S' ^ (n + 1) ≤ Q * S' ^ n) : S ^ (e + n + 1) ≤ Q * S ^ (e + n) := by
  have a : ∀ j, S ^ (e + j) ≤ S' ^ j * S ^ e := fun j => by
    induction j with
    | zero => rw [add_zero, pow_zero, one_mul]
    | succ j ih =>
      refine ((pow_succ S (e + j)).trans_le (mul_le_mul' ih le_rfl)).trans ?_
      rw [mul_assoc, ← pow_succ, pow_succ S', mul_assoc]
      exact mul_le_mul' le_rfl h
  refine (a (n + 1)).trans ((mul_le_mul' (h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' l n))) le_rfl).trans_eq ?_)
  rw [mul_assoc, ← pow_add, add_comm]
def v401834 {κ A : Type} [CommRing A] [Algebra ℂ A] (u : κ → A) : v921748 κ →ₐ[ℂ] Polynomial A := aeval fun k => Polynomial.C (u k) * Polynomial.X
theorem w831101 {κ A : Type} [CommRing A] [Algebra ℂ A] (u : κ → A) (a : ℂ) : v401834 u (C a) = Polynomial.C (algebraMap ℂ A a) := aeval_C _ a
theorem w192785 {κ A : Type} [CommRing A] [Algebra ℂ A] (u : κ → A) (P : v921748 κ) (k : κ) : v401834 u (P * X k) = v401834 u P * Polynomial.C (u k) * Polynomial.X := by
  rw [map_mul, mul_assoc]
  exact congrArg _ (aeval_X _ k)
theorem lead {κ : Type} {u : κ → R} {x : κ → ℂ} {z : R} (hu : ∀ k, u k ∈ S) (hz : z ∈ S) (h : ∀ k, u k - x k • z ∈ S') (P : v921748 κ) :
    (v401834 x P).eval 1 = eval x P ∧ ∀ e, (v401834 u P).coeff e ∈ S ^ e ∧ z * ((v401834 u P).coeff e - (v401834 x P).coeff e • z ^ e) ∈ S' * S ^ e := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [w831101, w831101, Polynomial.eval_C, eval_C]
    refine ⟨rfl, fun e => ?_⟩
    cases e with
    | zero =>
      rw [Polynomial.coeff_C_zero, Polynomial.coeff_C_zero, pow_zero, pow_zero, Algebra.algebraMap_self_apply, ← Algebra.algebraMap_eq_smul_one, sub_self, mul_zero]
      exact ⟨Submodule.algebraMap_mem a, zero_mem _⟩
    | succ e =>
      rw [Polynomial.coeff_C_succ, Polynomial.coeff_C_succ, zero_smul, sub_self, mul_zero]
      exact ⟨zero_mem _, zero_mem _⟩
  | add p q a b =>
    rw [map_add, map_add, map_add, Polynomial.eval_add, a.1, b.1]
    refine ⟨rfl, fun e => ?_⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_add, add_smul, add_sub_add_comm, mul_add]
    exact ⟨add_mem (a.2 e).1 (b.2 e).1, add_mem (a.2 e).2 (b.2 e).2⟩
  | mul_X p k a =>
    rw [w192785, w192785, map_mul, eval_X, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one, a.1]
    refine ⟨rfl, fun e => ?_⟩
    cases e with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_X_zero, zero_smul, sub_self, mul_zero]
      exact ⟨zero_mem _, zero_mem _⟩
    | succ e =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, pow_succ S]
      refine ⟨Submodule.mul_mem_mul (a.2 e).1 (hu k), ?_⟩
      have := add_mem (Submodule.mul_mem_mul (h k) (Submodule.mul_mem_mul (a.2 e).1 hz))
        ((mul_assoc S' (S ^ e) S).le (Submodule.mul_mem_mul (a.2 e).2 (smul_mem S (x k) hz)))
      convert this using 1
      simp only [Algebra.smul_def, map_mul]
      ring
theorem w265628 [IsDomain R] {r : ℕ} (tr : Algebra.trdeg ℂ R = r) (m : ℕ) (u : Fin (r + 1 + m) → R) : ∃ (q : Fin (r + 1) → R) (n : ℕ),
    (∀ i, q i ∈ span ℂ (range u)) ∧ span ℂ (range u) ^ (n + 1) ≤ span ℂ (range q) * span ℂ (range u) ^ n := by
  induction m with
  | zero => exact ⟨u, 0, fun i => subset_span ⟨i, rfl⟩, (pow_succ' _ 0).le⟩
  | succ m ih =>
    obtain ⟨P, w047994, P0⟩ : ∃ P : v921748 (Fin (r + 1 + m + 1)), v401834 u P = 0 ∧ P ≠ 0 := by_contra fun c => by
      have i : AlgebraicIndependent ℂ fun k => Polynomial.C (u k) * Polynomial.X :=
        algebraicIndependent_iff.2 fun P h => by_contra fun n => c ⟨P, h, n⟩
      have := i.cardinalMk_le_trdeg
      rw [← trdeg_add_eq ℂ R, tr, Polynomial.trdeg_of_isDomain, Cardinal.mk_fin] at this
      have : r + 1 + (m + 1) ≤ r + 1 := by exact_mod_cast this
      omega
    obtain ⟨x, hx⟩ : ∃ x, eval x (P * X 0) ≠ 0 := by_contra fun c => mul_ne_zero P0 (X_ne_zero 0)
      (MvPolynomial.funext fun x => (by_contra fun n => c ⟨x, n⟩ : eval x (P * X 0) = 0).trans (map_zero (eval x)).symm)
    rw [map_mul, eval_X] at hx
    obtain ⟨z, hz, z0⟩ : ∃ z ∈ span ℂ (range u), x 0 • z = u 0 :=
      ⟨(x 0)⁻¹ • u 0, smul_mem _ _ (subset_span ⟨0, rfl⟩), smul_inv_smul₀ (right_ne_zero_of_mul hx) _⟩
    obtain ⟨q, n, w087246, w105579⟩ := ih fun k => u k.succ - x k.succ • z
    have l : span ℂ (range fun k : Fin (r + 1 + m) => u k.succ - x k.succ • z) ≤ span ℂ (range u) :=
      span_le.2 (range_subset_iff.2 fun k => sub_mem (subset_span ⟨_, rfl⟩) (smul_mem _ _ hz))
    have h : ∀ k : Fin (r + 1 + m + 1), u k - x k • z ∈ span ℂ (range fun k : Fin (r + 1 + m) => u k.succ - x k.succ • z) := fun k =>
      Fin.cases ((congrArg (· ∈ _) (sub_eq_zero.2 z0.symm)).mpr (zero_mem _)) (fun k => subset_span ⟨k, rfl⟩) k
    generalize span ℂ (range fun k : Fin (r + 1 + m) => u k.succ - x k.succ • z) = S' at l h w087246 w105579
    obtain ⟨a, b⟩ := lead (S := span ℂ (range u)) (fun k => subset_span ⟨k, rfl⟩) hz h P
    have n0 : v401834 x P ≠ 0 := fun c => left_ne_zero_of_mul hx (by rw [← a, c, Polynomial.eval_zero])
    obtain ⟨e, he⟩ : ∃ e, (v401834 x P).coeff e ≠ 0 := ⟨_, Polynomial.leadingCoeff_ne_zero.2 n0⟩
    have c := neg_mem (b e).2
    rw [w047994, Polynomial.coeff_zero, zero_sub, mul_neg, neg_neg, mul_smul_comm, ← pow_succ', smul_mem_iff _ he] at c
    refine ⟨q, e + n, fun i => l (w087246 i), w436521 l ((w668737 (S' := S') (Z := span ℂ {z}) (span_le.2 (range_subset_iff.2 fun k => ?_))
      ((span_singleton_le_iff_mem _ _).2 hz) e).trans (sup_le le_rfl ?_)) w105579⟩
    · exact (sub_add_cancel (u k) (x k • z)) ▸ add_mem_sup (h k) (smul_mem _ _ (mem_span_singleton_self z))
    · rw [span_pow, singleton_pow]
      exact (span_singleton_le_iff_mem _ _).2 c
theorem w267802 [IsDomain R] {r : ℕ} (tr : Algebra.trdeg ℂ R = r) {κ : Type} [Fintype κ] (k₀ : κ) (u : κ → R) (a : Fin (r + 1) × κ → ℂ) :
    ∃ (b : Fin (r + 1) × κ → ℂ) (n : ℕ), (∀ i, IsOfFinOrder (b i - a i)) ∧
      span ℂ (range u) ^ (n + 1) ≤ span ℂ (range fun i => ∑ k, b (i, k) • u k) * span ℂ (range u) ^ n := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (r + 1 + Fintype.card κ) → κ, Function.Surjective f := ⟨Fin.append (fun _ => k₀) (Fintype.equivFin κ).symm,
    fun k => ⟨Fin.natAdd _ (Fintype.equivFin κ k), (Fin.append_right _ _ _).trans ((Fintype.equivFin κ).symm_apply_apply k)⟩⟩
  obtain ⟨q, n, w087246, w105579⟩ := w265628 tr _ (u ∘ f)
  rw [hf.range_comp] at w087246 w105579
  choose c hc using fun i => (mem_span_range_iff_exists_fun ℂ).1 (w087246 i)
  obtain ⟨b, g, hb⟩ := v279909 (G := fun b : Fin (r + 1) × κ → ℂ =>
    span ℂ (range u) ^ (n + 1) ≤ span ℂ (range fun i => ∑ k, b (i, k) • u k) * span ℂ (range u) ^ n) (fun b g b' => by
      refine (w955998 ((fg_span (finite_range u)).pow (n + 1)) g (q' := fun i => ∑ k, b' (i, k) • u k) ((mul_le_mul' (span_le.2 (range_subset_iff.2
        fun i => sum_mem fun k _ => smul_mem _ _ (subset_span (mem_range_self k)))) le_rfl).trans_eq (pow_succ' (span ℂ (range u)) n).symm)).subset fun t h h' => h ?_
      have e : ((fun i => ∑ k, b (i, k) • u k) + t • fun i => ∑ k, b' (i, k) • u k) = fun i => ∑ k, (b + t • b') (i, k) • u k := _root_.funext fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib, Finset.smul_sum]
      rw [e] at h'
      exact h') v852754 a (b₀ := fun i => c i.1 i.2) (by
      show _ ≤ span ℂ (range fun i => ∑ k, c i k • u k) * _
      rwa [_root_.funext hc])
  exact ⟨b, n, hb, g⟩

theorem o153732 (_ : w261321) : w957154.A.w768082 := by
  rintro ι _ p r ⟨pp, tr⟩ κ _ s a ⟨k₀, -⟩
  obtain ⟨b, n, h1, h2⟩ := w267802 tr k₀ (fun k => Ideal.Quotient.mk p (s k)) fun i => a i.1 i.2
  refine ⟨fun i k => b (i, k) - a i k, fun i k => h1 (i, k), n, h2.trans_eq (congrArg (fun q => span ℂ (range q) * v657442 p s ^ n) (_root_.funext fun i => ?_))⟩
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (map_sum (Ideal.Quotient.mkₐ ℂ p) _ _).symm
  rw [add_sub_cancel, map_smul]
  rfl
end w957154.w117625
