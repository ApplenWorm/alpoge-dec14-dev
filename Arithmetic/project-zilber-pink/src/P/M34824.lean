import P.M55320
import P.M86627
import P.M71544

set_option autoImplicit false
noncomputable section
namespace w399838.v683949
open w581521 w693945 Matrix MvPolynomial w581521.w612598.Q w581521.w632733.T w581521.Z.v080436
open W (w134706 v413262 v033979)

theorem w005356 {Y : Type} (X : Set Y) {r : ℕ} (θ : Y → Fin r → ℂ) (w : ℕ) : ∃ (r' : ℕ) (μ : Fin r' → Fin r →₀ ℕ), (∀ i, (μ i).degree = w) ∧
    LinearIndependent ℂ (fun i (y : X) => eval (θ y) (monomial (μ i) (1 : ℂ))) ∧ ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous w →
      ∃ x : Fin r' → ℂ, ∀ y ∈ X, eval (θ y) P = x ⬝ᵥ fun i => eval (θ y) (monomial (μ i) 1) := by
  haveI : Finite {μ : Fin r →₀ ℕ // μ.degree = w} := ((Finsupp.finite_of_degree_le w).subset fun _ (h : _ = w) => h.le).to_subtype
  obtain ⟨κ, a, ia, sp, li⟩ := exists_linearIndependent' ℂ fun (μ : {μ : Fin r →₀ ℕ // μ.degree = w}) (y : X) =>
    eval (θ y) (monomial μ.1 (1 : ℂ))
  haveI := Finite.of_injective a ia
  obtain ⟨r', ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨r', fun i => (a (e.symm i)).1, fun i => (a _).2, li.comp _ e.symm.injective, fun P h => ?_⟩
  rw [← e.symm.surjective.range_comp] at sp
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (sum_mem fun μ (m : μ ∈ P.support) =>
    Submodule.smul_mem _ (P.coeff μ) (x := fun y : X => eval (θ y) (monomial μ (1 : ℂ)))
      (Submodule.subset_span ⟨⟨μ, by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)⟩, rfl⟩)))
  refine ⟨x, fun y m => ?_⟩
  have := congrFun hx ⟨y, m⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this
  refine Eq.trans ?_ this.symm
  rw [eval_eq]
  exact Finset.sum_congr rfl fun μ _ => by rw [eval_monomial, one_mul, Finsupp.prod]
theorem w944729 {Y κ : Type} {X : Set Y} {k : ℕ} {b : Y → κ → ℂ} {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous k) :
    W.Int X Set.univ k (fun y => eval (b y) Q) b := by
  refine ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
    fun x _ => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  exacts [by simpa using q.neg, by simpa using isHomogeneous_one _ _, by simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]

theorem w882505 (w059037 : w632733.w363655) (S : w911996) : w490898 S := by
  rintro D n R R' w774495 sz ⟨w080042, k, w265582, wt⟩ ⟨c₁, l1, w398963⟩ ⟨c, lc, r, z, w456816, w302158⟩ lR hp
  have kl := w957665 w774495 sz
  have w588463 : R ≤ R' := (v381367 le_rfl).trans lR
  have w562342 : w524132 R' := w774495.trans w588463
  refine ⟨c, v381367 (lc.trans w588463), r, z, w456816, fun w em => ?_⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (w451517 D + 5) ^ c + k + (S.C D).r 3 + 3 := ⟨_, rfl⟩
  have w937194 : Δ ≤ A 11 R := hΔ.trans_le (w693945.ad w774495 (w693945.ad w774495 (w693945.ad w774495 (w857491 w774495 (w693945.ad w774495 kl (w220534 w774495 (by decide))) (v381367 lc)) (v381367 w265582)) (v381367 w080042)) (w220534 w774495 (by decide)))
  obtain ⟨Ξ, s1, s2⟩ := w302158 ((Δ + 2) ^ c₁)
  have w082622 : (w451517 D + (Δ + 2) ^ c₁ + 5) ^ c ≤ A 20 R := up (w857491 w774495 (w693945.ad w774495 (w693945.ad w774495 (up kl) (w857491 w774495 (w693945.ad w774495 w937194 (w220534 w774495 (by decide))) (v381367 l1)))
    (w220534 w774495 (by decide))) (v381367 lc))
  obtain ⟨-, -, -, w579066, lw⟩ := em.pos
  obtain ⟨r', μ, m1, w066881, w894543⟩ := w005356 D.X ((S.C D).θ 3) w
  have w258653 : ∀ i, (monomial (μ i) (1 : ℂ)).IsHomogeneous w := fun i => isHomogeneous_monomial _ (m1 i)
  have w743280 : ∀ i, D.w387038 3 (k * w) fun y => eval ((S.C D).θ 3 y) (monomial (μ i) 1) := fun i => (wt.2 _ _).2 ⟨_, w258653 i, fun _ _ => rfl⟩
  have w971503 : (R' : ℝ) ≤ (w * R' : ℕ) := Nat.cast_le.2 (Nat.le_mul_of_pos_left _ w579066)
  obtain ⟨d, ρ, d0, hz, t⟩ := w398963 D _ 3 w (z D 3) Δ le_rfl (by omega) (w470739 em (by omega)) k w _ _ r' ((S.C D).θ 3) (z D 3)
    (fun y i => eval ((S.C D).θ 3 y) (monomial (μ i) 1)) Ξ (w * R' : ℕ) (Nat.cast_nonneg _) wt.1 w579066 (by omega) s1 (w624951.P.w854350 wt) em.w357546 w066881
    (fun f => (wt.2 _ _).trans ⟨fun ⟨P, a, b⟩ => (w894543 P a).imp fun _ e y m => (b y m).trans (e y m), fun ⟨x, e⟩ =>
      ⟨∑ i, C (x i) * monomial (μ i) 1, IsHomogeneous.sum _ _ _ fun i _ => (w258653 i).C_mul _, fun y m => by
        rw [e y m, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]⟩⟩)
    (fun i => ⟨w944729 (w258653 i), em.int 3 k _ three_pos (mul_comm k w ▸ w743280 i)⟩) (w781930 w059037 em) (fun _ => w848586 em) fun y m => by
      obtain ⟨n0, s, s0, p⟩ := hp y (w569026.w708367.w871686 (s2 y m).1 w082622)
      refine ⟨w306998 ⟨n0, s, s0, p⟩ w971503, w306998 (s2 y m).2 ((Nat.cast_le.2 (w082622.trans lR)).trans w971503), fun o => ?_, s ^ w, pow_ne_zero _ s0,
        fun i => ?_⟩
      · obtain ⟨i, n1⟩ := Function.ne_iff.1 n0
        obtain ⟨x, e⟩ := w894543 (X i ^ w) (isHomogeneous_X_pow i w)
        exact pow_ne_zero w n1 (by simpa using (e y (s1.1 m)).trans ((congrArg _ o).trans (dotProduct_zero x)))
      · rw [← w615984 (w258653 i), eval_monomial, one_mul, Finsupp.prod]
        refine W.w249835.mono (W.w249835.v227210 _ _ _ fun j _ => W.w249835.pow (p j) (μ i j)) (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul, ← m1 i, Finsupp.degree_apply]
  have w873201 : ρ ≠ 0 := by
    rintro rfl
    obtain ⟨i, n1⟩ := Function.ne_iff.1 (w848586 em w964983.P.w350410)
    have := (w954638 (t.2 i) w964983.P.w350410).2 (.refl ℂ)
    rw [zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin ((S.C D).r 3) → ℂ) = 0 from rfl, norm_zero, zero_pow w579066.ne', mul_zero] at this
    exact mul_ne_zero d0 (pow_ne_zero _ n1) (norm_le_zero_iff.1 this)
  obtain ⟨τ, e⟩ := IsAlgClosed.exists_pow_nat_eq (ρ⁻¹ ^ w) wt.1
  have t2 := w435160 t (σ := fun _ => ρ⁻¹) (τ := fun _ => τ) fun _ => e.symm
  simp only [inv_smul_smul₀ w873201] at t2
  have w079641 : Δ ≤ R' := (up w937194).trans lR
  have w166225 : ((Δ : ℝ) + (w * R' : ℕ) + 2) ^ c₁ ≤ (A 9 R' : ℕ) := by
    exact_mod_cast up (k := 9) (w857491 w562342 (w693945.ad w562342 (w693945.ad w562342 (v381367 w079641) (v665522 (j := 0) w562342 (show w ≤ R' by omega) le_rfl)) (w220534 w562342 (by decide)))
      (v381367 (l1.trans w588463)))
  exact ⟨τ, d, k, v381367 (w265582.trans w588463), ne_zero_pow wt.1.ne' (e.trans_ne (pow_ne_zero _ (inv_ne_zero w873201))), d0, W.w249835.mono hz w166225, wt.1,
    w782024 ⟨t2.2, t2.1⟩ w166225⟩

end w399838.v683949
