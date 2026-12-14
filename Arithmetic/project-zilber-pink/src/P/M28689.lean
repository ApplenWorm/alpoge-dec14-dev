module
public import P.M62172
import P.M53441

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

variable (p) in
def w652669 (c : ℝ) (Q : v129527 K dep) : Ideal (v129527 K dep) :=
  Ideal.span {x | ∃ I : v174850 dep, v957260 p 1 I ≤ c ∧ x = D p K I Q}

theorem w542307 [CharP K p] [Infinite K] {y : v973332 dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0)
    {Q : v129527 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ w548977 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ w652669 p 1 Q ∧
      Q₁ ∈ supported K {u : v973332 dep | u ≠ y} := by
  open w425627 in
  obtain ⟨x, hx, hxp⟩ := v263823 (p := p) (K := K) hy hy0
  have hdx : v957260 p 1 (Finsupp.single x 1) = w269440 p x := by simp [w221478]
  let T := conj K y (D p K (Finsupp.single x 1))
  have hT : w279396 T := w156745 hy x
  have w337249 (g : Polynomial (w932892 K y)) : T^[p] g = Polynomial.derivative g := by
    rw [← w619835 g, w656520, hxp, w657986]
  have w571671 (i : ℕ) : T^[i] (θ K y Q) = θ K y ((D p K (Finsupp.single x 1) ^ i) Q) :=
    w656520 _ i Q
  have w029106 : θ K y Q ≠ 0 := fun h => hQ (by simpa [h] using (w027261 (y := y) Q).symm)
  have w795580 : ((θ K y Q).natDegree : ℝ) ≤ γ := by
    obtain ⟨a, ha⟩ := support_nonempty.2 fun h =>
      w029106 (Polynomial.leadingCoeff_eq_zero.1 (ZeroMemClass.coe_eq_zero.1 h))
    have h1 := w423200.1 (w041302 hγ (θ K y Q).natDegree) a ha
    have h2 := w073840 (p := p) (ω := 1) (fun _ => zero_le_one) a
    simp only [h1, Pi.one_apply, w857396 hy, one_mul, mul_one] at h2
    linarith
  have hlt : (θ K y Q).natDegree < p := by exact_mod_cast w795580.trans_lt hp
  haveI : CharP (w932892 K y) p := charP_of_injective_algebraMap' K p
  refine ⟨((Matrix.of fun i k : Fin ((θ K y Q).natDegree + 1) => (T^[i] (θ K y Q)).coeff k).det :
    v129527 K dep), ∑ i : Fin ((θ K y Q).natDegree + 1), (γ - i * w269440 p x - i), fun h =>
    hT.v121621 w337249 w029106 hlt (ZeroMemClass.coe_eq_zero.1 h), ?_, ?_, ?_, Subtype.property _⟩
  · rw [← Subalgebra.coe_val, AlgHom.map_det]
    refine w044107 (c := fun k => (k : ℝ)) fun i k => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Subalgebra.coe_val, w571671]
    convert w041302 (y := y) (w627884 hγ (Finsupp.single x 1) i) k using 2
    simp [hdx, w857396 hy]
  · have w528902 : 0 ≤ γ := (Nat.cast_nonneg _).trans w795580
    refine (Finset.sum_le_card_nsmul _ _ γ fun i _ => ?_).trans ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), (w267481 (p := p) x).le]
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) w528902
  · obtain ⟨g, hg⟩ := w261480 fun i : Fin ((θ K y Q).natDegree + 1) =>
      hT.w872175 (θ K y Q) i
    have he := congrArg (ε K y) hg
    rw [w540656, map_sum] at he
    rw [he]
    refine Ideal.sum_mem _ fun i _ => ?_
    simp only [map_smul, w571671, w027261]
    refine Ideal.mul_mem_left _ _ (w796004 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.lt_succ_iff.1 i.2).trans hlt.le
    rw [hdx]
    nlinarith [(w267481 (p := p) x).le]

end w357961.w560388.w846893
