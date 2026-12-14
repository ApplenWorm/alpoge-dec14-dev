module
public import P.M62172
import P.M53441

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def w652669 (c : ℝ) (Q : v129527 K dep) : Ideal (v129527 K dep) := Ideal.span {x | ∃ I : v174850 dep, v957260 p 1 I ≤ c ∧ x = D p K I Q}

theorem w542307 [CharP K p] [Infinite K] {y : v973332 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : v129527 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ w548977 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ w652669 p 1 Q ∧
      Q₁ ∈ supported K {u : v973332 dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := w425627.v263823 (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := w425627.θ K y Q with hf
  have w029106 : f ≠ 0 := fun h => hQ (by rw [← w425627.w027261 (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * w269440 p y = 1 := by rw [w425627.w857396 hy, Pi.one_apply, one_mul]
  have hdx : v957260 p 1 (Finsupp.single x 1) = w269440 p x := by
    rw [w425627.w221478, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : v129527 K dep) ≠ 0 := fun h =>
      w029106 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := w423200.1 (w425627.w041302 hγ f.natDegree) a ha
    have h2 := w073840 (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have w350140 : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (w425627.w932892 K y) p := charP_of_injective_algebraMap (algebraMap K (w425627.w932892 K y)).injective p
  have w631905 : w425627.w279396 (w425627.conj K y E) := w425627.w156745 hy x
  have w432456 (g : Polynomial (w425627.w932892 K y)) : (w425627.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← w425627.w619835 g, w425627.w656520, hxp, w425627.w657986]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((w425627.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : w425627.w932892 K y), ∑ i : Fin (f.natDegree + 1), (γ - i * w269440 p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => w631905.v121621 w432456 w029106 w350140 (Subtype.ext h)
  · have w557112 : ((M.det : w425627.w932892 K y) : v129527 K dep) = ((w425627.w932892 K y).val.mapMatrix M).det :=
      AlgHom.map_det (w425627.w932892 K y).val M
    rw [w557112]
    refine w425627.w044107 (c := fun k => (k : ℝ)) fun i k => ?_
    have := w425627.w041302 (y := y) (w425627.w627884 hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← w425627.w656520] at this
  · have w528902 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * w269440 p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (w267481 (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := w425627.w261480 fun i : Fin (f.natDegree + 1) => w631905.w872175 f i
    rw [← w425627.w540656, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, w425627.w656520, w425627.w027261]
    refine Ideal.mul_mem_left _ _ (w425627.w796004 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans w350140.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (w267481 x).le

end w357961.w560388.w846893
