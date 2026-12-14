import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M39144
import P.M22808
import P.M52939
import P.M99256
import P.M74828
import P.M58183
import P.M91930

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w802562 {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ} {y : w529675 (Fin g) r → k} (h : w273579 ζ D ⊤ y) :
    w273579 (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → w529675 (Fin g) r) M, row m (e ζ) M = e (row m ζ M) := fun m M => by
    simp only [row, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → w529675 (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem w419038 (z : r ≠ 0) {D : ℕ} {y : w529675 (Fin g) r → ℂ} (h : w273579 (ex (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (w529675 (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ w620957 g r, eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ := (w353565.H.w964807 id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (w581994 z x).1 (fun Ω s => (hx (w733006 r Ω)).symm.trans (w309431.w496364.w161392 (fun c => ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ => eval (c • w733006 r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem w742575 (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (v071449 g) + 1) → w529675 (Fin g) r → ℂ, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ w620957 g r, eval (fun j => L j ⬝ᵥ v) Q = 0) {y : w529675 (Fin g) r → ℂ}
    (p : w313887 (y · ≠ 0)) (h : w273579 (ex (1 / r ^ 2)) D ⊤ y) : y ∈ w620957 g r := by
  obtain ⟨o, c, u₀, s₀⟩ := w562665 (g := g)
  have im := fun u (s : u ∈ {u : v071449 g | w421579 (w942729 u)}) => w066398 ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : v071449 g | w421579 (w942729 u)}, v990159 r u ∈ w620957 g r := fun u s => w803734 ▸ ⟨u, s, rfl⟩
  obtain ⟨I, w584435, hI⟩ := w309431.w496364.w340623 o c ⟨u₀, s₀⟩ (w422896 (r := r))
  obtain ⟨w, hw⟩ := w309431.w496364.w597986 (w422896 u₀ s₀) (im u₀ s₀)
  have a := w309431.w496364.v036057 w584435 D₁ (X ∘ w) (fun Q q => hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [w048603]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k => w419038 z h k (by
        rw [← w803734]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using w368908 ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine v417229 d z ?_ p
  rw [← w803734]
  refine w407061 o c w422896 im (fun t => ?_) (x := ∏ i, X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, v990159] using b₂
  · rw [w803734] at k ⊢
    refine v417229 d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem w986028 {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (s : w421579 Ω) :
    w313887 fun b : w529675 (Fin g) r => w385834 Ω (v382633 (w837989 b)) ≠ 0 := w368908 ((by norm_num : 2 ∣ 8).trans d) z s

open w353565.H in
theorem w212951 : ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : w529675 (Fin g) r → k, w313887 (y · ≠ 0) →
      w273579 ζ (D (g + r)) ⊤ y → w044580 e y := by
  obtain ⟨A, w929975, hA⟩ := w312980
  obtain ⟨B, w010438, hB⟩ := w177381 w929975
  have q := w772837.mul w772837
  refine ⟨_, ((q.add (w184465 2)).mul (((w010438.v888293.mul (q.add (w184465 3))).pow (q.add (w184465 1))).add
    (w184465 1))).1, fun g r k _ e ζ w112077 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ := w742575 d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ := w309431.w496364.w153256 (fun u : w620957 g r => u.1) (hA g r ((by norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (v071449 g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (w112077 ▸ w802562 e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, w733006]

end w357067.K.w196953

end
