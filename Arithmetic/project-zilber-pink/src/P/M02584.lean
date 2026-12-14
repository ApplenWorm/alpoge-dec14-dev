import P.M02070
import P.M75553
import P.M71594

namespace w595962

open w242173.K Matrix w277889

theorem w864992 {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {c : Λ → ℂ} {n : Λ → σ →₀ ℕ}
    (hc : ∀ l, w624957 (((n l).degree + 2) ^ A) (c l))
    (hn : ∀ d, ∃ s : Finset Λ, s.card ≤ (d.degree + 2) ^ B ∧ ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * w759223 (n l) ξ) :
    w787938 H (A + B) fun ξ => ∑' l, c l * w759223 (n l) ξ := by
  choose s hcard hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun ξ hξ => ?_, fun d => ?_⟩
  · refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
    convert hasSum_fintype _ using 1
    change (∑ x : {l // n l = d}, c x) * _ = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by simp [x.2]
  · refine (w624957.v078602 (n := (d.degree + 2) ^ A) fun x _ => by simpa [x.2] using hc x.1).mono ?_
    rw [pow_add, mul_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (hcard d))
    simpa using Fintype.card_le_of_injective _ (hi d)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def v495401 (v : ν → ℤ) : Sym2 ν →₀ ℕ := Finsupp.equivFunOnFinite.symm
  (Sym2.lift ⟨fun i j => (v i + v j).natAbs ^ 2, fun i j => by simp only [add_comm]⟩)

omit [DecidableEq ν] in
private theorem w815599 (v : ν → ℤ) (i j : ν) : v495401 v s(i, j) = (v i + v j).natAbs ^ 2 := rfl

omit [DecidableEq ν] in
private theorem w939013 (v : ν → ℤ) (i : ν) : (v i).natAbs ≤ (v495401 v).degree := by
  refine le_trans ?_ (Finsupp.le_degree s(i, i) _)
  rw [w815599]
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

theorem w294183 {M : ℕ} {x : ν → ℂ} {v : ν → ℤ} (h : ∀ i, M * x i = v i) (ξ : Sym2 ν → ℂ) :
    x ⬝ᵥ v348260 M ξ *ᵥ x = ∑ s, v495401 v s * ξ s := by
  let a : ν × ν → ℂ := fun p => v p.1 * v p.2 + v p.1 ^ 2 + if p.1 = p.2 then 2 * (v p.1 : ℂ) ^ 2 else 0
  have h1 : x ⬝ᵥ v348260 M ξ *ᵥ x = ∑ p : ν × ν, a p * ξ s(p.1, p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v348260, mulVec, dotProduct, of_apply, a, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← h, Finset.mul_sum, Finset.sum_mul]
    rw [add_assoc, add_comm (∑ k, (M * x i) ^ 2 * ξ s(i, k))]
    congr 2
    · exact funext fun j => by ring
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, ← Finset.sum_fiberwise Finset.univ fun p : ν × ν => s(p.1, p.2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction s using Sym2.ind with
  | h i j =>
    have h2 : (Finset.univ.filter fun p : ν × ν => s(p.1, p.2) = s(i, j)) = {(i, j), (j, i)} := by
      ext p
      simp [Prod.ext_iff]
    have h3 : ((v495401 v s(i, j) : ℕ) : ℂ) = (v i + v j) ^ 2 := by
      rw [w815599, ← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
      push_cast
      rfl
    rw [h2, h3]
    obtain rfl | hij := eq_or_ne i j
    · simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton, a, ite_true]
      ring
    · rw [Finset.sum_pair fun e => hij (congrArg Prod.fst e)]
      simp only [a, ite_eq_right hij, ite_eq_right hij.symm, Sym2.eq_swap (a := j)]
      ring

omit [DecidableEq ν] in
theorem w595310 {M : ℕ} (b : w529675 ν M) (l : ν → ℤ) :
    IsOfFinOrder (ex ((fun i => 2 * (l i : ℂ) + (v749107 b).1 i) ⬝ᵥ w040329 (v749107 b).2)) := by
  rw [ex, dotProduct, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => ?_
  have h0 := (b.1 i).pos
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I ((2 * l i * M + (b.1 i : ℕ)) * (b.2 i : ℕ))]
  congr 1
  simp only [v749107, w040329]
  push_cast
  field_simp

end

theorem w894985 {g M : ℕ} (b : w529675 (Fin g) M) (n : ℕ) : ∃ s : Finset (Fin g → ℤ),
    s.card ≤ (n + 2) ^ (2 * g) ∧ ∀ l, (∀ i, (M * l i + (b.1 i : ℕ) : ℤ).natAbs ≤ n) → l ∈ s := by
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n, ?_, fun l hl => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, Int.card_Icc]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    push_cast
    nlinarith [Int.natCast_nonneg n]
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h1 : |M * l i + (b.1 i : ℕ)| ≤ (n : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hl i
    have h2 : ((b.1 i : ℕ) : ℤ) < M := by exact_mod_cast (b.1 i).2
    have h3 : (0 : ℤ) ≤ (b.1 i : ℕ) := Int.natCast_nonneg _
    refine le_trans ?_ h1
    rcases le_or_gt 0 (l i) with h | h
    · rw [abs_of_nonneg h]
      exact le_trans (by nlinarith) (le_abs_self _)
    · rw [abs_of_neg h]
      exact le_trans (by nlinarith) (neg_le_abs _)

theorem w397289 {g M A : ℕ} (b : w529675 (Fin g) M) {p : (Fin g → ℤ) → ℤ} {w : (Fin g → ℤ) → ℂ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) l, (∀ i, M * w356441 (v749107 b) l i = v i) → w l = p v)
    (hs : ∀ Ω, w421579 Ω → Summable fun l => w l * term Ω (v749107 b) l) :
    w787938 {ξ | w421579 (v348260 M ξ)} (A + 2 * g) fun ξ => ∑' l, w l * term (v348260 M ξ) (v749107 b) l := by
  have hM : ∀ i : Fin g, (M : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ := fun l => p (v l) * ex ((fun i => 2 * (l i : ℂ) + (v749107 b).1 i) ⬝ᵥ w040329 (v749107 b).2)
  have w573381 : ∀ l i, (M : ℂ) * w356441 (v749107 b) l i = v l i := fun l i => by
    have := hM i
    simp only [w356441, v749107, v]
    push_cast
    field_simp
  have w220495 : ∀ ξ l, w l * term (v348260 M ξ) (v749107 b) l = c l * w759223 (v495401 (v l)) ξ := fun ξ l => by
    rw [hw _ l (w573381 l), term, w294183 (w573381 l), w759223, ex, mul_add, Complex.exp_add]
    simp only [c, ex]
    ring
  simp only [w220495]
  refine w864992 (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((w624957.v456241 (p (v l))).mul (.w251297 (w595310 b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (w939013 (v l)))
  · obtain ⟨s, hs, hl⟩ := w894985 b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ w939013 (v l) i⟩
  · simpa only [w220495] using hs _ hξ

theorem w048753 : w735769 := by
  intro g M b j
  have key := w397289 (A := 2) b (p := fun v => j.elim 1 v)
    (w := fun l => j.elim 1 (fun _ => (M : ℂ)) * j.elim 1 (w356441 (v749107 b) l)) (fun v n h => ?_)
    (fun v l h => by cases j <;> simp [h]) fun Ω h => ?_
  · rw [add_comm] at key
    simpa only [mul_assoc, tsum_mul_left, ← w197430] using key
  · cases j with
    | none => exact Nat.one_le_pow _ _ (by omega)
    | some i => exact (h i).trans (by nlinarith)
  · simpa only [mul_assoc] using
      (w084119 h.2 (v749107 b) j).of_norm.mul_left (j.elim 1 fun _ => (M : ℂ))

end w595962
