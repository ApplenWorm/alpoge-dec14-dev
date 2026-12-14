module
public import P.M45441
import P.M60539
import P.M18360

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w982506
open w904492 v747052.Sub
variable {k : ℕ}

abbrev w775258 (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem w160833 (R : Fin k → ℕ) : Fintype.card (w775258 R) = 2 * ∑ v, R v := by
  simp [w775258, Fintype.card_sigma, Finset.mul_sum]

def co (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (w775258 R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * w741098 (w858857 i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : w322504.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (w775258 R) := w264436 fun i => (z i.1).step (R i.1 - i.2)

private theorem w852593 {ι κ : Type} (t : Matrix κ ι ℤ) : w837720 K t = t.map (Int.castRingHom K) := rfl

theorem w560340 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    w837720 K (trunc ℤ q e * w741098 g.adjugate e) = w194193 (w837720 K g) q e := by
  have hinv : (w741098 (w837720 K g) e)⁻¹ = w837720 K (w741098 g.adjugate e) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [w852593, w852593, ← w902598, ← Matrix.map_mul, ← w582074,
      Matrix.adjugate_mul, hg, one_smul, w593872, Matrix.map_one _ (map_zero _) (map_one _)]
  have w886106 : w837720 K (trunc ℤ q e) = trunc K q e := by
    ext
    simp [w837720, trunc]
  rw [w194193, hinv, w852593, Matrix.map_mul, ← w852593, ← w852593, w886106]

variable (D : v999155 M k) {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem w867664 (hg : ∀ v, D.g v = w837720 K (w858857 v)) (one : ∀ v, (w858857 v).det = 1) (e : ℕ) :
    w837720 K (co w858857 D.R e) = Matrix.of fun i j => w194193 (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext ⟨v, j⟩ i
  rw [Matrix.of_apply, hg v, ← w560340 (one v)]
  rfl

theorem w344192 (hg : ∀ v, D.g v = w837720 K (w858857 v)) (one : ∀ v, (w858857 v).det = 1) (e : ℕ) :
    D.w915440 e = (lam D.z D.R).v663963 (w837720 K (co w858857 D.R e)) := by
  have key : ∀ x : Fin e → M.W, x ∈ ((lam D.z D.R).v663963 (w837720 K (co w858857 D.R e))).1 ↔
      ∀ v, x ∈ ((w022620 (D.z v) (D.R v)).v663963 (w194193 (D.g v) (2 * D.R v) e)).1 := fun x => by
    simp only [v747052.Sub.v205885, lam, w022620, w904492.w380618, Sigma.forall, v089970, LinearMap.coe_mk,
      AddHom.coe_mk, w867664 D hg one, Matrix.of_apply]
  rw [v999155.w086221]
  exact le_antisymm (fun x hx => (key x).2 fun v => iInf_le (fun w =>
    (w022620 (D.z w) (D.R w)).v663963 (w194193 (D.g w) (2 * D.R w) e)) v hx)
    (le_iInf fun v x hx => (key x).1 hx v)

theorem w027688 (hg : ∀ v, D.g v = w837720 K (w858857 v)) (one : ∀ v, (w858857 v).det = 1) {e : ℕ} (he : 2 * D.w492462 ≤ e) :
    (⊤ : M.Sub (Fin e)).map (w837720 K (co w858857 D.R e)) = ⊤ := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' (show ∑ v, 2 * D.R v ≤ e by
    rwa [← Finset.mul_sum])
  convert (v175771 (M := M) D.g D.det D.w560302 (fun v => 2 * D.R v) e').1 using 2
  exact congrArg (v747052.Sub.map · ⊤) (w867664 D hg one _)
end Field

theorem w675945 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have hm : ∀ j {c : ℤ}, |c| ≤ H → |p.coeff j * c| ≤ B * H := fun j c hc => by
    rw [abs_mul]; exact mul_le_mul (hp j) hc (abs_nonneg _) hB
  rcases i with _ | i <;>
    simp only [mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero, zero_add]
  · linarith [hm 0 hb, abs_nonneg (p.coeff 0 * b)]
  · linarith [abs_add_le (p.coeff i * a) (p.coeff (i + 1) * b), hm i ha, hm (i + 1) hb]

theorem w978160 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ (C a * X + C b), ← mul_assoc, pow_succ (2 * H), ← mul_assoc B]
    exact w675945 ih ha hb i

theorem w924381 {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |w741098 g e i j| ≤ (2 * H) ^ (e - 1) := by
  have h := w978160 (p := 1 * w881701 g 0 ^ (j : ℕ))
    (w978160 (B := 1) (fun n => by rw [Polynomial.coeff_one]; split_ifs <;> simp)
      (hg 0 0) (hg 0 1) _) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h

open v746865 hiding X
variable {A : v746865} (E : w494126 A k)
theorem w639017 (v : Fin k) (i j : Fin 2) : |E.w858857 v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.w858857 v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

theorem w587268 (hR : 1 ≤ E.w492462) : 1 ≤ E.H := by
  rcases k with _ | k
  · simp [w904492.v999155.w492462] at hR
  by_contra! hH
  have hz : E.w858857 0 = 0 := by
    ext i j
    simpa [show E.H = 0 by omega] using w639017 E 0 i j
  simpa [hz] using E.one 0

theorem w111518 (e : ℕ) : w027489 (w837720 ℚ (co E.w858857 E.R e)) ((2 * E.H) ^ (e - 1)) := by
  intro r j
  have hf := w924381 (g := (E.w858857 r.1).adjugate) (H := E.H) (fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [w639017 E r.1]) e
  have hint : |co E.w858857 E.R e r j| ≤ (2 * (E.H : ℤ)) ^ (e - 1) := by
    simp only [co, Matrix.mul_apply, trunc, ite_mul, one_mul, zero_mul]
    by_cases hr : (r.2 : ℕ) < e
    · rw [Finset.sum_eq_single_of_mem ⟨r.2, hr⟩ (Finset.mem_univ _)
        fun a _ ha => ite_eq_right fun h => ha (Fin.ext h.symm), ite_eq_left rfl]
      exact hf _ j
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hr (by omega), abs_zero]
      positivity
  simpa [w837720] using (by exact_mod_cast hint : |((co E.w858857 E.R e r j : ℤ) : ℝ)| ≤ _)

theorem w621608 : A.v968609 (lam E.z E.R) := w739496 fun i => (E.fin i.1).2 _

theorem w169860 (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.w420401 P (E.z v)) E.R := by
  rw [lam, lam, w445812]
  rfl

theorem w988747 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢ <;> try omega
  · have h : ((((R : ℤ) - x).toNat : ℕ) : ℝ) = (R : ℝ) - x := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ R - x)
    rw [h, sub_sub_cancel]

theorem w426952 (d : v622112 A) (ν : v001272 A) : d.w733565 ν (lam E.z E.R) = ∑ v, -d.w664959 ν (E.z v) := by
  rw [lam, d.w931814 ν (U := fun i : w775258 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - ((i.2 : ℕ) : ℝ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.w431786 ν (E.fin v) (E.int v), neg_neg, w988747 (E.R v) fun a => d.w733565 ν ((E.z v).step a),
    ← Fin.sum_univ_eq_sum_range (fun j => d.w733565 ν ((E.z v).step ((E.R v : ℝ) - j)))]

end w982506
end w357961
