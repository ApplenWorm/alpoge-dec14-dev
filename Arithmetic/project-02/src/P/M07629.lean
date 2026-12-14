module
public import P.M83490
public import P.M53298

@[expose] public section

noncomputable section
namespace w387988.w430892.w869816
open NumberField MvPolynomial w439130.V

section Point
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem w557432 {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  simp [v294081.val, ha]

theorem v854966 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [w557432 z (z.A.add_mem ha hb), w557432 z ha, w557432 z hb, ← map_add]
  rfl

theorem v939105 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z (z.A.mul_mem ha hb), w557432 z ha, w557432 z hb, ← map_mul]
  rfl

theorem v701206 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [w557432 z (z.A.sub_mem ha hb), w557432 z ha, w557432 z hb, ← map_sub]
  rfl

theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem, ← map_one z.φ]
  rfl

theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem, ← map_zero z.φ]
  rfl

variable {k : Type} [Field k] [Algebra k K] {r : ℕ}

def w978319 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

variable {z} (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A)
include hk hy

theorem w713358 (p : MvPolynomial (Fin (r + 1)) k) : aeval y p ∈ z.A := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact z.A.add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact z.A.mul_mem hp (hy l)

theorem w921950 (p : MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y p) = eval₂ (w978319 z hk) (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval₂_C, w557432 z (hk a)]
    rfl
  | add p q hp hq =>
    rw [map_add, v854966 z (w713358 hk hy p) (w713358 hk hy q), hp, hq, eval₂_add]
  | mul_X p l hp =>
    rw [map_mul, aeval_X, v939105 z (w713358 hk hy p) (hy l), hp, eval₂_mul, eval₂_X]

theorem w954295 [NumberField F] (w : FinitePlace F) (R : ℕ) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : ∀ m, w ((R : F) * w978319 z hk (p.coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (z.val (aeval y p)) ≤ 1 := by
  letI : Algebra k F := (w978319 z hk).toAlgebra
  have h := w306279.w770785 w (R : F) p (fun l => z.val (y l)) hp hw
  rw [w921950 hk hy, ← map_mul]
  exact h

theorem w210408 {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y (∑ i, a i * τ i)) = ∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i)) := by
  rw [w921950 hk hy, eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, w921950 hk hy, w921950 hk hy]

end Point

theorem w004935 {k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ} {y : Fin (r + 1) → K}
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {p : MvPolynomial (Fin (r + 1)) k}
    (hp : p ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval y : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) :
    ∃ a : ι' → MvPolynomial (Fin (r + 1)) k, aeval y p = aeval y (∑ i, a i * τ i) := by
  obtain ⟨q, hq, κ, hκ, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hq
  exact ⟨a, by rw [map_add, RingHom.mem_ker.1 hκ, add_zero]⟩


end w387988.w430892.w869816
