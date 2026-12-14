module
public import P.M90796

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606

variable (p : ℕ)

def w790197 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) : MvPolynomial (w650207 s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

def w603641 {s m : ℕ} (v : Fin s × Fin m) : w650207 s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

theorem w392052 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (w790197 p v : MvPolynomial (w650207 s m) R) = monomial (w603641 p v) 1 := by
  simp only [w790197, w603641, X, monomial_pow, one_pow, Finsupp.smul_single_one, monomial_mul_monomial,
    mul_one]

theorem w581658 {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (w112940 p) (w603641 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [w603641, map_add, Finsupp.weight_apply, w112940, Fin.val_succ]
  ring

theorem w168500 {R : Type} [CommRing R] {s m : ℕ} (q : w632181 R s m) :
    bind₁ (w790197 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • w603641 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, w392052, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]

theorem w667347 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : w632181 R s m) (hq : ∀ b, q.coeff b ∈ V) (a : w650207 s m →₀ ℕ) :
    (bind₁ (w790197 p) q).coeff a ∈ V := by
  rw [w168500, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem

theorem w068628 {R : Type} [CommRing R] {s m W : ℕ} (q : w632181 R s m) (hW : w821299 (w944057 p) W q) :
    w821299 (w112940 p) (2 * W) (bind₁ (w790197 p) q) := by
  intro a ha
  rw [w168500] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, w581658, smul_eq_mul, smul_eq_mul, w944057]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega

end w439130.w966260.w738162

theorem w439130.w966260.w738162.w489867 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w439130.w966260.w738162.w516008 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (w439130.w966260.w738162.w790197 p) q,
    w439130.w966260.w738162.w667347 p V q hq,
    w439130.w966260.w738162.w068628 p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [w439130.w966260.w738162.w790197, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, w439130.w966260.w738162.w617962, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]
