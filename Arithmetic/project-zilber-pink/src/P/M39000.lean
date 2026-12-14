import Mathlib

set_option autoImplicit false
namespace w581521.w556393.w570399
open Matrix
variable {n : ℕ} {A : Type} [CommRing A]
theorem w668941 {W : Type} [AddCommGroup W] [Module A W] (β : (Fin n → A) →ₗ[A] (Fin n → A) →ₗ[A] W) (N M : Matrix (Fin n) (Fin n) A) :
    ∑ i, β (N *ᵥ Pi.single i 1) (M *ᵥ Pi.single i 1) = ∑ i, β ((N * Mᵀ) *ᵥ Pi.single i 1) (Pi.single i 1) := by
  have x : ∀ (M : Matrix (Fin n) (Fin n) A) i, M *ᵥ Pi.single i 1 = ∑ b, M b i • (Pi.single b 1 : Fin n → A) := fun M i => by
    rw [mulVec_single_one]; exact pi_eq_sum_univ' _
  simp only [← mulVec_mulVec, x M, x Mᵀ, mulVec_sum, mulVec_smul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_comm
theorem w898339 {V ι : Type} [Fintype ι] (r : V → Matrix (Fin n) (Fin n) A) (b : V → V → V) (c : V → V → Fin n → A) (e f : ι → V)
    (h1 : ∀ x y u v, r x *ᵥ r y *ᵥ c u v = r (b x y) *ᵥ c u v + r y *ᵥ r x *ᵥ c u v)
    (h2 : ∀ x y z, r x *ᵥ c y z = r y *ᵥ c x z - r z *ᵥ c x y + c (b x y) z - c (b x z) y - c x (b y z))
    (h3 : ∀ y z, ∑ i, r (b y (f i)) *ᵥ c (e i) z = ∑ i, r (f i) *ᵥ c (b (e i) y) z)
    (h4 : ∀ u v, ∑ i, r (f i) *ᵥ r (e i) *ᵥ c u v = c u v) (y z) :
    c y z = r y *ᵥ ∑ i, r (f i) *ᵥ c (e i) z - r z *ᵥ ∑ i, r (f i) *ᵥ c (e i) y - ∑ i, r (f i) *ᵥ c (e i) (b y z) := by
  have : ∀ y z, r y *ᵥ ∑ i, r (f i) *ᵥ c (e i) z = ∑ i, r (f i) *ᵥ (c (b (e i) y) z + r y *ᵥ c (e i) z) := fun y z => by
    simp only [mulVec_sum, mulVec_add, Finset.sum_add_distrib, ← h3]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h1 ..
  rw [this, this, ← h4 y z, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, ← mulVec_sub, ← mulVec_sub]; congr 1; abel
theorem w053241 (a : (Fin n → A) →ₗ[A] Matrix (Fin n) (Fin n) A) (alt : ∀ x y, a x *ᵥ y = -(a y *ᵥ x))
    (jac : ∀ x y z, a x *ᵥ a y *ᵥ z = a (a x *ᵥ y) *ᵥ z + a y *ᵥ a x *ᵥ z) {K g g' ψ : Matrix (Fin n) (Fin n) A}
    (w780968 : ∑ i, a (K *ᵥ Pi.single i 1) * a (Pi.single i 1) = 1) (inv : ∀ y, K * (a y)ᵀ = -(a y * K)) {I : Ideal A}
    (sq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) (gg : g * g' = 1) (hI : ∀ x i j, (a (g *ᵥ x) * g - g * a x) i j ∈ I)
    (hψ : ψ = ∑ i, a (g *ᵥ K *ᵥ Pi.single i 1) * (a (g *ᵥ Pi.single i 1) * g - g * a (Pi.single i 1))) (x) :
    (g - ψ) * a x = a ((g - ψ) *ᵥ x) * (g - ψ) := by
  have mv : ∀ (M : Matrix (Fin n) (Fin n) A) {v : Fin n → A}, (∀ i, v i ∈ I) → ∀ i, (M *ᵥ v) i ∈ I :=
    fun M v h i => show ∑ j, M i j * v j ∈ I from I.sum_mem fun j _ => I.mul_mem_left _ (h j)
  have z : ∀ {M : Matrix (Fin n) (Fin n) A} {v : Fin n → A}, (∀ i j, M i j ∈ I) → (∀ i, v i ∈ I) → M *ᵥ v = 0 :=
    fun {M v} h h' => funext fun i => show ∑ j, M i j * v j = 0 from Finset.sum_eq_zero fun j _ => sq _ (h i j) _ (h' j)
  have az : ∀ {v w : Fin n → A}, (∀ i, v i ∈ I) → (∀ i, w i ∈ I) → a v *ᵥ w = 0 := fun {v w} h => z fun i j => by
    have := congrFun (alt v (Pi.single j 1)) i
    rw [mulVec_single_one] at this
    exact (show a v i j = _ from this) ▸ I.neg_mem (mv _ h i)
  let c := fun x y => a (g *ᵥ x) *ᵥ g *ᵥ y - g *ᵥ a x *ᵥ y
  have ce : ∀ x y, (a (g *ᵥ x) * g - g * a x) *ᵥ y = c x y := fun x y => by rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have w151872 : ∀ x y i, c x y i ∈ I := fun x y i => by
    rw [← ce, mulVec, dotProduct]; exact I.sum_mem fun j _ => I.mul_mem_right _ (hI x i j)
  have w294099 : ∀ y, ψ *ᵥ y = ∑ i, a (g *ᵥ K *ᵥ Pi.single i 1) *ᵥ c (Pi.single i 1) y := fun y => by
    rw [hψ, sum_mulVec]; exact Finset.sum_congr rfl fun i _ => by rw [← mulVec_mulVec, ce]
  have w419491 : ∀ y i, (ψ *ᵥ y) i ∈ I := fun y i => by
    rw [w294099, Finset.sum_apply]; exact I.sum_mem fun j _ => mv _ (w151872 _ _) i
  have w391106 : ∀ x {w : Fin n → A}, (∀ i, w i ∈ I) → a (g *ᵥ x) *ᵥ w = g *ᵥ a x *ᵥ g' *ᵥ w := fun x w h => by
    have := z (hI x) (mv g' h)
    rwa [ce, sub_eq_zero, mulVec_mulVec w, gg, one_mulVec] at this
  have H := w898339 (fun x => a (g *ᵥ x)) (fun x y => a x *ᵥ y) c (Pi.single · 1) (K *ᵥ Pi.single · 1) (fun x y u v => by
      have := az (w151872 x y) (w151872 u v)
      rw [map_sub, sub_mulVec] at this
      linear_combination jac (g *ᵥ x) (g *ᵥ y) (c u v) + this)
    (fun x y z => by
      have := congrArg (g *ᵥ ·) (jac x y z)
      have h := congrArg (g *ᵥ ·) (alt (a x *ᵥ z) y)
      simp only [c, mulVec_sub, mulVec_add, mulVec_neg] at this h ⊢
      linear_combination jac (g *ᵥ x) (g *ᵥ y) (g *ᵥ z) + alt (a (g *ᵥ x) *ᵥ g *ᵥ y) (g *ᵥ z) - this - h +
        alt (g *ᵥ y) (g *ᵥ a x *ᵥ z) - alt (g *ᵥ z) (g *ᵥ a x *ᵥ y))
    (fun y z => by
      have := w668941 (LinearMap.mk₂ A (fun u v => a (g *ᵥ u) *ᵥ c v z) (by simp [mulVec_add, add_mulVec])
        (by simp [mulVec_smul, smul_mulVec]) (fun u v w => by simp only [c, mulVec_add, add_mulVec, map_add, mulVec_sub]; abel)
        (by simp [c, mulVec_smul, smul_mulVec, ← smul_sub, -mulVec_mulVec])) K (-a y)
      simp only [LinearMap.mk₂_apply, transpose_neg, mul_neg, inv, neg_neg, ← mulVec_mulVec, neg_mulVec, ← alt] at this
      exact this.symm)
    (fun u v => by
      have : ∀ i, a (g *ᵥ K *ᵥ Pi.single i 1) *ᵥ a (g *ᵥ Pi.single i 1) *ᵥ c u v =
          g *ᵥ (a (K *ᵥ Pi.single i 1) * a (Pi.single i 1)) *ᵥ g' *ᵥ c u v := fun i => by
        rw [w391106 _ (mv _ (w151872 u v)), w391106 _ (w151872 u v), mulVec_mulVec _ g' g, mul_eq_one_comm.1 gg, one_mulVec, ← mulVec_mulVec]
      simp only [this]
      rw [← mulVec_sum, ← sum_mulVec, w780968, one_mulVec, mulVec_mulVec, gg, one_mulVec])
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have h := H x (Pi.single j 1)
  simp only [← w294099] at h
  simp only [← mulVec_mulVec, sub_mulVec, map_sub, mulVec_sub]
  linear_combination alt (ψ *ᵥ x) (g *ᵥ Pi.single j 1) - az (w419491 x) (w419491 (Pi.single j 1)) - h

end w581521.w556393.w570399
