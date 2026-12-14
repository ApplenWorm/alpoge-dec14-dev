import P.M21189
import P.M04601
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w442963
open Matrix MvPowerSeries w559729
open w692049 (w555103)

variable {n l p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A : Type} [CommRing A]

theorem w759003 (d : Derivation ℤ A A) (M N : w427199 n A) : (M * N).map d = M.map d * N + M * N.map d := by
  ext i j
  simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem w742129 (d : Derivation ℤ A A) (M : w427199 n A) (v : w295602 n A) : d ∘ (M *ᵥ v) = M.map d *ᵥ v + M *ᵥ (d ∘ v) := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
theorem w769481 (d : Derivation ℤ A A) (v : w295602 n A) : (ad H.L A v).map d = ad H.L A (d ∘ v) := by
  ext i j
  simp [w158843, mul_comm]
theorem w138027 {I : Ideal A} {M : w427199 n A} (h : ∀ i j, M i j ∈ I) (P Q : w427199 n A) (i j) : (P * (M * Q)) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact sum_mem fun _ _ => I.mul_mem_left _ (sum_mem fun _ _ => I.mul_mem_right _ (h _ _))
theorem w098465 (d : w927134 A) (a b : A) : d (a * b) = a * d b + b * d a := d.leibniz a b
theorem w592690 (d : w927134 A) : d 1 = 0 := d.map_one_eq_zero
theorem w037234 (d : w927134 A) (a : A) (k : ℕ) : d (a ^ k) = k * (a ^ (k - 1) * d a) := by
  rw [d.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
def w822237 {R : Type} [CommRing R] [Algebra R A] (d : Derivation R A A) : w927134 A := d.restrictScalars ℤ
variable (p H μ A) in
def w926911 : w427199 n A := diagonal fun i => (p : A) ^ (1 + H.wt i ⬝ᵥ μ).toNat
theorem w409290 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) : w926911 p H μ A * w237790 p H μ A = (p : A) ^ 2 • 1 := by
  rw [w926911, w237790, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr 1
  ext i
  have := abs_le.1 (w i)
  rw [← pow_add]; congr 1; omega

variable {m : ℕ}
def v592540 (i : Fin m) : w927134 (w413510 m A) := w822237 (pderiv i)
theorem w277546 (i : Fin m) (c : A) : v592540 i (C c : w413510 m A) = 0 := pderiv_C
variable {φ₀ : A →+* A} {φ : w413510 m A →+* w413510 m A} (h : w090729 p φ₀ φ) (hp : p.Prime)
include h hp
theorem w353377 (i) : φ (X i) ∈ w165267 (Fin m) A := h.2.2.1 i ▸ Ideal.pow_mem_of_mem _ (w598701 i) _ hp.pos
theorem w024962 {k} {f : w413510 m A} (a : f ∈ w165267 (Fin m) A ^ k) : φ f ∈ w165267 (Fin m) A ^ k :=
  w015248 (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact w353377 h hp i)) a
theorem w531895 (d : w927134 (w413510 m A)) (h0 : ∀ c, d (C c) = 0) (f) : d (φ f) = ∑ i, d (φ (X i)) * φ (v592540 i f) :=
  v113546 inferInstance φ (w353377 h hp) d (fun c => by rw [h.2.2.2, h0]) f
omit h hp

theorem w120220 (fb : w920562) : w711959 := fun n l H s => (fb n l H s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w m R _ a ok A _ m' R' _ a'
    Λ' m'' φ₀ φ x x' G G' Γ w594483 h f f' w067924 => by
  have w384715 := lift hp h.2.1 h.2.2.1 h.2.2.2
  have F := (((hc.2 Λ p μ hp cp w m R a ok _ φ x (v758983 h.1) w384715).2 G f).2.1)
  obtain ⟨⟨g, hg, e⟩, F', -⟩ := (hc.2 Λ' p μ hp cp w m' R' a' w594483 _ φ x' (v758983 h.1) w384715).2 G' f'
  let θ : w927134 (w413510 m'' A) → w427199 n (w413510 m'' A) := fun d => Γ.map d + Γ * ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) -
    ad H.L _ (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
  have om : ∀ (d : w927134 (w413510 m'' A)), (∀ c, d (C c) = 0) → ∀ {k} (t : Fin k → w413510 m'' A) (B : Fin k → w295602 n (w413510 m'' A)),
      ad H.L _ (∑ j, d (φ (t j)) • fun c => φ (B j c)) =
        ∑ i, d (φ (X i)) • (ad H.L _ (∑ j, v592540 i (t j) • fun c => B j c)).map φ := fun d h0 k t B => by
    simp only [← w600122, ← L.w758509, ← L.w963047]
    congr 1
    ext1 c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w531895 h hp d h0 (t j), Finset.sum_mul]
    simp only [mul_assoc]
  have key : ∀ d : w927134 (w413510 m'' A), (∀ c, d (C c) = 0) → G' * θ d = (∑ i, d (φ (X i)) • (θ (v592540 i)).map φ) * G := fun d h0 => by
    have e1 := congrArg (·.map d) w067924
    have e2 := F d
    have w694113 := F' d
    simp only [w759003] at e1
    simp only [w373940, RingHom.comp_apply] at e2 w694113
    have w033666 : ∑ i, d (φ (X i)) • (θ (v592540 i)).map φ = (Γ.map φ).map d +
        Γ.map φ * ad H.L _ (∑ j, d (φ (x (a.t j))) • fun c => φ (x (a.A j c))) -
        ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) * Γ.map φ := by
      rw [om d h0, om d h0, show (Γ.map φ).map d = ∑ i, d (φ (X i)) • (Γ.map (v592540 i)).map φ from Matrix.ext fun i j => by
        simpa [Matrix.sum_apply] using w531895 h hp d h0 (Γ i j), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [θ, ← RingHom.mapMatrix_apply φ, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    rw [w033666]
    simp only [θ]
    replace w067924 : _ = _ := w067924
    generalize ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) = u at *
    generalize ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) = v at *
    linear_combination (norm := noncomm_ring) e1 + w067924 * u + Γ.map φ * e2 - w694113 * Γ - v * w067924
  have all : ∀ k, ∀ d : w927134 (w413510 m'' A), (∀ c, d (C c) = 0) → ∀ i j, θ d i j ∈ w165267 (Fin m'') A ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun d h0 i j => w054314 (h.1.1.pow 2) ?_
      have := w138027 (I := w165267 (Fin m'') A ^ (k + 1)) (M := ∑ i, d (φ (X i)) • (θ (v592540 i)).map φ) (fun i j => by
        rw [Matrix.sum_apply]
        refine sum_mem fun q _ => w657277 ?_ (w024962 h hp (ih _ (w277546 q) i j))
        rw [h.2.2.1, w037234]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
          (Ideal.pow_mem_of_mem _ (w598701 q) _ (by have := hp.two_le; omega))))
        (g⁻¹ * w926911 p H μ _) G i j
      rwa [← key d h0, e, ← mul_assoc, mul_assoc g⁻¹, ← mul_assoc (w926911 p H μ _), w409290 w, smul_mul_assoc, one_mul,
        mul_smul_comm, nonsing_inv_mul _ (w433939 hg), smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
        ← map_natCast (C : A →+* w413510 m'' A), ← map_pow] at this
  exact fun d h0 => sub_eq_zero.1 (Matrix.ext fun i j => v750018 inferInstance fun k => all k d h0 i j)⟩

end w581521.w380013.w442963
