import P.M54552
import P.M86607
import P.M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w442963
open Matrix MvPowerSeries w559729
open w692049 (w555103)
variable {n l p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A : Type} [CommRing A]
variable {m : ℕ}
variable {φ₀ : A →+* A} {φ : w413510 m A →+* w413510 m A} (h : w090729 p φ₀ φ) (hp : p.Prime)
include h hp
omit h hp
theorem w703192 (fb : w010274) : w886833 := fun n l H s => (fb n l H s).v817128 fun c hc => ⟨hc.1, fun Λ p μ hp cp w m R _ a ok A _ m' R' _ a'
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
