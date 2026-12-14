import P.M40905
import P.M47473

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w708367
open Matrix w581521.L w581521.w240050.w620167 w581521.w926680 w581521.w926680.A w399838.W
open W (w137743 v699051 w748115 w921278)
variable {D₀ : w063846} {H d : ℕ}
theorem _root_.w399838.W.w918047 (D : w063846) (K : Type) [CommRing K] (a) : ad D.L K (Pi.single a 1) = (D.L.c a).map (↑) := by
  simp [ad, Pi.single_apply]
theorem _root_.w399838.W.w585816 (s₀ : v699051 D₀) {s : w427199 D₀.n ℚ} (h : ∀ ω ∈ w137743 D₀, ω * s = s * ω) : 
    s ∈ Algebra.adjoin ℚ (Set.range fun a => ad D₀.L ℚ (Pi.single a 1)) := by
  let R := Algebra.adjoin ℚ (Set.range fun x => toLinAlgEquiv' (ad D₀.L ℚ x))
  haveI : Nontrivial (w295602 D₀.n ℚ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 s₀.1
    haveI : Nonempty (Fin D₀.n) := ⟨i⟩
    infer_instance
  haveI : IsSimpleModule R (w295602 D₀.n ℚ) := 
    { eq_bot_or_eq_top := fun U => Or.imp (Submodule.restrictScalars_eq_bot_iff _ _ _).1
        (Submodule.restrictScalars_eq_top_iff _ _ _).1
        (s₀.2 (U.restrictScalars ℚ) fun x y m => U.smul_mem (⟨_, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : R) m) }
  obtain ⟨⟨r, hr⟩, e⟩ := jacobson_density (R := R) ⟨s.mulVecLin.toAddHom, fun φ v => by
    have k : ∀ v, LinearMap.toMatrix' (φ.restrictScalars ℚ) *ᵥ v = φ v := fun v => LinearMap.toMatrix'_mulVec _ v
    have := h (LinearMap.toMatrix' (φ.restrictScalars ℚ)) fun z => mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, k, k]
      exact φ.map_smul (⟨_, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : R) v)
    change s *ᵥ φ v = φ (s *ᵥ v)
    rw [← k, ← k, mulVec_mulVec, mulVec_mulVec, this]⟩ (Finset.univ.image fun i => Pi.single i 1)
  obtain rfl : s = toLinAlgEquiv'.symm r := Matrix.ext fun i j => by
    have := congrFun (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
    change (s *ᵥ _) i = r _ i at this
    rw [mulVec_single_one] at this
    refine this.trans (congrFun (congrArg r (funext fun k => by simp [Pi.single_apply])) i)
  refine Algebra.adjoin_le (S := Subalgebra.comap toLinAlgEquiv'.symm.toAlgHom
    (Algebra.adjoin ℚ (Set.range fun a => ad D₀.L ℚ (Pi.single a 1)))) ?_ hr
  rintro _ ⟨x, rfl⟩
  show toLinAlgEquiv'.symm _ ∈ Algebra.adjoin ℚ _
  rw [AlgEquiv.symm_apply_apply, ad]
  exact sum_mem fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range.2 ⟨a, w918047 _ _ a⟩)) _
theorem _root_.w399838.W.ext (s₀ : v699051 D₀) {s : w427199 D₀.n ℚ} (h : ∀ ω ∈ w137743 D₀, ω * s = s * ω) (hc : ∀ i j k, |D₀.L.c i j k| ≤ H) (hd : w921278 d s) :
    ∃ c ≤ w821038 D₀.n H * d + D₀.n * D₀.n, ∀ D ι N X, w748115 D₀ D ι N X →
      ∃ t, t * ι = ι * s ∧ (∀ ω ∈ w137743 D, ω * t = t * ω) ∧ w921278 ((N + 2) ^ c) t := by
  obtain ⟨ρ, _, w, q, C, l, q0, ql, e⟩ := v333374 ℚ hc (w918047 D₀ ℚ)
  replace e := (eq_inv_smul_iff₀ (Int.cast_ne_zero.2 q0)).2 (e s (w585816 s₀ h)).symm
  obtain ⟨u, u0, u1, w780697⟩ := w773418.1 hd
  refine ⟨_, le_rfl, fun D ι N X b => ?_⟩
  obtain ⟨v, v0, v1, v2⟩ := w773418.1 b.1
  have k : ∀ w : List (Fin D₀.n), ∃ t : w427199 D.n ℚ, t * ι = ι * (w.map fun a => ad D₀.L ℚ (Pi.single a 1)).prod ∧
      (∀ ω ∈ w137743 D, ω * t = t * ω) ∧ ∀ i j, (v : ℚ) ^ w.length * t i j ∈ (⊥ : Subring ℚ) := fun w => by
    induction w with
    | nil => exact ⟨1, by simp, by simp, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
    | cons a w k =>
      obtain ⟨t, t1, t2, w823203⟩ := k
      refine ⟨ad D.L ℚ (ι *ᵥ Pi.single a 1) * t, by rw [Matrix.mul_assoc, t1, ← Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc]; rfl,
        fun ω m => by rw [← mul_assoc, m, mul_assoc, t2 ω m, mul_assoc], fun i j => ?_⟩
      rw [mul_apply, Finset.mul_sum, List.length_cons, pow_succ']
      refine sum_mem fun k _ => mul_mul_mul_comm (v : ℚ) _ _ (t k j) ▸ mul_mem ?_ (w823203 k j)
      rw [ad, Matrix.sum_apply, Finset.mul_sum, mulVec_single_one]
      exact sum_mem fun l _ => by
        rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; exact mul_mem (v2 l a) (intCast_mem _ _)
  choose t t1 t2 w823203 using k
  refine ⟨(q : ℚ)⁻¹ • ∑ l, (∑ p, C l p * s p.1 p.2) • t (w l), .trans ?_ (congrArg (ι * ·) e.symm), fun ω m => ?_,
    w773418.2 ⟨q.natAbs * u * v ^ (D₀.n * D₀.n), by positivity, ?_, fun i j => ?_⟩⟩
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, t1]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, t2 _ ω m]
  · rw [pow_add]
    exact Nat.mul_le_mul ((Nat.mul_le_mul ql u1).trans (w962675 _ _)) (Nat.pow_le_pow_left (by omega) _)
  · have : (q.natAbs : ℚ) * (q : ℚ)⁻¹ = q.sign := by
      rw [mul_inv_eq_iff_eq_mul₀ (Int.cast_ne_zero.2 q0), ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
    rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc (q.natAbs : ℚ), mul_mul_mul_comm, this,
      Matrix.sum_apply, Finset.mul_sum]
    refine mul_mem (intCast_mem _ _) (sum_mem fun l' _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm, Finset.mul_sum, ← Nat.sub_add_cancel (l l'), pow_add, mul_assoc]
    exact mul_mem (sum_mem fun p _ => mul_left_comm (C l' p : ℚ) u _ ▸ mul_mem (intCast_mem _ _) (w780697 _ _))
      (mul_mem (pow_mem (natCast_mem _ _) _) (w823203 _ i j))
end w581521.w569026.w708367
