import P.M23227
import P.M19799
import P.M32929
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w473444
open Matrix w581521.L
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K]
section
variable (u : (w825663 L K).det ≠ 0)
include u
theorem rep (φ : w295602 n K →ₗ[K] K) : ∃ y, ∀ x, x ⬝ᵥ w825663 L K *ᵥ y = φ x := ⟨(w825663 L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem v253188 {y : w295602 n K} (h : ∀ x, x ⬝ᵥ w825663 L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem w737859 {y : w295602 n K} (h : ad L K y = 0) : y = 0 := v253188 u fun x => by rw [w891079, h, mul_zero, trace_zero]
theorem v668078 {δ : w427199 n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ w447472 L K)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u.isUnit).mul_left_cancel (w307637 fun a b => ?_)⟩
  have : _ = (ad L K (ad L K b *ᵥ a) * δ).trace := e (ad L K b *ᵥ a)
  rw [w891079, w343292] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, w891079, w891079, d, w343292]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm
theorem w933909 {e : w295602 n K} (h : IsNilpotent (ad L K e)) : ∃ z, (ad L K e * ad L K e) *ᵥ z = e := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L K e * ad L K e).mulVecLin) f inferInstance
  obtain ⟨y, hy⟩ := rep u φ
  have z : ad L K e *ᵥ ad L K e *ᵥ y = 0 := v253188 u fun x => by
    have : φ ((ad L K e * ad L K e) *ᵥ x) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, w519622, w519622, neg_neg] at this
  refine p ?_
  rw [← hy, w891079, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (w972923 K (Y := ad L K (ad L K e *ᵥ y)) h (by rw [w343292, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← w343292, z, w611040])))).eq_zero
end
theorem v171233 (u : (w825663 L K).det ≠ 0) {e : w295602 n K} (h : IsNilpotent (ad L K e)) {s : w427199 n K} (hs : w954675 L s)
    (w833695 : Module.End.IsSemisimple (toLin' s)) (w302158 : s *ᵥ e = e) : ∃ h f, s *ᵥ f = f ∧ ad L K e *ᵥ f = h ∧ ad L K h *ᵥ e = (2 : K) • e ∧
      ad L K h *ᵥ f = -((2 : K) • f) := by
  have c : ∀ v, s *ᵥ ad L K e *ᵥ v = ad L K e *ᵥ s *ᵥ v := fun v => by rw [hs.w059037, w302158]
  obtain ⟨z, w617143, w020316⟩ : ∃ z, ad L K e *ᵥ ad L K e *ᵥ z = -((2 : K) • e) ∧ s *ᵥ z = z := by
    obtain ⟨z, hz⟩ := w933909 u h
    have m : ∀ v, toLin' (ad L K e * ad L K e) v = ad L K e *ᵥ ad L K e *ᵥ v := fun v => by rw [toLin'_apply, mulVec_mulVec]
    obtain ⟨q, w087246, w105579, w358612⟩ := w085988 w833695 (toLin' (ad L K e * ad L K e)) fun v f => by
      rw [m] at f ⊢; rw [toLin'_apply, ← c, ← c, f, mulVec_zero]
    obtain ⟨w, a, b⟩ := w358612 (-((2 : K) • z))
    rw [m, map_neg, map_smul, toLin'_apply, hz] at b
    exact ⟨w, b, sub_eq_zero.1 (w105579 _ (sub_mem (w087246 w a) a) (by
      rw [map_sub, m, m, ← c, ← c, b, mulVec_neg, mulVec_smul, w302158, sub_self]))⟩
  obtain ⟨t, ht⟩ : ∃ t, ad L K e *ᵥ z = t := ⟨_, rfl⟩
  have st : s *ᵥ t = t := by rw [← ht, c, w020316]
  have r1 : ad L K e * ad L K z = ad L K z * ad L K e + ad L K t := by rw [← ht, w343292, add_sub_cancel]
  rw [ht] at w617143
  have r2 : ad L K e * ad L K t = ad L K t * ad L K e - (2 : K) • ad L K e := by
    rw [← w758509, sub_eq_add_neg, ← w846479, ← w617143, w343292, add_sub_cancel]
  have w080042 : ∀ v, ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = ad L K t *ᵥ ad L K e *ᵥ v := fun v => by
    rw [mulVec_add, mulVec_mulVec, r2, sub_mulVec, smul_mulVec, mulVec_smul, sub_add_cancel, mulVec_mulVec]
  have inj : ∀ v, ad L K e *ᵥ v = 0 → ad L K t *ᵥ v + (2 : K) • v = 0 → v = 0 := fun v a b => by
    have : ∀ i : ℕ, ∃ w, ad L K e ^ i *ᵥ w = v := fun i => by
      induction i with
      | zero => exact ⟨v, by simp⟩
      | succ i ih =>
        obtain ⟨w, hw⟩ := ih
        have := congrArg (· *ᵥ w) (w176622 r1 r2 i)
        have a' : ad L K e ^ (i + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
        simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, eq_neg_of_add_eq_zero_left b] at this
        have p : (i + 1 : K) ≠ 0 := by exact_mod_cast i.succ_ne_zero
        have p' : (i + 2 : K) ≠ 0 := by exact_mod_cast (i + 1).succ_ne_zero
        refine ⟨(-((i + 1) * (i + 2) : K)⁻¹) • ad L K z *ᵥ w, ?_⟩
        rw [mulVec_smul, this]
        match_scalars; field_simp; ring
    obtain ⟨k, hk⟩ := h
    obtain ⟨w, hw⟩ := this k
    rw [← hw, hk, zero_mulVec]
  obtain ⟨⟨y, w223984⟩, y2⟩ := (LinearMap.injective_iff_surjective (f := ((ad L K t).mulVecLin + (2 : K) • LinearMap.id).restrict
    (p := LinearMap.ker (ad L K e).mulVecLin) (q := LinearMap.ker (ad L K e).mulVecLin) fun v a =>
      show ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = 0 by rw [w080042, show ad L K e *ᵥ v = 0 from a, mulVec_zero])).1
    ((injective_iff_map_eq_zero _).2 fun v a => Subtype.ext (inj v.1 v.2 (congrArg Subtype.val a)))
    ⟨ad L K t *ᵥ z + (2 : K) • z, show ad L K e *ᵥ _ = 0 by rw [w080042, ht, w567354]⟩
  have w223984 : ad L K e *ᵥ y = 0 := w223984
  have y2 : ad L K t *ᵥ y + (2 : K) • y = ad L K t *ᵥ z + (2 : K) • z := congrArg Subtype.val y2
  have f1 : ad L K e *ᵥ (z - y) = t := by rw [mulVec_sub, w223984, ht, sub_zero]
  have f2 : ad L K t *ᵥ (z - y) = -((2 : K) • (z - y)) := by rw [mulVec_sub]; linear_combination (norm := module) -y2
  refine ⟨t, z - y, sub_eq_zero.1 (inj _ ?_ ?_), f1, by rw [w605519, w617143, neg_neg], f2⟩
  · rw [mulVec_sub, ← c, f1, st, sub_self]
  · have := hs.w059037 t (z - y)
    rw [st, f2, mulVec_neg, mulVec_smul] at this
    rw [mulVec_sub, ← this, f2]; module
abbrev w103826 (n : ℕ) (K : Type) [Field K] := w295602 n K →ₗ[K] w427199 n K
def w250711 : w427199 n K →ₗ[K] Module.End K (w103826 n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulLeft K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def w566685 : w427199 n K →ₗ[K] Module.End K (w103826 n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulRight K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def w717005 : w427199 n K →ₗ[K] Module.End K (w103826 n K) := LinearMap.mk₂ K (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem w807026 (A : w427199 n K) (β x) : w250711 A β x = A * β x := rfl
theorem w312133 (A : w427199 n K) (β x) : w566685 A β x = β x * A := rfl
theorem w064361 (A : w427199 n K) (β x) : w717005 A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem w292313 {a b : Module.End K (w103826 n K)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem w289135 : w119405 (w250711 (n := n) (K := K)) := ⟨w292313 fun _ _ => by rw [w807026, one_mul]; rfl, fun _ => w292313 fun _ _ => by
  simp only [Module.End.mul_apply, w807026, mul_assoc]⟩
theorem w915629 : w119405 (w566685 (n := n) (K := K)) := ⟨w292313 fun _ _ => by rw [w312133, mul_one]; rfl, fun c => w292313 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, w312133, mul_assoc]⟩
theorem w372653 : w119405 (w717005 (n := n) (K := K)) := ⟨w292313 fun _ _ => by rw [w064361, one_mulVec]; rfl, fun c => w292313 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, w064361, mulVec_mulVec]⟩
theorem w817061 (a b : w427199 n K) : Commute (w250711 a) (w717005 b) :=
  show w250711 a * w717005 b = w717005 b * w250711 a from w292313 fun _ _ => by simp only [Module.End.mul_apply, w807026, w064361]
theorem w732677 (a b : w427199 n K) : Commute (w250711 a) (w566685 b) :=
  show w250711 a * w566685 b = w566685 b * w250711 a from w292313 fun _ _ => by simp only [Module.End.mul_apply, w807026, w312133, mul_assoc]
theorem w562945 (a b : w427199 n K) : Commute (w717005 a) (w566685 b) :=
  show w717005 a * w566685 b = w566685 b * w717005 a from w292313 fun _ _ => by simp only [Module.End.mul_apply, w312133, w064361]
theorem w740013 {g : w427199 n K} (hg : Lie.v298013 L g) : ∃ s N : w427199 n K, Lie.v298013 L s ∧ Module.End.IsSemisimple (toLin' s) ∧
    s ∈ Algebra.adjoin K {g} ∧ IsNilpotent N ∧ g = s * IsNilpotent.exp N ∧ Commute s N ∧
      ∀ x, ad L K (N *ᵥ x) = N * ad L K x - ad L K x * N := by
  obtain ⟨m, m1, s, s1, w066881, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' g)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m1 s1
  have k : ∀ a ∈ (Polynomial.aeval (R := K) (toLinAlgEquiv' g)).range, ∃ b ∈ Algebra.adjoin K {g}, toLinAlgEquiv' b = a := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, Polynomial.aeval_mem_adjoin_singleton K g, (Polynomial.aeval_algHom_apply _ g p).symm⟩
  obtain ⟨m, w894543, rfl⟩ := k m m1
  obtain ⟨s, w624511, rfl⟩ := k s s1
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq] at e
  obtain ⟨j, hj⟩ := w066881
  rw [← map_pow, EmbeddingLike.map_eq_zero_iff] at hj
  have c0 := Algebra.commute_of_mem_adjoin_self w894543
  have c1 := Algebra.commute_of_mem_adjoin_singleton_of_commute w624511 c0.symm
  have us : IsUnit s := by
    convert IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ⟨j, hj⟩) hg.1 c0.symm.neg_left using 1
    rw [e]; abel
  obtain ⟨s, rfl⟩ := us
  obtain ⟨N, n1, w570428, w074350⟩ := w410350 j (s⁻¹.1 * m) (by rw [c1.units_inv_right.symm.mul_pow, pow_succ m, hj, zero_mul, mul_zero])
  have e1 : g = s * IsNilpotent.exp N := by rw [w570428, mul_add, mul_one, Units.mul_inv_cancel_left, e, add_comm]
  have c2 := w074350 s ((Commute.refl s.1).units_inv_right.mul_right c1.symm)
  obtain ⟨p, q⟩ := v975481 (w289135 (n := n) (K := K)) w372653 w915629
    w817061
    w732677
    w562945 s.inv_mul s.mul_inv c2 n1 s2.minpoly_squarefree
    (toLinAlgEquiv'.injective (by rw [← Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])) (β := w447472 L K)
    (LinearMap.ext fun x => by rw [← e1, Module.End.mul_apply, w807026, w064361, w312133]; exact hg.2 x)
  refine ⟨s, N, ⟨s.isUnit, fun x => ?_⟩, s2, w624511, n1, e1, c2, fun x => eq_sub_of_add_eq ?_⟩
  · have := LinearMap.congr_fun p x
    rwa [Module.End.mul_apply, w807026, w064361, w312133] at this
  · have := (LinearMap.congr_fun q x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, w807026, w064361, w312133] at this

theorem w290912 : w334230 := fun n L K _ _ u g hg => by
  have e : ∀ (S : Type) [CommRing S], (w825663 L S).det = ((w825663 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (w825663 L ℤ)).symm
  have u : (w825663 L K).det ≠ 0 := by rw [e] at u ⊢; exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 u)
  obtain ⟨s, N, a1, a2, a3, w560602, w531508, w142267, a7⟩ := w740013 hg
  obtain ⟨y, rfl⟩ := v668078 u a7
  have w419095 : s *ᵥ y = y := sub_eq_zero.1 (w737859 u (by rw [w550753, sub_eq_zero]; exact a1.1.mul_right_cancel ((a1.2 y).symm.trans w142267)))
  obtain ⟨h, f, r⟩ := v171233 u w560602 a1.2 a2 w419095
  exact ⟨s, y, h, f, a1, a2, a3, w560602, w531508, w419095, r⟩

end w581521.w476069.w473444
