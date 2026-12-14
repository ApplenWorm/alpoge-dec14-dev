import P.M65533
import P.M78420

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w620167
open Matrix Complex Filter Topology w581521.L
open NormedSpace (exp)
variable {D : w063846} {e : w427199 D.n ℝ} {u v : w295602 D.n ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem w833574 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ δ) 0 :=
  (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const δ 0)).congr_deriv (by simp)
open scoped Matrix.Norms.Operator in
theorem w287158 {n : ℕ} (A : w427199 n ℝ) (x : w295602 n ℝ) (l : w295602 n ℝ →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => l (exp (t • A) *ᵥ x)) (l (A *ᵥ x)) 0 := w833574 A (l ∘ₗ toLin'.toLinearMap.flip x)
end

variable (D) in
abbrev v424036 : Submodule ℝ (w295602 D.n ℝ) := Submodule.span ℝ D.X
variable (D) in
def w290879 (v : w295602 D.n ℝ) : Prop := ∀ y ∈ D.X, ad D.L ℝ y *ᵥ v = 0
theorem w347119 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem v959090 {g g' : w427199 D.n ℝ} (a : w954675 D.L g) (i : g * g' = 1) (h : u ∈ D.X) (k : g *ᵥ u ∈ D.X) (w573381 : v ∈ D.X) : g *ᵥ v ∈ D.X :=
  (w770728 k).le ((isPreconnected_connectedComponentIn.image (g *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn ⟨u, h, rfl⟩
      (by rintro _ ⟨w, m, rfl⟩; exact a.w715738 i (w915505 m)) ⟨v, w573381, rfl⟩)
theorem v714870 (Z : w295602 D.n ℝ) (h : v ∈ v424036 D) : ad D.L ℝ Z *ᵥ v ∈ v424036 D :=
  (Submodule.span_le (p := (v424036 D).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y hy =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (v424036 D) _).1 fun l hl => (w287158 _ y l).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun t => (Submodule.mem_dualAnnihilator l).1 hl _
        (Submodule.subset_span (by rw [← w758509]; exact w421469 _ hy))))) h
theorem w014925 (Z : w295602 D.n ℝ) (h : v ∈ v424036 D) : ad D.L ℝ v *ᵥ Z ∈ v424036 D := by rw [w605519]; exact neg_mem (v714870 Z h)
theorem w290879.v424036 (h : w290879 D v) (hu : u ∈ v424036 D) : ad D.L ℝ v *ᵥ u = 0 :=
  (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ v).mulVecLin)).2
    (fun y hy => show ad D.L ℝ v *ᵥ y = 0 by rw [w605519, h y hy, neg_zero]) hu
theorem w290879.w059037 (h : w290879 D v) (Z : w295602 D.n ℝ) : w290879 D (ad D.L ℝ Z *ᵥ v) := fun y hy => by
  rw [v511422, h y hy, mulVec_zero, add_zero, w605519, h.v424036 (w014925 Z (Submodule.subset_span hy)), neg_zero]
theorem w290879.v665726 (h : w290879 D v) (k : v ⬝ᵥ w825663 D.L ℝ *ᵥ v = 0) : v = 0 := by_contra fun z =>
  ((w396750 D.mem).dotProduct_mulVec_pos z).ne' (by
    rw [w814766, neg_mulVec, ← mulVec_mulVec, w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h _ w347119,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, k, neg_zero])
theorem w231040 (h : w290879 D v) (k : v ∈ v424036 D) : v = 0 := h.v665726 (by
  rw [w891079, show ad D.L ℝ v * ad D.L ℝ v = 0 from mulVec_injective (funext fun z => by
    rw [← mulVec_mulVec, h.v424036 (w014925 z k), zero_mulVec]), trace_zero])
theorem ex (D : w063846) : ∃ e, w705121 D e := by
  have o : ∀ w ∈ (toBilin' (w825663 D.L ℝ)).orthogonal (v424036 D), w290879 D w := fun w h y hy =>
    eq_zero_of_mulVec_eq_zero (w084195 D.mem) (dotProduct_eq_zero_iff.1 fun z => by
      rw [dotProduct_comm, ← neg_eq_zero, ← w519622, ← toBilin'_apply']
      exact h _ (w014925 z (Submodule.subset_span hy)))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (w825663 D.L ℝ)) (W := v424036 D) fun a b h => by
    rwa [toBilin'_apply', w198395, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => w231040 (o v b) a)
  refine ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c (v424036 D).subtype 0), fun y hy => (LinearMap.toMatrix'_mulVec _ _).trans
    (LinearMap.ofIsCompl_apply_left c ⟨y, Submodule.subset_span hy⟩), fun v => ?_⟩
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  rw [LinearMap.toMatrix'_mulVec, map_add, LinearMap.ofIsCompl_apply_left c ⟨a, p⟩, LinearMap.ofIsCompl_apply_right c ⟨b, q⟩]
  simpa using ⟨p, o b q⟩

section
variable {R : Type} [Field R] [CharZero R] {S T : w427199 D.n R}
variable (D) in
def w823596 (T : w427199 D.n R) : Prop := ∀ x, ad D.L R x * T = T * ad D.L R x
theorem w823596.ad (b : w823596 D T) (x : w295602 D.n R) : ad D.L R (T *ᵥ x) = T * ad D.L R x := mulVec_injective (funext fun z => by
  rw [w605519, mulVec_mulVec, b, ← mulVec_mulVec, w605519 z, mulVec_neg, neg_neg, mulVec_mulVec])
theorem w823596.v473848 (a : w823596 D S) (b : w823596 D T) : S * T = T * S := mulVec_injective (funext fun x => w304938 D.mem (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, a.ad (T *ᵥ x), b.ad (S *ᵥ x), a.ad, ← a (T *ᵥ x), b.ad, mul_assoc, a]))
theorem w823596.w825663 (b : w823596 D T) : Tᵀ * w825663 D.L R = w825663 D.L R * T := w307637 fun p q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose, w891079, w891079, b.ad, b.ad, ← mul_assoc, b]
theorem w823596.map (b : w823596 D T) {R' : Type} [Field R'] (φ : R →+* R') : w823596 D (T.map φ) := fun x => by
  have c : ∀ i, (D.L.c i).map (Int.cast : ℤ → R') * T.map φ = T.map φ * (D.L.c i).map (Int.cast : ℤ → R') := fun i => by
    have k : (D.L.c i).map (Int.cast : ℤ → R') = (w581521.ad D.L R (Pi.single i 1)).map φ := by
      ext p q; simp [w581521.ad, Pi.single_apply]
    rw [k, ← Matrix.map_mul, b, Matrix.map_mul]
  simp only [w581521.ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, c]
end

theorem w120770 {n : ℕ} {Q m m' : w427199 n ℝ} (h : Q.PosDef) (s : mᵀ * Q = Q * m') (t : (m * m').trace = 0) : m = 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := w450089 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have it : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have k : (P' * m * P)ᴴ = P' * m' * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * mᵀ * P'ᵀ * i' + it * P' * m' * P
  have z : P' * m * P = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [k, show P' * m * P * (P' * m' * P) = P' * (m * m') * P by
      linear_combination (norm := noncomm_ring) P' * m * i * m' * P, trace_mul_cycle, i, one_mul, t])
  linear_combination (norm := noncomm_ring) P * z * P' - i * m * P * P' - m * i

variable (h : w705121 D e)
include h
theorem val (a : u ∈ v424036 D) (b : w290879 D (v - u)) : e *ᵥ v = u := sub_eq_zero.1 (w231040 (fun y hy => by
  rw [show e *ᵥ v - u = v - u - (v - e *ᵥ v) by abel, mulVec_sub, b y hy, (h.2 v).2 y hy, sub_zero]) (sub_mem (h.2 v).1 a))
theorem v473848 {T : w427199 D.n ℝ} (a : ∀ u ∈ v424036 D, T *ᵥ u ∈ v424036 D) (b : ∀ v, w290879 D v → w290879 D (T *ᵥ v)) : T * e = e * T :=
  mulVec_injective (funext fun v => (mulVec_mulVec _ _ _).symm.trans ((val h (a _ (h.2 v).1) (by
    rw [← mulVec_sub]; exact b _ (h.2 v).2)).symm.trans (mulVec_mulVec v e T)))
theorem v276023 : w823596 D e := fun Z => v473848 h (fun _ => v714870 Z) fun _ k => k.w059037 Z
theorem v728589 : e * e = e := mulVec_injective (funext fun v => (mulVec_mulVec v e e).symm.trans
  (val h (h.2 v).1 fun y _ => by rw [sub_self, mulVec_zero]))
theorem v784864 (w206491 : w472343) (i j : Fin D.n) : IsAlgebraic ℚ (e i j) := by
  have t : Tendsto (fun σ : ℂ ≃+* ℂ => e.map (σ.toRingHom.comp ofRealHom)) w962180 (𝓝 (e.map ofRealHom)) :=
    tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => tendsto_inf_right (tendsto_iInf' (e p q : ℂ) tendsto_comap)
  refine (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 (w206491 _ (((((continuous_const (y := 1)).sub
    ((continuous_id.sub (continuous_const (y := e.map ofRealHom))).pow 2)).matrix_det.tendsto _).comp t).eventually_ne
      (show _ ≠ (0 : ℂ) by simp) |>.mono fun σ d => ?_))
  have s : ∀ φ : ℝ →+* ℂ, e.map φ * e.map φ = e.map φ := fun φ => by rw [← Matrix.map_mul, v728589 h]
  have c := ((v276023 h).map (σ.toRingHom.comp ofRealHom)).v473848 ((v276023 h).map ofRealHom)
  have hA := s (σ.toRingHom.comp ofRealHom)
  have hE := s ofRealHom
  refine congrFun (congrFun (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit d)).mul_right_eq_zero.1
    (show (1 - (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) ^ 2) *
      (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) = 0 from ?_))) i) j
  generalize e.map (σ.toRingHom.comp ofRealHom) = A at c hA ⊢
  generalize e.map ofRealHom = E at c hE ⊢
  linear_combination (norm := noncomm_ring) c - hA * A - hA + hA * E + hA * E - A * c - A * hE + E * hA - hE * A - hE * A -
    E * c + hE * E + hE
theorem w425014 {g : w427199 D.n ℝ} (a : w964983.w379299 D g) : g * e = e * g := by
  have i := mul_nonsing_inv g a.1.1
  refine v473848 h (fun u k => (Submodule.span_le (p := (v424036 D).comap g.mulVecLin)).2
    (fun y hy => Submodule.subset_span (a.2 y hy)) k) fun v k y hy => ?_
  have := w954675.w059037 a.1.2 (g⁻¹ *ᵥ y) v
  rwa [k _ (v959090 (w954675.v308409 a.1.2 i) (mul_eq_one_comm.1 i) (a.2 _ hy) (by
    rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]) hy), mulVec_zero, mulVec_mulVec y, i, one_mulVec, eq_comm] at this
theorem w983705 {U : w508236 D.n} (t : D.v970510 U D.y₀) {x : w295602 D.n ℚ} (m : x ∈ U) (z : e *ᵥ w729349 x = 0) : x = 0 := by
  have k : ∀ c, w825663 D.L ℝ *ᵥ w729349 c = w729349 (w825663 D.L ℚ *ᵥ c) := fun c => funext fun i => by simp [w729349, w825663, mulVec, dotProduct]
  have w040329 : w290879 D (w729349 x) := fun y hy => by simpa only [z, sub_zero] using (h.2 (w729349 x)).2 y hy
  let V : w508236 D.n :=
    { carrier := {a | ∀ c, w290879 D (w729349 c) → a ⬝ᵥ w825663 D.L ℚ *ᵥ c = 0}
      add_mem' := fun a b c p => by rw [add_dotProduct, a c p, b c p, add_zero]
      zero_mem' := fun c _ => zero_dotProduct _
      smul_mem' := fun r a b c p => by rw [smul_dotProduct, b c p, smul_zero] }
  have := t.2 V (fun a _ b q c p => by rw [w519622, q _ (by rw [← w412362]; exact p.w059037 _), neg_zero]) (by
    rintro _ ⟨-, w, rfl⟩
    refine w990276.2 fun φ c p => ?_
    have := congrArg φ (w519622 (L := D.L) D.y₀ w (w729349 c))
    rw [p _ w347119, mulVec_zero, dotProduct_zero, neg_zero, map_zero, k, dotProduct, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by
      rw [w729349, mul_comm _ (_ : ℝ), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]; rfl).trans this) m x w040329
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (w040329.v665726 (by
    rw [k]; simpa [w729349, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) this)) i)
theorem v253188 {a : w427199 D.n ℝ} (m : a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X))
    (t : ∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) : e * a = 0 := by
  obtain ⟨b, p, q⟩ : ∃ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), aᵀ * w814766 D.L D.y₀ = w814766 D.L D.y₀ * b := by
    clear t
    induction m using Algebra.adjoin_induction with
    | mem _ m =>
      obtain ⟨y, hy, rfl⟩ := m
      refine ⟨-ad D.L ℝ (w178655 D.L D.y₀ *ᵥ y), neg_mem ((Submodule.span_le (p := (Subalgebra.toSubmodule
        (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (w447472 D.L ℝ))).2 (fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩) ?_), ?_⟩
      · rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem (Submodule.subset_span hy) (Submodule.smul_mem _ _ (w014925 _ (Submodule.subset_span w347119)))
      · rw [w814766, neg_mul_neg, mul_assoc, w582246 D.mem.1, v594492 D.mem, mul_neg, ← mul_assoc, w003932, neg_mul, neg_neg, mul_assoc]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨b + c, add_mem p.1 q.1, by
        rw [transpose_add, add_mul, mul_add, p.2, q.2]⟩
    | mul _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨c * b, mul_mem q.1 p.1, by
        rw [transpose_mul, mul_assoc, p.2, ← mul_assoc, q.2, mul_assoc]⟩
  refine w120770 (m' := b * e) (w396750 D.mem) ?_ ?_
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ b, ← q, mul_assoc, w814766, mul_neg, ← mul_assoc eᵀ, (v276023 h).w825663, neg_mul, mul_assoc,
      mul_assoc, w178655, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, (Commute.pow_left (v276023 h _) 2).eq]
  · rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, v728589 h, t b p]
omit h
theorem f670928 (w206491 : w472343) : w612598 := fun D => (ex D).imp fun _ h =>
  ⟨h, v784864 h w206491, fun _ => w425014 h, fun _ t _ => ⟨fun _ => w983705 h t, fun _ => v253188 h⟩⟩

end w581521.w240050.w620167
