import P.M54230
import P.M07810
import P.M41786
import P.M24278

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w240050.w769822
open Matrix Complex Filter Topology w581521.L
variable {n : ℕ} {L : w148367 n} {D : w063846} {y : w295602 D.n ℝ}

theorem w600122 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : w295602 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  refine Matrix.ext fun i j => ?_
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem v481252 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : w427199 n R) (x : w295602 n R) :
    φ ∘ (M *ᵥ x) = M.map φ *ᵥ (φ ∘ x) := by
  exact funext fun i => φ.map_mulVec M x i
theorem w778835 (φ : ℂ →+* ℂ) {w : w295602 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) : ad L ℂ (φ ∘ w) ^ 3 = -ad L ℂ (φ ∘ w) := by
  have := congrArg φ.mapMatrix h
  rwa [map_pow, map_neg, RingHom.mapMatrix_apply, w600122] at this
theorem w148765 : Function.Injective (w343542 : w427199 n ℚ → w427199 n ℝ) := by
  exact map_injective Rat.cast_injective
theorem w067924 {w w' : w295602 n ℝ} (h : ad L ℝ w *ᵥ w' = 0) :
    ad L ℂ (v337716 w) * ad L ℂ (v337716 w') = ad L ℂ (v337716 w') * ad L ℂ (v337716 w) := by
  rw [← sub_eq_zero, ← w343292, w108612 w, ← w801708, h]
  exact w611040
theorem v029958 {y : w295602 n ℝ} (p : y ∈ w715738 L) {w : w295602 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) (c : ad L ℝ (re ∘ w) *ᵥ (im ∘ w) = 0)
    (k : ad L ℝ y *ᵥ (im ∘ w) = 0) : w = v337716 (re ∘ w) := by
  have h' := w778835 (starRingEnd ℂ) h
  have e : w = v337716 (re ∘ w) + I • v337716 (im ∘ w) := funext fun i => by simp [v337716, mul_comm I]
  have e' : starRingEnd ℂ ∘ w = v337716 (re ∘ w) - I • v337716 (im ∘ w) := funext fun i => Complex.ext (by simp [v337716]) (by simp [v337716])
  replace c := w067924 c
  generalize re ∘ w = a at *
  generalize im ∘ w = q at *
  have s : (ad L ℝ q)ᵀ * w814766 L y = -(w814766 L y * ad L ℝ q) := by
    have c := w343292 (L := L) y q
    rw [k, w611040] at c
    simp only [w814766, w178655, two_smul]
    linear_combination (norm := noncomm_ring) 2 * (w825663 L ℝ * (c * ad L ℝ y + ad L ℝ y * c)) -
      w003932 (L := L) q * (1 + 2 * ad L ℝ y ^ 2)
  have z : ∀ (r : ℝ) x, ad L ℝ q *ᵥ x = r • x → r • x = 0 := fun r x a => by_contra fun n => by
    have b := (w396750 p).dotProduct_mulVec_pos (right_ne_zero_of_smul n)
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ x) s
    simp only [← mulVec_mulVec, neg_mulVec, dotProduct_mulVec x (ad L ℝ q)ᵀ, vecMul_transpose, a, mulVec_smul, smul_dotProduct,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at this
    exact mul_ne_zero (left_ne_zero_of_smul n) b.ne' (by rw [star_trivial]; linarith)
  rw [e', w550753, w758509] at h'
  rw [e, w512220, w758509] at h
  have : ad L ℂ (v337716 q) = 0 := w738026 (h := fun b : Bool => ad L ℂ (v337716 a) + (if b then I else -I) • ad L ℂ (v337716 q))
    (fun b => ⟨by cases b <;> simpa only [if_true, if_false, Bool.false_eq_true, neg_smul, ← sub_eq_add_neg], fun b' => by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c]; module⟩) fun ε v w573381 => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ε.1 true - ε.1 false = 2 * I * r := ⟨(ε.1 true - ε.1 false).im / 2, by
      rcases w881442 (ε.2 true) with a | a | a <;> rcases w881442 (ε.2 false) with b | b | b <;> rw [a, b] <;>
        apply Complex.ext <;> norm_num⟩
    have t : ad L ℂ (v337716 q) *ᵥ v = (r : ℂ) • v := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      have a := w573381 true
      have b := w573381 false
      simp only [if_true, if_false, Bool.false_eq_true, add_mulVec, smul_mulVec] at a b
      linear_combination (norm := module) a - b + hr • v)
    rw [t, zero_mulVec]
    rw [w108612] at t
    have t1 := z r (re ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun t i))
    have t2 := z r (im ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun t i))
    exact funext fun i => Complex.ext (by simpa using congrFun t1 i) (by simpa using congrFun t2 i)
  rw [e, w128633 p this, smul_zero, add_zero]

theorem v761929 (h : D.w296332 y) : ∃ (Y : Type) (_ : Fintype Y) (w : Y → w295602 D.n ℝ) (a₀ : Y) (π : ℂ ≃+* ℂ → Y ≃ Y), w a₀ = y ∧
    Function.Injective w ∧ (∀ a, w a ∈ w398963 (D.v804134 y)) ∧ (∀ a, D.w046811 (w a) ^ 3 = -D.w046811 (w a) ∧
      ∀ b, D.w046811 (w a) * D.w046811 (w b) = D.w046811 (w b) * D.w046811 (w a)) ∧ ∀ (σ : ℂ ≃+* ℂ) a i, σ (w a i) = w (π σ a) i := by
  have p : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h.1
  have m := (w958473 h.1).2.2
  have ci : Function.Injective (v337716 : w295602 D.n ℝ → _) := fun a b e => funext fun i => ofReal_injective (congrFun e i)
  let Y := {w : w295602 D.n ℝ // w ∈ w398963 (D.v804134 y) ∧ D.w046811 w ^ 3 = -D.w046811 w}
  have c : ∀ a : Y, D.w046811 a ^ 3 = -D.w046811 a ∧ ∀ b : Y, D.w046811 a * D.w046811 b = D.w046811 b * D.w046811 a :=
    fun a => ⟨a.2.2, fun b => w067924 (w776037 h.2 _ a.2.1 _ b.2.1)⟩
  have := w079088 c fun a b e => Subtype.ext (ci (w304938 p e))
  have k : ∀ (σ : ℂ ≃+* ℂ) (a : Y), ∃ b : Y, ∀ i, σ (a.1 i) = b.1 i := fun σ a => by
    have r : ∀ f : ℂ →+ ℝ, f ∘ (σ : ℂ →+* ℂ) ∘ v337716 a.1 ∈ w398963 (D.v804134 y) := fun f => w990276.2 fun φ => w990276.1 a.2.1
      (φ ∘ₗ (f.comp ((σ : ℂ →+* ℂ).comp ofRealHom).toAddMonoidHom).toRatLinearMap)
    have c := w778835 (σ : ℂ →+* ℂ) a.2.2
    have e := v029958 p c (w776037 h.2 _ (r reAddGroupHom) _ (r imAddGroupHom)) (w776037 h.2 _ m _ (r imAddGroupHom))
    exact ⟨⟨_, r reAddGroupHom, by rw [e] at c; exact c⟩, congrFun e⟩
  choose π hπ using k
  exact ⟨Y, .ofFinite Y, (·.1), ⟨y, m, w178239 p⟩, fun σ => .ofBijective (π σ) (Finite.injective_iff_bijective.1
    fun a b e => Subtype.ext (ci (funext fun i => σ.injective ((hπ σ a i).trans (e ▸ (hπ σ b i).symm))))), rfl,
    Subtype.val_injective, fun a => a.2.1, c, hπ⟩

theorem v569334 {x : w295602 D.n ℚ} : D.Sub (LinearMap.ker (ad D.L ℚ x).mulVecLin) ∧ ∀ y, ad D.L ℝ y *ᵥ w729349 x = 0 →
    y ∈ w398963 (LinearMap.ker (ad D.L ℚ x).mulVecLin) := by
  refine ⟨fun a (c : ad D.L ℚ x *ᵥ a = 0) b (d : ad D.L ℚ x *ᵥ b = 0) => show ad D.L ℚ x *ᵥ _ = 0 by
    rw [v511422, c, d, w611040, zero_mulVec, mulVec_zero, add_zero], fun y k => w990276.2 fun φ => show ad D.L ℚ x *ᵥ _ = 0 from ?_⟩
  rw [w605519, ← w194913, k, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem w930330 {α : w427199 D.n ℚ} : D.v463352 D α ↔ w964983.w379299 D (w343542 α) := by
  exact ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (w984431 h).1.2), w381899 h.2.2⟩, h.2.2.2⟩,
    fun ⟨⟨u, a⟩, b⟩ => ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => u.ne_zero
      (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))))).trans (Fintype.card_fin _), rfl, fun x => w148765 (by
        rw [w932100, w932100, ← w691207, ← w691207, a, w506176]), b⟩⟩
theorem w942347 (h : D.w296332 y) {Z : w295602 D.n ℝ} (m : Z ∈ w398963 (D.v804134 y)) {α : w427199 D.n ℚ} (e : w343542 α = NormedSpace.exp (ad D.L ℝ Z)) :
    w872068 D α ∧ w343542 α *ᵥ y = y := by
  have fx : ∀ v, ad D.L ℝ Z *ᵥ v = 0 → w343542 α *ᵥ v = v := fun v k => by
    rw [e, (N.w303720.w638194.1 _ _).1 0 v (k.trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  refine ⟨⟨w930330.2 (e ▸ w445618 D Z), fun x k => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((w506176 α x).symm.trans (fx _ ?_)) i)⟩, fx _ (w776037 h.2 _ m _ (w958473 h.1).2.2)⟩
  have : D.v804134 y ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := sInf_le ⟨v569334.1, v569334.2 y (k y h.1)⟩
  rw [w605519, neg_eq_zero]
  exact w922871 (W := ⊥) (fun a c => (w412362 x a).trans ((congrArg w729349 (this c)).trans (funext fun _ => Rat.cast_zero))) Z m

def w645499 (σ : ℂ ≃+* ℂ) : AddSubgroup (ℝ × ℝ) where
  carrier := {p | σ (Real.cos p.1) = Real.cos p.2 ∧ σ (Real.sin p.1) = Real.sin p.2}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Real.cos_add, Real.sin_add, ofReal_add, ofReal_sub, ofReal_mul,
      map_add, map_sub, map_mul, a.1, a.2, b.1, b.2, and_self]
  zero_mem' := by simp
  neg_mem' a := by
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, Real.cos_neg, Real.sin_neg, ofReal_neg, map_neg, a.1, a.2, and_self]
section
variable {Y : Type} [Fintype Y] {N : Matrix Y Y ℤ} {t : Y → ℝ}
theorem w133174 {σ : ℂ ≃+* ℂ} {π : Y ≃ Y} (n : ∀ a a', N (π a) (π a') = N a a') (c : ∀ a, σ (Real.cos (t a)) = Real.cos (t (π a)))
    (s : ∀ a, σ (Real.sin (t a)) = Real.sin (t (π a))) (a : Y) :
    σ (Real.cos ((N.map Int.cast).mulVecLin t a)) = Real.cos ((N.map Int.cast).mulVecLin t (π a)) ∧
      σ (Real.sin ((N.map Int.cast).mulVecLin t a)) = Real.sin ((N.map Int.cast).mulVecLin t (π a)) := by
  have k : ∀ a, (t a, t (π a)) ∈ w645499 σ := fun a => ⟨c a, s a⟩
  have : ∑ a', N a a' • (t a', t (π a')) ∈ w645499 σ := sum_mem fun a' _ => (w645499 σ).zsmul_mem (k a') _
  rwa [show ∑ a', N a a' • (t a', t (π a')) = ((N.map Int.cast).mulVecLin t a, (N.map Int.cast).mulVecLin t (π a)) from
    Prod.ext (by simp [Prod.fst_sum, mulVec, dotProduct]) (by
      simp only [Prod.snd_sum, Prod.smul_snd, zsmul_eq_mul (t _), ← n a]
      exact π.sum_comp fun a' => (N (π a) a' : ℝ) * t a')] at this
variable (N t) in
theorem w407759 (ε ε' : Y → ℂ) : exp (∑ a, (N.map Int.cast).mulVecLin t a * ε a) =
    exp (∑ a', t a' * ∑ a, N a a' * (ε a - ε' a)) * exp (∑ a, (N.map Int.cast).mulVecLin t a * ε' a) := by
  refine (congrArg exp (sub_eq_iff_eq_add.1 ?_)).trans (exp_add _ _)
  simp only [← Finset.sum_sub_distrib, ← mul_sub, mulVecLin_apply, mulVec, dotProduct, map_apply, ofReal_sum, ofReal_mul,
    ofReal_intCast]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
theorem tor (a2 : w810138.F.w410957) (h : D.w296332 y) : (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ (Y : Type) (_ : Fintype Y)
    (Z : (Y → ℝ) →ₗ[ℝ] w295602 D.n ℝ) (Λ : Set (Y → ℝ)), y ∈ LinearMap.range Z ∧ (∀ t, Z t ∈ w398963 (D.v804134 y)) ∧ Dense Λ ∧
    (∀ t ∈ Λ, ∃ α, w343542 α = NormedSpace.exp (ad D.L ℝ (Z t))) ∧
    (∃ x ∈ D.v804134 y, ∀ t α, w343542 α = NormedSpace.exp (ad D.L ℝ (Z t)) → α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}) ∧ ∀ x ∈ D.v804134 y,
      ∃ (N : (Y → ℝ) →ₗ[ℝ] Y → ℝ) (U : Set (Y → ℝ)), IsOpen U ∧ Dense U ∧ (∀ t ∈ Λ, N t ∈ Λ) ∧ ∀ t ∈ U, ∀ α,
        w343542 α = NormedSpace.exp (ad D.L ℝ (Z (N t))) → Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x} := by
  classical
  obtain ⟨Y, _, w, a₀, π, w579066, wi, w965897, c, hπ⟩ := v761929 h
  refine ⟨fun i => w535738 a2 (Set.countable_range fun a => (w a i : ℂ)) fun σ => ⟨_, w579066 ▸ (hπ σ a₀ i).symm⟩, ?_⟩
  let K : Subring (Y → ℝ) := ⨅ (σ : ℂ ≃+* ℂ) (a : Y), RingHom.eqLocus ((σ : ℂ →+* ℂ).comp (ofRealHom.comp
    (Pi.evalRingHom (fun _ => ℝ) a))) (ofRealHom.comp (Pi.evalRingHom (fun _ => ℝ) (π σ a)))
  have hK : ∀ b, b ∈ K ↔ ∀ (σ : ℂ ≃+* ℂ) a, σ (b a) = b (π σ a) := fun b => by
    simp only [K, Subring.mem_iInf]; rfl
  clear_value K
  have w489474 : ∀ r : ℚ, (fun _ => (r : ℝ)) ∈ K := fun r => (hK _).2 fun σ _ => by rw [ofReal_ratCast, map_ratCast]
  have w635076 := v434556 K w489474 fun a b e =>
    (Function.ne_iff.1 (wi.ne e)).elim fun i e => ⟨fun a => w a i, (hK _).2 fun σ a => hπ σ a i, e⟩
  obtain ⟨Λ, w654317, hΛ⟩ := lam K w635076 fun f m => (hK _).2 fun σ a => by
    rw [Pi.inv_apply, Pi.inv_apply, ofReal_inv, ofReal_inv, map_inv₀, (hK _).1 m]
  have := w745500 Y
  have w220534 : ∀ B : w427199 D.n ℚ, B.map (Rat.cast : ℚ → ℂ) = (w343542 B).map ofReal := fun B =>
    Matrix.ext fun i j => (ofReal_ratCast _).symm
  have sZ : ∀ (t : Y → ℝ) (ε : w654877 Y) v, (∀ a, D.w046811 (w a) *ᵥ v = ε.1 a • v) →
      (ad D.L ℝ (Fintype.linearCombination ℝ w t)).map ofReal *ᵥ v = (∑ a, t a * ε.1 a) • v := fun t ε v w573381 => by
    rw [← w108612, show v337716 (Fintype.linearCombination ℝ w t) = ∑ a, (t a : ℂ) • v337716 (w a) from funext fun i => by
      simp [v337716, Fintype.linearCombination_apply], w963047, sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [w758509, smul_mulVec, ← smul_smul, ← w573381]; rfl
  have w622489 : ∀ t, Fintype.linearCombination ℝ w t ∈ w398963 (D.v804134 y) := fun t => sum_mem fun a _ => Submodule.smul_mem _ _ (w965897 a)
  have z0 : Fintype.linearCombination ℝ w (Pi.single a₀ 1) = y := by simp [w579066]
  have r2 : ∀ b ∈ K, ∃ x, w729349 x = Fintype.linearCombination ℝ w b := fun b hb => by
    choose x hx using fun i => w223935 a2 (c := (Fintype.linearCombination ℝ w b i : ℝ)) fun σ => by
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul,
        map_sum, map_mul, hπ, (hK _).1 hb]
      exact (π σ).sum_comp fun a => (b a : ℂ) * w a i
    exact ⟨x, funext fun i => ofReal_injective ((ofReal_ratCast _).trans (hx i))⟩
  have s1 := fun t α (e : w343542 α = _) ε v w573381 => (congrArg (· *ᵥ v) ((w220534 α).trans (congrArg (·.map ofReal) e))).trans
    (w921032 _ (sZ t ε v w573381))
  have s2 := fun b x (e : w729349 x = _) ε v w573381 => (congrArg (· *ᵥ v) ((w220534 _).trans (congrArg (·.map ofReal)
    ((w691207 x).symm.trans (congrArg (ad D.L ℝ) e))))).trans (sZ b ε v w573381)
  refine ⟨Y, inferInstance, Fintype.linearCombination ℝ w, Λ, ⟨_, z0⟩, w622489, w654317, fun t ht => ?_, ?_, fun x hx => ?_⟩
  · have k : ∀ σ : ℂ ≃+* ℂ, ((NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal).map (σ : ℂ →+* ℂ) =
        (NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal := fun σ => w738026 c fun ε v w573381 => by
      obtain ⟨v, rfl⟩ : ∃ u, v = (σ : ℂ →+* ℂ) ∘ u := ⟨σ.symm ∘ v, funext fun i => (σ.apply_symm_apply _).symm⟩
      let ε' : w654877 Y := ⟨fun a => σ.symm (ε.1 (π σ a)), fun a => by rw [← map_pow, ε.2, map_neg]⟩
      rw [w921032 _ (sZ t ε _ w573381), ← v481252, w921032 _ (sZ t ε' v fun a => funext fun i => σ.injective ?_)]
      · refine funext fun i => (map_mul σ _ _).trans (congrArg (· * σ (v i)) ?_)
        rw [exp_sum, exp_sum, map_prod, ← (π σ).prod_comp fun a => exp (t a * ε.1 a)]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [v363833 (ε.2 _), v363833 (ε'.2 a)]
        simp only [ε', map_add, map_mul, map_sub, map_pow, map_one, RingEquiv.apply_symm_apply, (hK _).1 ((hΛ t).1 ht).1 σ a,
          (hK _).1 ((hΛ t).1 ht).2 σ a]
      · refine (congrFun (v481252 (σ : ℂ →+* ℂ) _ v) i).trans ?_
        rw [w063846.w046811, w600122, show (σ : ℂ →+* ℂ) ∘ v337716 (w a) = v337716 (w (π σ a)) from funext (hπ σ a), ← w063846.w046811, w573381]
        simp [ε']
    choose α hα using fun i j => w223935 a2 fun σ => congrFun (congrFun (k σ) i) j
    exact ⟨of α, Matrix.ext fun i j => ofReal_injective ((ofReal_ratCast _).trans (hα i j))⟩
  · obtain ⟨U, u1, w780697, w991243⟩ := gen fun p : w654877 Y × w654877 Y => p.1.1 - p.2.1
    obtain ⟨b, k, m⟩ := w635076.exists_mem_open u1 w780697.nonempty
    obtain ⟨x, e⟩ := r2 b k
    refine ⟨x, w619814.1 (e ▸ w622489 b), fun t α a => v179057 c (fun ε ε' s => ?_) (fun ε v w573381 => ⟨s2 b x e ε v w573381, s1 t α a ε v w573381⟩)
      (Algebra.self_mem_adjoin_singleton ℚ α)⟩
    rw [sub_eq_zero.1 (w991243 b m (ε, ε') (by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, s, sub_self, exp_zero]))]
  let V : w508236 D.n := ⟨⟨⟨{x | ∃ b ∈ K, w729349 x = Fintype.linearCombination ℝ w b}, fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', add_mem p p',
    by rw [w969224, map_add, q, q']⟩⟩, 0, zero_mem _, (funext fun _ => Rat.cast_zero).trans (map_zero _).symm⟩,
    fun r x ⟨b, p, q⟩ => ⟨(r : ℝ) • b, mul_mem (w489474 r) p, by rw [map_smul, ← q]; exact funext fun _ => Rat.cast_mul _ _⟩⟩
  obtain ⟨b, k, e⟩ := (sInf_le ⟨fun a ⟨b, _, q⟩ a' ⟨b', _, q'⟩ => w619814.1 (by
    rw [← w412362, q, q', w776037 h.2 _ (w622489 b) _ (w622489 b')]; exact zero_mem _), z0 ▸ (w398963 V).closed_of_finiteDimensional.closure_subset
      (map_mem_closure (LinearMap.continuous_of_finiteDimensional _) (w635076 _) fun b k => (r2 b k).elim fun x e =>
        e ▸ w663332 ⟨b, k, e⟩)⟩ : D.v804134 y ≤ V) hx
  obtain ⟨N, n1, w570428⟩ := w858762 a2 ((hK b).1 k)
  obtain ⟨U, u1, w780697, w991243⟩ := gen fun (p : w654877 Y × w654877 Y) a' => ∑ a, N a a' * (p.1.1 a - p.2.1 a)
  refine ⟨(N.map (Int.cast : ℤ → ℝ)).mulVecLin, U, u1, w780697, fun t ht => ?_, fun t ht α a => ?_⟩
  · have := fun σ => w133174 (n1 σ) ((hK _).1 ((hΛ t).1 ht).1 σ) ((hK _).1 ((hΛ t).1 ht).2 σ)
    exact (hΛ _).2 ⟨(hK _).2 fun σ a => (this σ a).1, (hK _).2 fun σ a => (this σ a).2⟩
  have s := fun ε ε' : w654877 Y => w407759 N t ε.1 ε'.1
  refine le_antisymm (v179057 c (fun ε ε' p => ?_) fun ε v w573381 => ⟨s2 b x e ε v w573381, s1 _ α a ε v w573381⟩)
    (v179057 c (fun ε ε' p => (w570428 ε ε').2 (congrFun (w991243 t ht (ε, ε') ?_))) fun ε v w573381 => ⟨s1 _ α a ε v w573381, s2 b x e ε v w573381⟩)
  · simp only [s ε ε', (w570428 ε ε').1 p, mul_zero, Finset.sum_const_zero, exp_zero, one_mul]
  · exact (mul_eq_right₀ (exp_ne_zero _)).1 ((s ε ε').symm.trans p)

theorem w353393 (a2 : w810138.F.w410957) (h : D.w296332 y) : (∀ x ∈ D.v804134 y, ∀ O ∈ 𝓝 (1 : w427199 D.n ℝ), ∃ α, w901829 D α y x ∧ w343542 α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (w343542 '' {α | ∃ x ∈ D.v804134 y, v297605 D α y x}) := by
  obtain ⟨-, Y, _, Z, Λ, ⟨t₀, z0⟩, w622489, w654317, r1, ⟨x₀, m, r2⟩, w080042⟩ := tor a2 h
  have cF := (N.w303720.w638194.2 D).1.comp Z.continuous_of_finiteDimensional
  refine ⟨fun x hx O o => ?_, fun s => ?_⟩
  · obtain ⟨N, U, u1, w780697, n, k⟩ := w080042 x hx
    obtain ⟨t, a, c, d⟩ := w654317.exists_mem_open (isOpen_interior.inter u1) (w780697.inter_open_nonempty _ isOpen_interior
      ⟨0, mem_interior_iff_mem_nhds.2 ((cF.comp N.continuous_of_finiteDimensional).continuousAt.preimage_mem_nhds (t := O)
        (by simpa [w611040] using o))⟩)
    obtain ⟨α, e⟩ := r1 _ (n t a)
    exact ⟨α, ⟨(w942347 h (w622489 _) e).1, h, (w942347 h (w622489 _) e).2, hx, k t d α e⟩, e ▸ (interior_subset c :)⟩
  · rw [show s • y = Z (s • t₀) by rw [map_smul, z0]]
    exact map_mem_closure (f := fun t => NormedSpace.exp (ad D.L ℝ (Z t))) cF (w654317 _) fun t a => (r1 t a).imp fun α e =>
      ⟨⟨x₀, m, (w942347 h (w622489 _) e).1, (w942347 h (w622489 _) e).2, r2 t α e⟩, e⟩

section
variable {g g' : w427199 D.n ℚ}
theorem w124198 (h : w872068 D g) : g * g⁻¹ = 1 := by
  exact mul_nonsing_inv g (Ne.isUnit fun z => (w930330.1 h.1).1.1.ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero])))
theorem w002485 (h : w872068 D g) : w872068 D g⁻¹ := by
  have e := w124198 h
  have e' := (w932100 _ _).symm.trans ((congrArg w343542 e).trans w261683)
  refine ⟨w930330.2 ⟨⟨isUnit_det_of_left_inverse e', w954675.v308409 (w930330.1 h.1).1.2 e'⟩, fun y hy => ?_⟩, fun x k => ?_⟩
  · obtain ⟨x, m, rfl⟩ := (w984431 h.1).2 hy
    rwa [mulVec_mulVec, mul_eq_one_comm.1 e', one_mulVec]
  · conv_lhs => rw [← h.2 x k, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
theorem w697218 (h : w872068 D g) (h' : w872068 D g') : w872068 D (g * g') := by
  obtain ⟨⟨a, b⟩, c⟩ := w930330.1 h.1
  obtain ⟨⟨a', b'⟩, c'⟩ := w930330.1 h'.1
  exact ⟨w930330.2 (w932100 g g' ▸ ⟨⟨det_mul (w343542 g) _ ▸ a.mul a', w954675.mul b b'⟩, fun y m => mulVec_mulVec y _ (w343542 g') ▸ c _ (c' y m)⟩),
    fun x k => by rw [← mulVec_mulVec, h'.2 x k, h.2 x k]⟩
theorem w023254 (h : w872068 D g) {x : w295602 D.n ℚ} (k : w901829 D g' y x) : w901829 D (g * g' * g⁻¹) (w343542 g *ᵥ y) (g *ᵥ x) := by
  obtain ⟨w456038, w475049, w303567, w824431, w353047⟩ := k
  have e := w124198 h
  have e' := mul_eq_one_comm.1 e
  have m := (w748808 D D g _ y h.1 (w115923 (w958473 w475049.1))).2.2.2.1
  refine ⟨w697218 (w697218 h w456038) (w002485 h), ⟨h.1.2.2.2 y w475049.1, Submodule.span_eq_bot.2 ?_⟩, by
    rw [mulVec_mulVec, ← w932100, mul_assoc, e', mul_one, w932100, ← mulVec_mulVec, w303567], m ▸ ⟨x, w824431, rfl⟩, ?_⟩
  · rw [m]
    rintro _ ⟨_, ⟨a, p, rfl⟩, _, ⟨b, q, rfl⟩, rfl⟩
    exact (w954675.w059037 h.1.2.2.1 a b).symm.trans (by rw [Submodule.span_eq_bot.1 w475049.2 _ ⟨a, p, b, q, rfl⟩, mulVec_zero])
  · let φ := AlgHom.ofLinearMap (LinearMap.mulLeftRight ℚ (g, g⁻¹)) ((congrArg (· * g⁻¹) (mul_one g)).trans e) fun a b => by
      simp only [LinearMap.mulLeftRight_apply]
      linear_combination (norm := noncomm_ring) -(g * a * e' * b * g⁻¹)
    rw [w954675.w819044 h.1.2.2.1 e]
    exact (φ.map_adjoin_singleton _).symm.trans ((congrArg (Subalgebra.map φ) w353047).trans (φ.map_adjoin_singleton _))
end

theorem v833398 (h : y ∈ D.X) {W : Submodule ℝ (w295602 D.n ℝ)} (e : ∀ᶠ x in 𝓝[D.X] y, x - y ∈ W) : D.pp y ≤ W := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, f1, f2⟩ := w775315 (w447472 D.L ℝ) 0 y
  simp only [zero_mulVec, add_zero, zero_add] at f1 f2
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have t : Tendsto (fun v => NormedSpace.exp (w447472 D.L ℝ v) *ᵥ y) (𝓝 0) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using f2.continuousAt.tendsto, .of_forall fun v => w421469 v h⟩
  have := (l.toContinuousLinearMap.hasFDerivAt.comp 0 f2.hasFDerivAt).unique ((hasFDerivAt_const (l y) 0).congr_of_eventuallyEq
    ((t.eventually e).mono fun v k => sub_eq_zero.1 ((map_sub l _ _).symm.trans ((Submodule.mem_dualAnnihilator l).1 hl _ k))))
  rw [mulVecLin_apply, w605519, map_neg, w945512, ← f1, neg_eq_zero]
  exact congrArg (· w) this
theorem w772659 (h : y ∈ D.X) {U : w508236 D.n} (s : D.Sub U) (p : D.pp y ≤ w398963 U) : y ∈ w398963 U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl => ?_
  have u := (w084195 (R := ℝ) D.mem).isUnit
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, l v = v ⬝ᵥ w825663 D.L ℝ *ᵥ z := ⟨(w825663 D.L ℝ)⁻¹ *ᵥ fun i => l (Pi.single i 1), fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul l _ _⟩
  have k : w825663 D.L ℝ * (ad D.L ℝ y * ad D.L ℝ z * ad D.L ℝ y) = w825663 D.L ℝ * 0 := w307637 fun a b => by
    have := (Submodule.mem_dualAnnihilator l).1 hl _ (w383338 s _ (p ⟨b, rfl⟩) _ (p ⟨a, rfl⟩))
    change l (ad D.L ℝ (ad D.L ℝ y *ᵥ b) *ᵥ ad D.L ℝ y *ᵥ a) = 0 at this
    rw [hz, w519622, w605519 _ z, w519622] at this
    simpa [← mulVec_mulVec, mulVec_neg] using this
  replace k := congrArg (fun M => (ad D.L ℝ y * M).trace) (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel k)
  simp only [mul_zero, trace_zero] at k
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← pow_three', (w915505 h).1, neg_mul, trace_neg, neg_eq_zero] at k
  rw [hz, w891079, k]

theorem w479609 (a2 : w810138.F.w410957) (lv : F.w249175) (w485162 : F.w814132) (w059456 : F.w406020) (c2 : F.w171972) : w159209 := by
  refine fun D => ⟨fun y h => ⟨(tor a2 h).1, w353393 a2 h⟩, fun g h => ⟨w002485 h, w930330.1 h.1, fun _ => w697218 h,
    fun _ _ _ => w023254 h⟩, fun γ m => ?_, fun c h Z m => ?_, fun U t e c h => ?_⟩
  · have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
    have a := (((lv D 3).1 γ).1 m).1
    obtain ⟨U, -, t, e⟩ := (w485162 D ⊤ _).1 ⟨w253539, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
    replace e : D.v460018 U D.y₀ = D.X := e.trans (Set.sep_eq_self_iff_mem_true.2 fun _ _ => w889875)
    refine ⟨(lv D 3).2 γ a, fun x k => (c2 D U _ γ m t (e ▸ a.2)).2 x (w860166.2 fun u hu => ?_)⟩
    rw [w605519, neg_eq_zero]
    exact ((w485162 D U _).2 t).2.2 _ _ (w115923 ⟨w253539, v569334.1, v569334.2 _ (k _ w253539)⟩)
      (fun v b => ⟨b.1, sub_mem (v569334.2 _ (k _ b.1)) (v569334.2 _ (k _ w253539))⟩) hu
  · have sp : w347935.v692238 := fun D y h => closure_mono (Set.image_mono fun _ k => k.elim fun _ k => k.2.1) ((w353393 a2 h).2 _)
    have := map_mem_closure₂ (f := fun a b : w427199 D.n ℝ => a * b) (u := w343542 '' {g | w872068 D g}) continuous_mul (w347935.w159558 h sp)
      (w347935.w159558 (w421469 ((-2⁻¹ : ℝ) • Z) h) sp) (by
        rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
        exact ⟨_, w697218 p q, w932100 a b⟩)
    beta_reduce at this
    rwa [(w347935.w676732 ((w925571 (w915505 h)).1 m) _).v728589 (w915505 h) rfl, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← w846479,
      ← w512220, ← neg_smul, ← add_smul, show (- -2⁻¹ + - -2⁻¹ : ℝ) = 1 by norm_num, one_smul] at this
  · have w : ∀ x ∈ D.X, x - D.y₀ ∈ w398963 U := fun x m => (e.ge m).2
    refine ⟨sInf_le ⟨t.1.2.1, w772659 h t.1.2.1 (v833398 h (eventually_mem_nhdsWithin.mono fun x m =>
      sub_sub_sub_cancel_right x c D.y₀ ▸ sub_mem (w x m) (w c h)))⟩, fun S s V v k => ?_⟩
    obtain ⟨O, o, m, le⟩ := mem_nhdsWithin.1 s
    have r : ∀ x ∈ D.X ∩ O, x ∈ w398963 V := fun x b => (w398963 V).closed_of_finiteDimensional.closure_subset_iff.2
      (fun y q => w156905.2 (k y (le ⟨q.1, q.2.2.1⟩) q.2.2) (w958473 q.2.2.1).2.2)
      (o.inter_closure ⟨b.2, (w059456 D).2.2 ⊤ x ⟨b.1, fun _ _ _ _ => trivial, w889875⟩⟩)
    exact (((w485162 D U _).2 t).1 c (e.ge h)).2 V v (inf_le_right.trans (v833398 h (mem_of_superset
      (inter_mem_nhdsWithin _ (o.mem_nhds m)) fun x b => sub_mem (r x b) (r c ⟨h, m⟩))))

end w581521.w240050.w769822
