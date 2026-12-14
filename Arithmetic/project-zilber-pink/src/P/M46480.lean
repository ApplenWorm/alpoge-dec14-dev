import P.M98012
import P.M13170
import P.M78420

set_option autoImplicit false
noncomputable section
namespace w581521.LT
open Matrix Complex w581521.L w581521.Lie Module Polynomial
open scoped ComplexOrder
variable {n : ℕ} {L : w148367 n} {J y : w295602 n ℝ} {E : IntermediateField ℚ ℂ} {x z : w295602 n ℂ} {l : ℂ}

def w512442 (n : ℕ) : w295602 n ℚ →ₗ[ℚ] w295602 n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem w953561 (t : w295602 n ℚ) : ad L ℂ (w512442 n t) = (ad L ℚ t).map (algebraMap ℚ ℂ) := w010515 t
theorem w894268 (t u : w295602 n ℚ) : w512442 n (ad L ℚ t *ᵥ u) = ad L ℂ (w512442 n t) *ᵥ w512442 n u :=
  w953561 (L := L) t ▸ funext fun i => (algebraMap ℚ ℂ).map_mulVec _ u i
theorem w962482 (t : w295602 n ℚ) : w512442 n t = v337716 (w729349 t) := funext fun _ => (ofReal_ratCast _).symm
section
variable (σ : ℂ ≃+* ℂ)
theorem w275882 (x z : w295602 n ℂ) : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem w988095 (c : ℂ) (x : w295602 n ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem w127979 (t : w295602 n ℚ) : σ ∘ w512442 n t = w512442 n t := funext fun _ => map_ratCast σ _
theorem w487923 (x : w295602 n ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem w421590 (h : x ≠ 0) : σ ∘ x ≠ 0 := fun e => h (funext fun i => (map_eq_zero σ).1 (congrFun e i))
theorem w616169 (h : ad L ℂ (σ.symm ∘ x) *ᵥ z = l • z) : ad L ℂ x *ᵥ σ ∘ z = σ l • σ ∘ z := by
  rw [← w988095, ← h, w275882, w487923]
end
theorem w825297 (h : ∀ k, x k ∈ E) (i j : Fin n) : ad L ℂ x i j ∈ E := by
  rw [ad, Matrix.sum_apply]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)
theorem w452211 (h : ∀ k, x k ∈ E) (h' : ∀ k, z k ∈ E) (i : Fin n) : (ad L ℂ x *ᵥ z) i ∈ E :=
  show ∑ k, ad L ℂ x i k * z k ∈ E from sum_mem fun k _ => mul_mem (w825297 h i k) (h' k)
theorem w333840 (h : x ≠ 0) : ∃ z : w295602 n ℂ, z ≠ 0 ∧ (∀ k, z k ∈ E) ∧ ∀ A : w427199 n ℂ, (∀ i j, A i j ∈ E) → A *ᵥ x = 0 → A *ᵥ z = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  obtain ⟨φ, e⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff E _).1 hk)
  refine ⟨fun k => φ (x k), fun q => e (Subtype.ext (congrFun q k)), fun k => (φ (x k)).2, fun A a q => funext fun i => ?_⟩
  have := congrFun (w881880 φ (of fun i j => ⟨A i j, a i j⟩) x) i
  exact ((algebraMap E ℂ).map_mulVec _ _ i).symm.trans ((congrArg _ (this.symm.trans ((congrArg φ (congrFun q i)).trans
    φ.map_zero))).trans (map_zero _))
theorem w313531 (h : y ∈ w715738 L) {t : w295602 n ℝ} (c : ad L ℝ y *ᵥ t = 0) : (x ≠ 0 → ad L ℂ (v337716 t) *ᵥ x = l • x → star l = -l) ∧
    (ad L ℂ (v337716 t) *ᵥ ad L ℂ (v337716 t) *ᵥ x = 0 → ad L ℂ (v337716 t) *ᵥ x = 0) := by
  have a := w582246 h.1 t
  rw [show w178655 L y *ᵥ t = t by rw [w178655, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, c, mulVec_zero, smul_zero, add_zero,
    one_mulVec]] at a
  have b := congrArg ofRealHom.mapMatrix (show (ad L ℝ t)ᵀ * -(w825663 L ℝ * w178655 L y) = -(-(w825663 L ℝ * w178655 L y) * ad L ℝ t) by
    linear_combination (norm := noncomm_ring) -(w003932 t * w178655 L y) - w825663 L ℝ * a)
  have q : (ofRealHom.mapMatrix (-(w825663 L ℝ * w178655 L y))).PosDef := w444814 h.2
  rw [map_mul, map_neg _ (_ * ad L ℝ t), map_mul _ _ (ad L ℝ t), show ofRealHom.mapMatrix (ad L ℝ t) = _ from (w108612 t).symm,
    show ofRealHom.mapMatrix (ad L ℝ t)ᵀ = (ad L ℂ (v337716 t))ᴴ from w108612 t ▸ Matrix.ext fun _ _ => (conj_ofReal _).symm] at b
  generalize ofRealHom.mapMatrix (-(w825663 L ℝ * w178655 L y)) = Q, ad L ℂ (v337716 t) = A at b q ⊢
  have k : ∀ v, star (A *ᵥ x) ⬝ᵥ Q *ᵥ v = -(star x ⬝ᵥ Q *ᵥ A *ᵥ v) := fun v => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, b, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  refine ⟨fun d e => mul_right_cancel₀ (q.dotProduct_mulVec_pos d).ne' ?_, fun e => by_contra fun d =>
    (q.dotProduct_mulVec_pos d).ne' (by rw [k, e, mulVec_zero, dotProduct_zero, neg_zero])⟩
  simpa only [e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul] using k x
theorem w648953 (h : y ∈ w715738 L) (d : x ≠ 0) (e : ad L ℂ (v337716 y) *ᵥ x = l • x) : ∃ m : ℤ, |m| ≤ 1 ∧ l = I * m := by
  have := congrArg (· *ᵥ x) (w178239 h)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at this
  have k : l * ((l - I) * (l + I)) = 0 := by linear_combination smul_left_injective ℂ d this - l * I_mul_I
  rcases mul_eq_zero.1 k with k | k
  · exact ⟨0, by simp, by simpa using k⟩
  rcases mul_eq_zero.1 k with k | k
  exacts [⟨1, by simp, by simpa [sub_eq_zero] using k⟩, ⟨-1, by simp, by simpa [add_eq_zero_iff_eq_neg] using k⟩]
theorem w337623 {P : ℚ[X]} (d : P ≠ 0) (i : aeval I P = 0) (h : ∀ l : ℂ, aeval l P = 0 → star l = -l) :
    ∃ E, w296332 E ∧ ∀ l : ℂ, aeval l P = 0 → l ∈ E := by
  have m := fun (l : ℂ) k => IntermediateField.subset_adjoin ℚ _ ((mem_rootSet_of_ne (a := l) d).2 k)
  refine ⟨_, ⟨IntermediateField.finiteDimensional_adjoin fun l k => IsAlgebraic.isIntegral ⟨P, d, (mem_rootSet_of_ne d).1 k⟩,
    ⟨I, m I i, by simp⟩, fun σ a k => ?_⟩, m⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    replace k := (mem_rootSet_of_ne d).1 k
    have : aeval (σ a) P = 0 := (aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [k, map_zero])
    exact ⟨m _ this, by rw [h _ k, h _ this, map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem ev (t : w295602 n ℚ) : aeval l (ad L ℚ t).charpoly = 0 ↔ ∃ x, x ≠ 0 ∧ ad L ℂ (w512442 n t) *ᵥ x = l • x := by
  rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff, w953561]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem w665842 (w059456 : F.w406020) (h : J ∈ w715738 L) : ∃ y ∈ v202846 L J, ∃ a : w508236 n, y ∈ w398963 a ∧ ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0 := by
  let D : w063846 := ⟨n, L, J, h⟩
  obtain ⟨y, -, hy, cm⟩ := closure_nonempty_iff.1 ⟨J, (w059456 D).2.2 ⊤ J
    ⟨mem_connectedComponentIn h, fun _ _ _ _ => trivial, w889875⟩⟩
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := (wellFounded_gt (α := w508236 n)).has_min {a | y ∈ w398963 a ∧ ∀ x ∈ a, ∀ z ∈ a, ad L ℚ x *ᵥ z = 0}
    ⟨D.v804134 y, (w958473 hy).2.2, fun x u z v => cm.le (Submodule.subset_span ⟨x, u, z, v, rfl⟩)⟩
  refine ⟨y, hy, a, a1, fun z => ⟨fun u x v => a2 x v z u, fun k => (le_sup_left.eq_of_not_lt (a3 (a ⊔ ℚ ∙ z)
    ⟨w156905.2 le_sup_left a1, fun x u w v => ?_⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))⟩⟩
  obtain ⟨x, p, _, u', rfl⟩ := Submodule.mem_sup.1 u
  obtain ⟨w, q, _, v', rfl⟩ := Submodule.mem_sup.1 v
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 u'
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 v'
  simp [w512220, w758509, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, w567354, w605519 z w, k x p, k w q, a2 x p w q]
theorem w313671 (aut : w810138.F.w781405) [FiniteDimensional ℚ E] (d : x ≠ 0) (h : ∀ k, x k ∈ E) {W : Submodule ℂ (w295602 n ℂ)}
    (w : ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W) : ∃ t, t ≠ 0 ∧ w512442 n t ∈ W := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 d
  have e := fun k => trace_eq_sum_embeddings ℂ (K := ℚ) (x := (⟨_, div_mem (h k) (h j)⟩ : E))
  have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨E.val⟩
  refine ⟨fun k => Algebra.trace ℚ E ⟨_, div_mem (h k) (h j)⟩, fun q => ?_, Set.mem_of_eq_of_mem
    (funext fun k => (e k).trans (Finset.sum_apply k _ fun (τ : E →ₐ[ℚ] ℂ) k => τ ⟨_, div_mem (h k) (h j)⟩).symm)
    (sum_mem fun τ _ => ?_)⟩
  · have := (e j).symm.trans (congrArg _ (congrFun q j))
    rw [show (⟨_, div_mem (h j) (h j)⟩ : E) = 1 from Subtype.ext (div_self hj)] at this
    simp [finrank_pos.ne'] at this
  · obtain ⟨σ, s⟩ := (aut E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 τ.toRingHom
    exact Set.mem_of_eq_of_mem (funext fun k => (s ⟨_, div_mem (h k) (h j)⟩).symm.trans
      ((map_div₀ σ _ _).trans (div_eq_inv_mul _ _))) (W.smul_mem (σ (x j))⁻¹ (w σ))
theorem w884711 (h : y ∈ w715738 L) {a : w508236 n} (a1 : y ∈ w398963 a) (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) :
    ∃ (H : Submodule ℂ (w295602 n ℂ)) (E : IntermediateField ℚ ℂ), w296332 E ∧ v337716 y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
      (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
      ∀ (β : w295602 n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : w295602 n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧
        ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (w512442 n '' a) ↔ ∀ t ∈ a, ad L ℂ (w512442 n t) *ᵥ x = 0 := fun x =>
    (w395428 (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((w953561 t ▸ w881880 φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← w881880, ← w953561, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (β : w295602 n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ a, ad L ℂ (w512442 n t) *ᵥ z = β (w512442 n t) • z) →
      ∀ x ∈ Submodule.span ℂ (w512442 n '' a), ad L ℂ x *ᵥ z = β x • z := fun β z k x u => (w605519 x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (w605519 _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (w729349 t) *ᵥ y = 0 := fun t u => w922871 (W := ⊥) (fun x v => by
    rw [w412362, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => w313531 (x := x) (l := l) h ((w605519 _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← w962482] at sk
  obtain ⟨T, rfl⟩ := IsNoetherian.noetherian a
  obtain ⟨E, cm, m⟩ := w337623 (P := (X ^ 2 + C 1) * ∏ t ∈ T, (ad L ℚ t).charpoly) ((monic_X_pow_add_C _ two_ne_zero).mul
    (monic_prod_of_monic _ _ fun t _ => charpoly_monic _)).ne_zero (by simp) fun l k => by
      rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at k
      obtain k | ⟨t, u, k⟩ := k
      · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (show l ^ 2 = I ^ 2 by simpa [add_eq_zero_iff_eq_neg] using k) <;> simp
      · obtain ⟨x, d, e⟩ := (ev t).1 k
        exact (sk t (Submodule.subset_span u) x l).1 d e
  refine ⟨_, E, cm, (hc _).2 fun t u => by rw [w962482, w108612, ← w801708, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← w127979 σ, ← w275882, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  obtain ⟨w, w247127, w187560, w850106⟩ := w333840 (E := E) d
  replace w850106 : ∀ t ∈ Submodule.span ℚ (T : Set (w295602 n ℚ)), ad L ℂ (w512442 n t) *ᵥ w = β (w512442 n t) • w := fun t u => by
    have : β (w512442 n t) ∈ E := (Submodule.span_le (p := E.toSubalgebra.toSubmodule.comap (β.restrictScalars ℚ ∘ₗ w512442 n))).2
      (fun t v => m _ (by
        rw [map_mul, map_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero v ((ev t).2 ⟨z, d, k t (Submodule.subset_span v)⟩)))) u
    have := w850106 (ad L ℂ (w512442 n t) - diagonal fun _ => β (w512442 n t)) (fun i j => sub_mem (w825297 (fun _ => E.algebraMap_mem _) i j)
      (by rw [diagonal_apply]; split_ifs; exacts [this, zero_mem E])) (by rw [sub_mulVec, diagonal_const_mulVec, k t u, sub_self])
    rwa [sub_mulVec, diagonal_const_mulVec, sub_eq_zero] at this
  exact ⟨w, w247127, w187560, fun x u => ⟨lin β w w850106 x u, lin (-β) _ (fun t v => (w616169 starRingAut ((w127979 _ t).symm ▸ w850106 t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 w247127 (w850106 t v)))) x u⟩⟩

theorem w524655 (w059456 : F.w406020) (aut : w810138.F.w781405) : w763747 := fun n L J h w051283 => by
  obtain ⟨y, hy, a, a1, a2⟩ := w665842 w059456 h
  have p : y ∈ w715738 L := connectedComponentIn_subset _ _ hy
  obtain ⟨H, E, cm, h1, h2, h3, h4, h5⟩ := w884711 p a1 a2
  obtain ⟨r, A, e, f, α, S, w133764, g1, g2, w731638, w969539, w120277⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → w295602 n ℂ)
      (α : Fin r → w295602 n ℂ →ₗ[ℂ] ℂ) (s : Set (w295602 n ℂ)), (w661643 A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, v375591 A v → ∃ y : w295602 n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := w797567 L ℂ; letI := la L ℂ
    have := w881889 L ℂ h
    have := Fin.pos_iff_nonempty.1 w051283.1
    exact w181543 (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w w247127 w187560 w850106 using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (w850106 i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (w850106 i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ w247127 i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (w247127 i))
  have w747348 : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, w758509, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have w583709 : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [w747348, div_self (s0 i), one_smul]
  have w462446 : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have w810668 : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have w731930 := fun (σ : ℂ ≃+* ℂ) i => w616169 σ (w850106 i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => w648953 p (w421590 σ (w247127 i)) (w731930 σ i)
  have w582664 : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => w969539 W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨y, hy, E, r, A, cm, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, w133764, fun i => ⟨w247127 i, fun k => ⟨w187560 i k, ?_⟩, w810668 i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (w583709 j)).trans (w462446 i j), fun d => (w747348 i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ w731930 σ i, fun σ i j => h3 _ (h2 σ _ ((w583709 i).symm ▸ (g1 i).2.2.1 :)) _ ((w583709 j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => w395428.2 fun _ => trivial, fun _ _ => w395428.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (w187560 i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (w247127 i)
    have := div_mem (w452211 (L := L) (w452211 (L := L) (w187560 i) st) (w187560 i) j) (add_mem (w187560 i j) (w187560 i j))
    rw [w810668, mulVec_smul, w583709, w758509, smul_mulVec, w462446, w133764.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [w810668, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ w582664 ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => w988095 σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (w275882 σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (w810668 i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := w313671 aut (w247127 ⟨0, w133764.2⟩) (w187560 _) (W := V) fun σ => by
      rw [← hs, w988095]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((w051283.2 ((V.restrictScalars ℚ).comap (w512442 n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change w512442 n (ad L ℚ x *ᵥ z) ∈ V
    rw [w894268]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (w512442 n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, w731638 (w512442 n x) v k, by rw [w275882, w127979]; rfl⟩
  · rw [w059037, ← hs j, mulVec_smul]
    exact W.smul_mem _ (w582664 W u v (w731638 _ _ (g1 j).2.1))
  · obtain ⟨z, z0, w617143⟩ := w120277 v k
    obtain ⟨m, m1, w066881⟩ := w648953 p (w421590 σ z0) (w616169 σ (w617143 _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at w066881
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast w066881) ▸ m1

end w581521.LT
