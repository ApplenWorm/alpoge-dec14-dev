import P.M10720
import P.M88619
import P.M96474

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w928202
open Matrix Finset NumberField IntermediateField Polynomial w314652 w765703 w896752 w777801
open Module (finrank)
open E (w870640)
open w209888 (w914793)
open w926680 (w871141)

def v382633 : w870640 := (RingHom.eqLocusField (starRingEnd ℂ) (RingHom.id ℂ)).toIntermediateField fun x => map_ratCast (starRingEnd ℂ) x
theorem w118080 (d : ℕ) (S : Finset ℂ) (h : ∀ a ∈ S, IsIntegral ℚ a ∧ (minpoly ℚ a).natDegree ≤ d) :
    finrank ℚ (adjoin ℚ (S : Set ℂ)) ≤ d ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty, IntermediateField.finrank_bot]; exact le_rfl
  | insert a S m k =>
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem m, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h a (mem_insert_self _ _)).1).trans_le (h a (mem_insert_self _ _)).2)
      (k fun b o => h b (mem_insert_of_mem o)))
theorem w947049 {P : ℚ[X]} {d : ℕ} (h : P.natDegree ≤ d) : FiniteDimensional ℚ (adjoin ℚ (P.rootSet ℂ)) ∧
    finrank ℚ (adjoin ℚ (P.rootSet ℂ)) ≤ (d + 1) ^ d := by
  have k : ∀ a ∈ P.rootSet ℂ, IsIntegral ℚ a := fun a m => (isAlgebraic_of_mem_rootSet m).isIntegral
  refine ⟨finiteDimensional_adjoin k, ?_⟩
  rw [← Set.coe_toFinset (P.rootSet ℂ)]
  refine (w118080 (d + 1) _ fun a m => ⟨k a (Set.mem_toFinset.1 m), (natDegree_le_of_dvd (minpoly.dvd _ _ (mem_rootSet.1
    (Set.mem_toFinset.1 m)).2) (mem_rootSet.1 (Set.mem_toFinset.1 m)).1).trans (by omega)⟩).trans (Nat.pow_le_pow_right d.succ_pos ?_)
  rw [← Set.ncard_eq_toFinset_card']
  exact (ncard_rootSet_le P ℂ).trans h
theorem w312980 (F : w870640) [FiniteDimensional ℚ F] : ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ finrank ℚ F ∧ ∀ σ, ∃ τ ∈ s, w822690 F σ τ := by
  have : NumberField F := ⟨⟩
  choose f hf using w209888.w119390.w800825 F.val.toRingHom
  classical
  exact ⟨univ.image f, card_image_le.trans_eq (Embeddings.card F ℂ), fun σ => ⟨_, mem_image_of_mem _
    (mem_univ (σ.toRingHom.comp F.val.toRingHom)), fun z m => (hf (σ.toRingHom.comp F.val.toRingHom) ⟨z, m⟩).symm⟩⟩
theorem gen (F : w870640) [FiniteDimensional ℚ F] : ∃ H : ℕ, F ≤ adjoin ℚ {z ∈ F | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H} := by
  have : NumberField F := ⟨⟩
  obtain ⟨H, hH⟩ := exists_nat_ge (∑ i, house (integralBasis F i))
  refine ⟨H, fun z m => ?_⟩
  have := congrArg F.val ((integralBasis F).sum_repr ⟨z, m⟩)
  rw [map_sum] at this
  refine (show _ = z from this) ▸ sum_mem fun i _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _
    ⟨Subtype.property _, map_isIntegral_int F.val (integralBasis_apply F i ▸ RingOfIntegers.isIntegral_coe _), fun σ =>
      (norm_embedding_le_house _ (σ.toRingHom.comp F.val.toRingHom)).trans ((single_le_sum (f := fun i => house (integralBasis F i))
        (fun _ _ => house_nonneg _) (mem_univ i)).trans hH)⟩)
theorem w755921 {r : ℚ} (h : IsIntegral ℤ (r : ℂ)) : ∃ y : ℤ, (y : ℚ) = r :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 h)
theorem w471209 : IsIntegral ℤ Complex.I := ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 two_ne_zero, by simp⟩
theorem w575345 {k : ℕ} (hk : 0 < k) : ((3 + 4 * Complex.I) / 5) ^ k ≠ 1 := fun e => by
  have := IsIntegral.of_pow (R := ℤ) hk (e ▸ isIntegral_one)
  obtain ⟨y, hy⟩ := w755921 (r := 6 / 5) (by
    convert this.add (map_isIntegral_int (starRingEnd ℂ) this) using 1
    simp only [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_I]; push_cast; ring)
  have : (5 * y : ℤ) = 6 := by exact_mod_cast (by rw [hy]; norm_num : (5 * y : ℚ) = 6)
  omega
theorem w588884 {L : w870640} (c : Lie.w296332 L) : Lie.w296332 (L ⊔ ℚ⟮Complex.I⟯) := by
  have := c.1
  have := adjoin.finiteDimensional (K := ℚ) w471209.tower_top
  have k : ∀ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := fun σ =>
    mul_self_eq_mul_self_iff.1 (by rw [← map_mul, Complex.I_mul_I, map_neg, map_one])
  refine ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m => ⟨w104928 (fun z m => (c.2.2 σ z m).1)
    ((adjoin_simple_le_iff (K := ℚ⟮Complex.I⟯.comap σ.toRingHom.toRatAlgHom)).2 ?_) z m,
    w015971 (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2) ((adjoin_simple_le_iff
      (K := (RingHom.eqLocusField (starRingAut.trans σ).toRingHom (σ.trans starRingAut).toRingHom).toIntermediateField fun x =>
        (map_ratCast _ x).trans (map_ratCast _ x).symm)).2 ?_) z m⟩⟩
  · change σ Complex.I ∈ ℚ⟮Complex.I⟯
    rcases k σ with e | e <;> rw [e]
    exacts [mem_adjoin_simple_self _ _, neg_mem (mem_adjoin_simple_self _ _)]
  · change σ (star Complex.I) = star (σ Complex.I)
    rcases k σ with e | e <;> simp [e]
theorem w420717 (pl : w210422) (v : Val ℂ) {a : ℤ} {q : ℕ} (h : a.natAbs ∣ q) : v.ν q ≤ v.ν a := by
  obtain ⟨k, e⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 h)
  rw [← Int.cast_natCast, e, Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.ν.nonneg _) ((pl 2).2.1 v _ (isIntegral_intCast k))
theorem w354104 (pl : w210422) (v : Val ℂ) (D : w063846) {c q : ℕ} (q0 : 0 < q) (h : D.n + 2 ≤ c)
    (d : (2 * c).factorial * (w825663 D.L ℤ).det.natAbs ∣ q) : v364617 D.L v c (v.ν q)⁻¹ := ⟨h, by
  have := w420717 pl v (a := (2 * c).factorial * (w825663 D.L ℤ).det) (q := q) (by rwa [Int.natAbs_mul, Int.natAbs_natCast])
  rwa [le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne')), mul_one, ← w421579.w323583 (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← Int.cast_natCast (Nat.factorial _), eq_intCast, ← Int.cast_mul]⟩
theorem w113447 (pl : w210422) (v : Val ℂ) {n n' g m p j q : ℕ} {ψ : Matrix (Fin n') (Fin n) ℂ} {e : w427199 n' ℂ} {π : w427199 n ℂ} (q0 : 0 < q)
    (d : m * g ∣ q) (p1 : v.ν p = 1) (w221971 : e * e = e) (r : LinearMap.range ψ.mulVecLin = LinearMap.range e.mulVecLin) (z : w789840 m e)
    (h : ∀ a, w914793 (ψ *ᵥ a) → w914793 (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)) (y : w295602 n ℂ) (s : ℝ) (s0 : 0 ≤ s) (k : v080436 v s (ψ *ᵥ y)) :
    v080436 v ((v.ν q)⁻¹ * s) (ψ *ᵥ π *ᵥ y) := fun i => by
  choose a ha using fun k => r.ge ⟨(m : ℂ) • Pi.single k 1, rfl⟩
  replace ha : ∀ k, ψ *ᵥ a k = e *ᵥ (m : ℂ) • Pi.single k 1 := ha
  have e1 : e *ᵥ ψ *ᵥ y = ψ *ᵥ y := let ⟨x, o⟩ := r.le ⟨y, rfl⟩
    (congrArg (e *ᵥ ·) o).symm.trans ((mulVec_mulVec x e e).trans (w221971.symm ▸ o))
  have w450000 : (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) i = 0 := by_contra fun o => by
    have := h (((1 / 2 : ℚ) / (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) i : ℂ) •
      ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) (fun i => by
      simp only [mulVec_smul, mulVec_sub, mulVec_sum, ha, smul_comm _ (m : ℂ), ← smul_sum]
      simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', e1, sub_self, smul_zero]
      exact isIntegral_zero) i
    rw [mulVec_smul, mulVec_smul, smul_comm, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ o] at this
    obtain ⟨y, hy⟩ := w755921 this
    have : (2 * y : ℤ) = 1 := by exact_mod_cast (by rw [hy]; norm_num : (2 * y : ℚ) = 1)
    omega
  simp only [mulVec_sub, mulVec_smul, mulVec_sum, smul_sub, smul_sum, Pi.sub_apply, Finset.sum_apply, sub_eq_zero,
    smul_comm _ ((ψ *ᵥ y) _)] at w450000
  have := v660036 (v := v) univ s0 fun x _ => (map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) ((pl 2).2.1 v _
    (h (a x) (fun l => by simpa [ha, mulVec_smul] using z l x) i))).trans (k x))
  rw [le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))]
  refine le_trans ?_ ((congrArg v.ν w450000).trans_le this)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Nat.cast_mul, Nat.cast_pow, map_pow, p1, one_pow, mul_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using w420717 pl v (a := (m * g : ℕ)) d) (v.ν.nonneg _)

set_option maxHeartbeats 800000 in
theorem w592866 (w025910 : w096297) (w015397 : w288868) (psi : w600981) (w246276 : w919769) (w566004 : w164138) (pl : w210422) : w950166 := by
  intro D D' w563522
  obtain ⟨c₁, w025910⟩ := w025910 D w563522
  obtain ⟨c₂, w015397⟩ := w015397 D
  obtain ⟨c₃, F₀, f₀, t₀, psi⟩ := psi D D'
  obtain ⟨c₄, w246276⟩ := w246276
  obtain ⟨d, hd⟩ : ∃ d, d = (D.n + 1) ^ D.n := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ x, x = d * finrank ℚ ℚ⟮Complex.I⟯ * finrank ℚ F₀ := ⟨_, rfl⟩
  refine ⟨D.n + D'.n + 2 + d' * d + d' * c₄, fun c hc f => ?_⟩
  obtain ⟨F', f', hf, t', w246276⟩ := w246276 f
  have := adjoin.finiteDimensional (K := ℚ) w471209.tower_top
  obtain ⟨H, hH⟩ := gen (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F'))
  obtain ⟨w319233, w566004⟩ := w566004 (d' * finrank ℚ F')
  obtain ⟨k, hk⟩ : ∃ x, x = (2 * c).factorial * (w825663 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ x, x = (2 * c).factorial * (w825663 D'.L ℤ).det.natAbs := ⟨_, rfl⟩
  obtain ⟨a₁, h₁⟩ : ∃ x, x = (c₁ + (H + 2) + 1) * w319233 := ⟨_, rfl⟩
  obtain ⟨a₂, h₂⟩ : ∃ x, x = c₁ + (c₁ + 1 + 1) * c₂ + (c₃ + 3) + k + k' + 5 + (a₁ + a₁ + 1) := ⟨_, rfl⟩
  refine ⟨(d' + 1) * finrank ℚ F', a₂ * 11, fun P => ?_⟩
  by_cases hP : P.natDegree ≤ D.n
  swap
  · exact ⟨F', ⟨⟩, Nat.le_mul_of_pos_left _ d'.succ_pos, hf, fun y U t E x 𝔱 δ e h =>
      let ⟨_, _, _, _, o, _⟩ := w025910 y U t E x 𝔱 δ h; (hP (e ▸ o)).elim⟩
  obtain ⟨w568150, w190416⟩ := w947049 hP
  obtain ⟨L, hL⟩ : ∃ L : w870640, L = adjoin ℚ (P.rootSet ℂ) ⊔ ℚ⟮Complex.I⟯ ⊔ F₀ := ⟨_, rfl⟩
  have fL : FiniteDimensional ℚ L := hL ▸ inferInstance
  have w258383 : finrank ℚ L ≤ d' := hL ▸ hd' ▸ (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul_right _ (hd ▸ w190416))))
  have fr : FiniteDimensional ℚ ↥(L ⊓ v382633) := .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left)
  have w162267 := (finrank_sup_le L F').trans (Nat.mul_le_mul_right _ w258383)
  have w553261 : L ⊓ v382633 ⊔ F' ≤ L ⊔ F' := sup_le_sup_right inf_le_left _
  have w498638 : NumberField ↥(L ⊓ v382633 ⊔ F') := ⟨⟩
  have w354340 : NumberField ↥(L ⊔ F') := ⟨⟩
  have w663594 : NumberField ↥(L ⊔ (L ⊓ v382633 ⊔ F')) := ⟨⟩
  refine ⟨L ⊓ v382633 ⊔ F', w498638, ((finrank_le_of_le_right w553261).trans w162267).trans (Nat.mul_le_mul_right _ d'.le_succ),
    hf.trans (finrank_le_of_le_right le_sup_right), fun y U t E x 𝔱 δ w188036 tr => ?_⟩
  subst w188036
  obtain ⟨R, q₁, b₁, w022064, -, hχ⟩ := w025910 y U t E x 𝔱 δ tr
  have w794754 : adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ L := hL ▸ le_sup_left.trans le_sup_left
  have w635076 : ∀ (K : w870640) [NumberField K], K ≤ L ⊔ F' → (discr K).natAbs ≤ (E + 2) ^ a₁ := fun K _ l =>
    (w566004 _ K {z ∈ L ⊔ F' | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ (q₁ + H : ℕ)} _ w162267 (le_antisymm (by
      have e : L ⊔ F' = adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ⊔ (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F')) := by rw [hL, sup_assoc, sup_assoc]
      refine e.trans_le (sup_le (adjoin_le_iff.2 fun χ m => ?_) (hH.trans (adjoin.mono _ _ _ fun z m =>
        ⟨(le_sup_right.trans e.ge) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩)))
      rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 w022064.pt.2.1.ne') χ]
      refine mul_mem (inv_mem (_root_.natCast_mem _ _)) (subset_adjoin _ _ ⟨mul_mem (_root_.natCast_mem _ _) ((w794754.trans le_sup_left)
        (subset_adjoin _ _ m)), (hχ χ m).1, fun σ => ?_⟩)
      rw [map_mul, map_natCast, norm_mul, (hχ (σ χ) (rootSet_mapsTo σ.toRingHom.toRatAlgHom m)).2, mul_one, Complex.norm_natCast]
      exact Nat.cast_le.2 (by omega)) (adjoin_le_iff.2 fun z m => m.1)) l fun z m => m.2).trans
        (h₁ ▸ v049081 ((add_assoc q₁ H 2).trans_le (w379915 (W := E + 2) (by omega) b₁ (w133489 (by omega) (H + 2)))) _)
  refine ⟨(w635076 _ w553261).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun y' U' B β e e' ψ p p' x' w123008 δ' N gp ex ⟨M', m', w573091⟩
    w731930 pp w296076 w915672 ⟨g, g1, w586492, j, w779923⟩ w069996 ⟨g', w457809, w606692, j', w797981⟩ ir hN => ?_⟩
  obtain ⟨R', q₂, b₂, w200568, w102650, -⟩ := w025910 y U t E x' w123008 δ' w069996
  obtain ⟨sl, eL, w410163, ε, μ, w, q₃, b₃, w451517⟩ := w015397 y U t B E q₁ e x 𝔱 δ R _ gp w731930.fac.1 tr w022064
  obtain ⟨sl', -, -, _, _, _, _, -, w675613⟩ := w015397 y U t B E q₂ e x' w123008 δ' R' _ gp w731930.fac.1 w069996 w200568
  obtain ⟨M, m, w807418⟩ := gp.w336717.2
  obtain ⟨w603763, w334453, w044465⟩ := psi y y' U U' β e e' ψ M M' gp.w336717.1.1 ex.1 w731930 w807418 w573091
  obtain ⟨c0, w959335, w285858⟩ := w044465 _ R sl
  obtain ⟨l, hl⟩ : ∃ l, l = [q₁, q₂, q₃, c₃ * M ^ 2, c₃ * M' ^ 2 * g, c₃ * M' ^ 2 * g', k, k', 5, p * p',
    (discr ↥(L ⊓ v382633 ⊔ F')).natAbs + (discr ↥(L ⊔ (L ⊓ v382633 ⊔ F'))).natAbs] := ⟨_, rfl⟩
  have w374330 : ∀ D : w063846, 0 < (2 * c).factorial * (w825663 D.L ℤ).det.natAbs := fun D => mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2
    fun z => w581521.L.w084195 (R := ℚ) D.mem (by rw [← w421579.w323583 (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]))
  have q0 : 0 < l.prod := List.prod_pos (by
    have := w807418.1
    have := w573091.1
    simp only [hl, List.forall_mem_cons]
    exact ⟨w022064.pt.2.1, w200568.pt.2.1, w451517.ww.2.2.2.1, by positivity, by positivity, by positivity, hk ▸ w374330 D, hk' ▸ w374330 D', by omega,
      mul_pos pp.pos w296076.pos, Nat.add_pos_left (Int.natAbs_pos.2 (discr_ne_zero _)) _, by simp⟩)
  have w269440 : ∀ a ∈ l, a ∣ l.prod := fun a => List.dvd_prod
  generalize hq : l.prod = q at q0 w269440
  simp only [hl, List.forall_mem_cons] at w269440
  obtain ⟨v1, v2, v3, w490815, w269817, v6, w623771, w094963, w224244, v10, w291968, -⟩ := w269440
  have w809109 : Lie.w296332 L := hL ▸ w579732 (w588884 w022064.pt.2.2) ⟨f₀, t₀⟩
  have eK : w650035 (L ⊓ v382633) e := fun a b => ⟨w794754 (eL a b), congrFun₂ w410163 a b⟩
  have iK : ∀ {a b : Type} (A : Matrix a b ℂ), (∀ σ : ℂ ≃+* ℂ, w822690 F₀ σ (.refl ℂ) → e.map σ = e → A.map σ = A) →
      w650035 (L ⊓ (L ⊓ v382633 ⊔ F')) A := fun A h a b => (le_inf inf_le_left le_sup_left : L ⊓ v382633 ≤ L ⊓ (L ⊓ v382633 ⊔ F')) (w130735 fun σ w412269 => congrFun₂ (h σ (fun z o => w412269 z
    ⟨(hL ▸ le_sup_right : F₀ ≤ L) o, (t₀ z o σ).2⟩) (ext fun a b => w412269 _ (eK a b))) a b)
  have w425804 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ε * ε.map σ = ε := fun σ o => by
    obtain ⟨z, hz⟩ := w451517.fa.2.2.2 _ (w421579.w543918 σ w451517.fa.2.2.1)
    have := congrArg (· * e) hz
    simp only [mul_assoc, smul_mul_assoc, show ε.map σ * e = e by rw [← o, ← Matrix.map_mul, w451517.fa.2.1], w451517.fa.2.1] at this
    rw [hz, ← smul_left_injective ℂ (fun z => w451517.mu.2.2.2.1 (by rw [z, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
  have pi : ∀ (T : Submodule ℂ _) (R : w288919 D.L T) i, R.π i * R.π i = R.π i := fun T R i => w421579.w231635 fun y => by
    obtain ⟨s, o⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [← mulVec_mulVec, ← o, mulVec_smul, (R.w314679 i).2.1]
  refine ⟨q, hq ▸ (List.prod_le_pow_card l ((B + E + p + p' + 2) ^ a₂) ?_).trans_eq (by rw [hl, pow_mul]; rfl),
    ⟨⟨δ, δ', R, R', L, _, ε, μ, w, (3 + 4 * Complex.I) / 5, ⟨w563522, gp.w336717.1.1, w731930, pp, w296076, w915672, v10, ir, hN⟩,
    ⟨⟨⟨w022064.pt.1, q0, w809109⟩, fun i => let ⟨a, b, c, d, e⟩ := w022064.pr i; ⟨a, w489444 b v1, fun x y => w794754 (c x y), fun x => w794754 (d x), e⟩,
      fun c a m z => ⟨(w022064.w779923 c a m z).1, fun j => w794754 ((w022064.w779923 c a m z).2 j)⟩⟩, ⟨⟨w200568.pt.1, q0, w200568.pt.2.2⟩, fun i =>
      ⟨(w200568.pr i).1, w489444 (w200568.pr i).2.1 v2, (w200568.pr i).2.2⟩, w200568.w779923⟩, (finrank_sup_le _ _).trans
        ((Nat.mul_le_mul w258383 (hd ▸ (w947049 w102650).2)).trans (by omega))⟩,
    ⟨⟨w451517.fa, w451517.mu, let ⟨a, b, c, _, e, f, g⟩ := w451517.ww; ⟨a, b, c, q0, w489444 e v3, w489444 f v3, g⟩⟩, w675613.mu.2.2.2.2.2, w603763, sl, sl',
      w489444 w959335 w490815⟩, fun v o => ?_, ⟨⟨inferInstance, fun z m σ => ⟨w104928 (L := L ⊓ v382633) (σ := σ) (fun z m => ⟨(w809109.2.2 σ z m.1).1,
        (w809109.2.2 σ z m.1).2.symm.trans (congrArg σ m.2)⟩) (fun z m => (t' z m σ).1) z m,
      sup_le (c := v382633) inf_le_right (fun z m => (t' z m σ).2) m⟩⟩, fun z m o => (le_sup_left : L ⊓ v382633 ≤ _) ⟨m, o⟩, iK e fun _ _ => id,
      iK ε fun σ _ o => ?_, iK ψ w334453, fun l v => ?_, w498638, w663594, Nat.le_of_dvd q0 w291968⟩, ?_, by
        simp only [star_div₀, star_add, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
        linear_combination (-16 / 25) * Complex.I_mul_I, ?_, fun _ o _ => w575345 o⟩⟩⟩
  · obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
    have w926680 : 2 ≤ W := by omega
    have up : ∀ {x a}, x ≤ W ^ a → a ≤ a₂ → x ≤ W ^ a₂ := fun h o => h.trans (Nat.pow_le_pow_right (by omega) o)
    have w087680 : ∀ {x a}, x ≤ (E + 2) ^ a → x ≤ W ^ a := fun h => h.trans (Nat.pow_le_pow_left (by omega) _)
    have w991243 : ∀ {x y}, x ≤ W → y ≤ W → c₃ * x ^ 2 * y ≤ W ^ a₂ := fun h o => up (a := c₃ + 2 + 1) (by
      rw [pow_succ W, pow_add W]; exact Nat.mul_le_mul (Nat.mul_le_mul (w133489 w926680 _) (Nat.pow_le_pow_left h 2)) o) (by omega)
    simp only [hl, List.forall_mem_cons, ← hW]
    exact ⟨up (w087680 b₁) (by omega), up (w087680 b₂) (by omega), up (b₃.trans (v049081 ((by omega : B + q₁ + 2 ≤ q₁ + W).trans
      (w379915 w926680 (w087680 b₁) (pow_one W).ge)) _)) (by omega), mul_one (c₃ * _) ▸ w991243 (by omega) (by omega), w991243 (by omega) (by omega),
      w991243 (by omega) (by omega), up (w133489 w926680 _) (by omega), up (w133489 w926680 _) (by omega), up (w133489 w926680 _) (by omega),
      up (a := 2) ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq W).symm) (by omega), up (w379915 w926680 (w087680 (w635076 _ w553261))
        (w087680 (w635076 _ (sup_le le_sup_left w553261)))) (by omega), by simp⟩
  · have n1 : ∀ a : ℕ, v.ν a ≤ 1 := fun a => (pl 2).2.1 v _ (isIntegral_natCast a)
    replace o : v.ν p * v.ν p' = 1 := (map_mul _ _ _).symm.trans o
    exact ⟨⟨w354104 pl v D q0 (by omega) (hk ▸ w623771), w354104 pl v D' q0 (by omega) (hk' ▸ w094963)⟩, ⟨w603763, sl, sl'⟩,
      w614080 v pl q0 (.refl ℂ) (w489444 w959335 w490815), w614080 v pl q0 (.refl ℂ) (w489444 w285858 ((dvd_mul_right _ _).trans w269817)),
      fun i => w614080 v pl q0 (.refl ℂ) (w489444 (w022064.pr i).2.1 v1), fun i => w614080 v pl q0 (.refl ℂ) (w489444 (w200568.pr i).2.1 v2),
      fun i => w113447 pl v q0 w269817 ((n1 p).antisymm (o.ge.trans (mul_le_of_le_one_right (v.ν.nonneg _) (n1 p')))) w603763.2.1.1 w603763.2.2.2.1 w285858
        (w779923 _ (w022064.pr i).1 (pi _ R i)), fun i => w113447 pl v q0 v6 ((n1 p').antisymm (o.ge.trans (mul_le_of_le_one_left (v.ν.nonneg _)
          (n1 p)))) w603763.2.1.1 w603763.2.2.2.1 w285858 (w797981 _ (w200568.pr i).1 (pi _ R' i))⟩
  · have := congrArg (·.map σ) (w425804 σ.symm (ext fun a b => σ.symm_apply_eq.2 (congrFun₂ o a b).symm))
    simp only [Matrix.map_mul, Matrix.map_map, show ⇑σ ∘ ⇑σ.symm = id from funext σ.apply_symm_apply, Matrix.map_id] at this
    rw [← this, w123324.w680892 D.mem (w421579.w543918 σ w451517.fa.2.2.1) w451517.fa.2.2.1, w425804 σ o]
  · obtain ⟨s, s1, s2⟩ := w312980 L
    obtain ⟨s', s1', s2'⟩ := w246276 l v
    classical
    refine ⟨(s ×ˢ s').image fun a => Classical.epsilon fun σ => w822690 L σ a.1 ∧ w822690 F' σ a.2, card_image_le.trans ((card_product _ _).trans_le
      ((Nat.mul_le_mul (s1.trans w258383) s1').trans (by omega))), fun σ w685942 => ?_⟩
    obtain ⟨τ, m, a⟩ := s2 σ
    obtain ⟨τ', m', a'⟩ := s2' σ w685942
    have := Classical.epsilon_spec (p := fun σ => w822690 L σ τ ∧ w822690 F' σ τ') ⟨σ, a, a'⟩
    exact ⟨_, mem_image_of_mem _ (mk_mem_product m m'), w015971 (fun z o => (a z o.1).trans (this.1 z o.1).symm)
      fun z o => (a' z o).trans (this.2 z o).symm⟩
  · exact div_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) ((hL ▸ le_sup_right.trans le_sup_left : _ ≤ L)
      (mem_adjoin_simple_self _ _)))) (ofNat_mem _ _)
  · obtain ⟨z, rfl⟩ := w224244
    convert (isIntegral_natCast z).mul ((isIntegral_natCast 3).add ((isIntegral_natCast 4).mul w471209)) using 1
    push_cast; ring

end w581521.w608183.w928202
