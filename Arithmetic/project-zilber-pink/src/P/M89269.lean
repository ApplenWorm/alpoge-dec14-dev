import P.M75305
import P.M12687
import P.M95035

set_option autoImplicit false
noncomputable section
namespace w581521.H.w543396
open Matrix Complex w581521.L w581521.w234091.w634216
variable {D : w063846} {y : w295602 D.n ℝ}

theorem w600122 {n : ℕ} {L : w148367 n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : w295602 n R) :
    φ.mapMatrix (ad L R x) = ad L S (φ ∘ x) := Matrix.ext fun i j => by
  simp only [RingHom.mapMatrix_apply, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    map_intCast, Function.comp_apply]
theorem w366866 (h : y ∈ D.X) {g : w427199 D.n ℚ} (hm : w954675 D.L (g.map (Rat.cast : ℚ → ℂ)))
    (u : IsUnit (g.map (Rat.cast : ℚ → ℂ))) (fx : w343542 g *ᵥ y = y) : D.v463352 D g := by
  replace u : IsUnit g := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero
    (((Rat.castHom ℂ).map_det _).symm.trans (by rw [z, map_zero])))
  obtain ⟨g', hg⟩ := u.exists_right_inv
  exact ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, w883293 (Rat.castHom ℂ) hm, fun x m =>
    (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image (w343542 g *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := w715738 D.L) ⟨y, h, fx⟩
      (Set.image_subset_iff.2 fun z b => w954675.w715738 (g := w343542 g) (w883293 ofRealHom ((congrArg (w954675 D.L) (Matrix.ext fun i j =>
        ofReal_ratCast (g i j))).mpr hm)) (g' := w343542 g') (by rw [← w932100, hg, w261683])
        (connectedComponentIn_subset _ _ b)) ⟨x, m, rfl⟩)⟩
def v157470 (a s : ℂ) : ℂ := a * ((s * s - s) / 2) + a⁻¹ * ((s + s * s) / 2) + (1 - s * s)
theorem w208144 (a : ℂ) {s : ℂ} {v : w295602 D.n ℂ} (e : v926915 D.L (v337716 y) *ᵥ v = s • v) : v665522 D y a *ᵥ v = v157470 a s • v := by
  simp only [v665522, w957593, w992889, w804872, w415392, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e,
    mulVec_smul, v157470]
  module
theorem w802578 (a : ℂ) {M : w427199 D.n ℂ} (c : Commute M (D.w046811 y)) : Commute M (v665522 D y a) := by
  have c1 : Commute _ (D.pm y) := ((c.smul_right I).sub_right (c.pow_right 2)).smul_right _
  have c2 : Commute _ (D.v132842 y) := (((c.smul_right I).add_right (c.pow_right 2)).smul_right _).neg_right
  exact ((c2.smul_right a).add_right (c1.smul_right _)).add_right (((Commute.one_right M).sub_right c2).sub_right c1)
theorem w292313 {n : ℕ} {H M M' : w427199 n ℂ} (h : H * H * H = H)
    (e : ∀ s : ℂ, s = 0 ∨ s = 1 ∨ s = -1 → ∀ v, H *ᵥ v = s • v → M *ᵥ v = M' *ᵥ v) : M = M' := ext_iff_mulVec.2 fun v => by
  have h' : H *ᵥ H *ᵥ H *ᵥ v = H *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
  have e0 := e 0 (.inl rfl) (v - H *ᵥ H *ᵥ v) (by rw [mulVec_sub, h', sub_self, zero_smul])
  have e1 := e 1 (.inr (.inl rfl)) (H *ᵥ H *ᵥ v + H *ᵥ v) (by rw [mulVec_add, h', one_smul, add_comm])
  have e2 := e (-1) (.inr (.inr rfl)) (H *ᵥ H *ᵥ v - H *ᵥ v) (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
  simp only [mulVec_add, mulVec_sub] at e0 e1 e2
  linear_combination (norm := module) e0 + (2⁻¹ : ℂ) • e1 + (2⁻¹ : ℂ) • e2
theorem w205603 (h : y ∈ D.X) {a : ℂ} (a0 : a ≠ 0) : w954675 D.L (v665522 D y a) ∧ v665522 D y a * v665522 D y a⁻¹ = 1 := by
  have c : v692636 D.L (v337716 y) := w906345 (connectedComponentIn_subset _ _ h)
  refine ⟨fun z => w292313 c fun s m x e => ?_, w292313 c fun s m x e => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, w605519 z, w605519 (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (w292313 c fun t m' w e' => ?_)
    have k : v926915 D.L (v337716 y) *ᵥ ad D.L ℂ x *ᵥ w = (s + t) • ad D.L ℂ x *ᵥ w := by
      rw [mulVec_mulVec, ← eq_sub_iff_add_eq.1 (w661537 (v337716 y) x), add_mulVec, ← mulVec_mulVec, e, e', w758509, smul_mulVec,
        mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, w208144 a e, w208144 a e', w208144 a k, w758509, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ x *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    have := congrArg (· *ᵥ ad D.L ℂ x *ᵥ w) c
    simp only [← mulVec_mulVec, k, mulVec_smul, smul_smul] at this
    replace this := smul_left_injective ℂ z0 this
    congr 1
    rcases m with rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl <;>
      first | (norm_num [v157470, a0]; done) | (norm_num at this)
  · rw [← mulVec_mulVec, w208144 _ e, mulVec_smul, w208144 _ e, smul_smul, one_mulVec]
    rcases m with rfl | rfl | rfl <;> norm_num [v157470, a0]
theorem w174737 (c : D.w296332 y) (σ : ℂ ≃+* ℂ) : D.w046811 y *ᵥ (σ ∘ v337716 y) = 0 := by
  have M := (w958473 c.1).2.2
  refine (Submodule.span_le (p := LinearMap.ker (D.w046811 y).mulVecLin)).2 ?_ (w101330.2 fun φ => w990276.1 M
    (φ ∘ₗ (σ.toRingHom.comp ofRealHom).toRatAlgHom.toLinearMap) : σ ∘ v337716 y ∈ v015092 (D.v804134 y))
  rintro _ ⟨t, k, rfl⟩
  show D.w046811 y *ᵥ v337716 (w729349 t) = 0
  rw [w063846.w046811, w108612, ← w801708, w776037 c.2 y M _ (w663332 k)]
  exact funext fun _ => rfl
theorem w543519 (c : D.w296332 y) (i : Fin D.n) : IsIntegral ℚ (v337716 y i) := by
  have M := w958473 c.1
  have p : y ∈ w715738 D.L := connectedComponentIn_subset _ _ c.1
  obtain ⟨b, w747348, w583709⟩ := w582146 (D.v804134 y) (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (w585499 (w115923 M) _ (w663332 a) (w630102 k)) j)) ((w825663 D.L ℚ)⁻¹ *ᵥ Pi.single i 1)
  have e := w630102 w583709 y M.2.2
  rw [w198395, show w729349 (_ - b) = w729349 _ - w729349 b from funext fun _ => Rat.cast_sub _ _, mulVec_sub, dotProduct_sub,
    sub_eq_zero, w891079 y (w729349 b), show w825663 D.L ℝ = w343542 (w825663 D.L ℚ) from Matrix.ext fun i j => by simp [w825663, w343542], w506176,
    mulVec_mulVec, mul_nonsing_inv _ (w084195 p).isUnit, one_mulVec, show w729349 (Pi.single i 1) = Pi.single i 1 from
      funext fun j => by simp [w729349, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], dotProduct_single_one] at e
  have w246440 := w343292 (L := D.L) y (w729349 b)
  rw [w776037 c.2 y M.2.2 _ (w663332 w747348), w611040, w691207] at w246440
  rw [w691207] at e
  generalize ad D.L ℚ b = A at e w246440
  have r : (ad D.L ℝ y * w343542 A) * (ad D.L ℝ y * w343542 A) * (ad D.L ℝ y * w343542 A) = w343542 (-(A * A)) * (ad D.L ℝ y * w343542 A) := by
    have k : Commute (ad D.L ℝ y) (w343542 A) := sub_eq_zero.1 w246440.symm
    rw [← pow_three', k.mul_pow, p.1, show w343542 (-(A * A)) = -(w343542 A * w343542 A) from
      (map_neg (Rat.castHom ℝ).mapMatrix _).trans (congrArg _ (w932100 _ _)), neg_mul, neg_mul, ← mul_assoc,
      ← (k.mul_right k).eq]
    noncomm_ring
  generalize ad D.L ℝ y * w343542 A = T at e r
  rw [show v337716 y i = (T.map ofRealHom).trace from (congrArg ofReal e).trans (AddMonoidHom.map_trace ofRealHom T),
    trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ m => ?_
  obtain ⟨v, v0, w573381⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ μ).symm.trans (Polynomial.isRoot_of_mem_roots m))
  replace w573381 : T.map ofRealHom *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at w573381
    exact w573381.symm
  obtain rfl | w310890 := eq_or_ne μ 0
  · exact isIntegral_zero
  have k := congrArg (fun M : w427199 D.n ℝ => M.map ofRealHom *ᵥ v) r
  simp only [Matrix.map_mul, ← mulVec_mulVec, w573381, mulVec_smul] at k
  replace k : (-(A * A)).map (Rat.cast : ℚ → ℂ) *ᵥ v = (μ ^ 2) • v := by
    rw [pow_two, mul_smul, smul_right_injective _ w310890 k]
    exact congrArg (· *ᵥ v) (Matrix.ext fun i j => (ofReal_ratCast _).symm)
  refine IsIntegral.of_pow two_pos ⟨_, (-(A * A)).charpoly_monic, (smul_eq_zero.1 ((ev k _).symm.trans ?_)).resolve_right v0⟩
  rw [aeval_self_charpoly, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]

theorem tor (w109143 : w810138.F.w781405) : w804198 := by
  intro D y c
  classical
  obtain ⟨K, _, _, w182341, w983981⟩ : ∃ K : w870640, FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ I ∈ K ∧ ∀ i, v337716 y i ∈ K := by
    have it : ∀ o : Option (Fin D.n), IsIntegral ℚ (o.elim I (v337716 y)) := fun o => by
      cases o
      · exact IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)
      · exact w543519 c _
    obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ o : Option (Fin D.n), o.elim I (v337716 y) ∈ f.rootSet ℂ :=
      ⟨∏ o : Option (Fin D.n), minpoly ℚ (o.elim I (v337716 y)), fun o => (Polynomial.mem_rootSet_of_ne
        (Finset.prod_ne_zero_iff.2 fun o _ => minpoly.ne_zero (it o))).2 (by
          rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ o) (minpoly.aeval _ _))⟩
    have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
    have := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    exact ⟨IntermediateField.adjoin ℚ (f.rootSet ℂ), inferInstance, {}, IntermediateField.subset_adjoin _ _ (hf none),
      fun i => IntermediateField.subset_adjoin _ _ (hf (some i))⟩
  let ι : w427199 D.n K →+* w427199 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have w942729 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have w575353 : D.w046811 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, w983981 i⟩, w600122 _ _⟩
  have w475049 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.v132842 y ∈ ι.range := neg_mem (w942729 _ w475049 _ (add_mem (w942729 _ w182341 _ w575353) (pow_mem w575353 2)))
  have r2 : D.pm y ∈ ι.range := w942729 _ w475049 _ (sub_mem (w942729 _ w182341 _ w575353) (pow_mem w575353 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (w109143 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((v665522 D y a).map σ) (v665522 D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.w046811 y)) (D.w046811 y) := by
      have := w343292 (L := D.L) (v337716 y) (σ.symm ∘ v337716 y)
      rw [show ad D.L ℂ (v337716 y) *ᵥ _ = 0 from w174737 c _, w611040] at this
      exact (congrArg (Commute · _) (w600122 σ.symm.toRingHom (v337716 y))).mpr (sub_eq_zero.1 this.symm).symm
    exact w802578 b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((w802578 a k).map σ.mapMatrix).symm)
  obtain ⟨l, l1, w079641⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨K, l.map s, inferInstance, inferInstance, fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, cm,
    fun a w488808 a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (w079641 τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : v665522 D y a ∈ ι.range := add_mem (add_mem (w942729 _ w488808 _ r1) (w942729 _ (inv_mem w488808) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (v665522 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (w079641 τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, w079641 _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, w731638⟩ : w954675 D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ v337716 y = v337716 y := by
    rw [eg]
    refine List.prod_induction (fun M => w954675 D.L M ∧ IsUnit M ∧ M *ᵥ v337716 y = v337716 y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := w205603 c.1 a0
    have z : v665522 D y a *ᵥ (σ.symm ∘ v337716 y) = σ.symm ∘ v337716 y := by
      rw [w208144 a (s := 0) (by rw [v926915, smul_mulVec, show ad D.L ℂ (v337716 y) *ᵥ _ = 0 from w174737 c _, smul_zero, zero_smul])]
      simp [v157470]
    refine ⟨w883293 σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (v665522 D y a) (σ.symm ∘ v337716 y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ v337716 y = v337716 y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : w343542 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((w801708 _ y).trans ((congrArg (· *ᵥ v337716 y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans w731638)) i)
  exact ⟨of g, w366866 c.1 g1 g2 fx, fx, eg⟩

end w581521.H.w543396
