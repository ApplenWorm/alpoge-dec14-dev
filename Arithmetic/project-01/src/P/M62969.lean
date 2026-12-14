import P.M20782

set_option autoImplicit false

noncomputable section

open MvPolynomial w341306

namespace w675311
namespace w399263

theorem v894845 {K L M M' J : Type} [Field K] [Field L] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module L M']
    [Fintype J] (φ : K →+* L) (f : M →+ M') (hf : ∀ (a : K) x, f (a • x) = φ a • f x) (G : J → M) :
    Module.finrank L (Submodule.span L (Set.range fun j => f (G j))) ≤
      Module.finrank K (Submodule.span K (Set.range G)) := by
  haveI : FiniteDimensional K (Submodule.span K (Set.range G)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range G)
  let b := Module.finBasis K (Submodule.span K (Set.range G))
  haveI : FiniteDimensional L (Submodule.span L (Set.range fun i => f (b i : M))) :=
    FiniteDimensional.span_of_finite L (Set.finite_range _)
  have h1 : Submodule.span L (Set.range fun j => f (G j)) ≤ Submodule.span L (Set.range fun i => f (b i : M)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have e := congrArg (fun v : Submodule.span K (Set.range G) => f (v : M))
      (b.sum_repr ⟨G j, Submodule.subset_span ⟨j, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, hf] at e
    show f (G j) ∈ Submodule.span L (Set.range fun i => f (b i : M))
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 := finrank_range_le_card (R := L) (fun i => f (b i : M))
  rw [Fintype.card_fin] at h2
  exact (Submodule.finrank_mono h1).trans h2

theorem w590659 (k : w566127) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : w572068 s N A) :
    w553143 d (map φ F) = w910061 φ (w553143 d F) := by
  obtain ⟨e, -, he⟩ := (k.w553143 s N d).1
  funext β
  ext α
  rw [he, w910061, coeff_map, coeff_map, he]

theorem w320400 (k : w566127) {s N d : ℕ} {A : Type} [CommRing A] (u : A) (F : w572068 s N A) (β : v167553 s N d) :
    w553143 d (C u * F) β = u • w553143 d F β := by
  obtain ⟨e, -, he⟩ := (k.w553143 s N d).1
  ext α
  rw [he, coeff_C_mul, coeff_smul, he, smul_eq_mul]

theorem w553629 {N : ℕ} {A J J' : Type} [CommRing A] {G : J → v288669 N A} {G' : J' → v288669 N A}
    (h : Submodule.span A (Set.range G) = Submodule.span A (Set.range G')) : gen G = gen G' := by
  unfold gen Ideal.span
  rw [← Submodule.span_span_of_tower A (v288669 N A) (Set.range G), h, Submodule.span_span_of_tower]

theorem w836992 {s N : ℕ} {A : Type} [CommRing A] (g : Matrix (Fin N) (Fin N) A) (π : Equiv.Perm (Fin (s + 1)))
    (F : w572068 s N A) : rename (Prod.map π id) (w547636 g F) = w547636 g (rename (Prod.map π id) F) := by
  have : (rename (Prod.map π id) : w572068 s N A →ₐ[A] w572068 s N A).comp
      (aeval (fun q : v973332 s N => ∑ j, C (g q.2 j) * X (q.1, j))) =
      (aeval (fun q : v973332 s N => (∑ j, C (g q.2 j) * X (q.1, j) : w572068 s N A))).comp (rename (Prod.map π id)) := by
    apply MvPolynomial.algHom_ext
    intro q
    simp [Prod.map]
  exact DFunLike.congr_fun this F

theorem w156094 (k : w566127) {s N n d a b : ℕ} {K : Type} [Field K] {F : w572068 s N K} (h : w371974 n d a b F) :
    w966096 (N - (n + 1)) d ⊤ F := by
  let ψ : K →+* ↥(⊤ : ValuationSubring K) :=
    (RingHom.id K).codRestrict (⊤ : ValuationSubring K) fun x => ValuationSubring.mem_top x
  obtain ⟨I, hI⟩ := h.trans
  refine ⟨map ψ F, ?_, ?_, I, ?_⟩
  · rw [map_map]
    exact map_id F
  · rw [w590659 k]
    refine (((k.gen N K _ (w553143 d F)).2.2.2 _ ψ).2.2.1 _).1 fun E _ φ x hx => ?_
    obtain ⟨ι, κ, q, -, hq⟩ := h.nice.1.2.1 E φ x hx
    rw [eval₂_mul] at hq
    exact ⟨ι, κ, right_ne_zero_of_mul hq⟩
  · rw [((k.w547636 s N K F).2.2.2.2.2.1 _ ψ).2.2.1 I]
    have := (IsUnit.mk0 _ hI).map ψ
    rwa [ψ.map_det] at this

theorem w712651 (k : w566127) (w733344 : w296071) {s N n d a b : ℕ} {K : Type} [Field K] {F : w572068 s N K}
    (h : w371974 n d a b F) (g : GL (Fin N) K) :
    w371974 n d a b (w547636 g.val F) ∧ w001567 d (w547636 g.val F) = move g (w001567 d F) := by
  have hs := ((k.w553143 s N d).2 K F h.w248965).2.1 g
  refine ⟨⟨h.pos, ?_, ((k.w547636 s N K F).2.2.2.1 d h.w248965).1 _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h0
    apply h.ne
    have e := (k.w547636 s N K F).2.1 g.val (g⁻¹).val
    rw [h0, Units.mul_inv, (k.w547636 s N K F).1] at e
    rw [← e]
    exact map_zero _
  · intro π
    rw [w836992, h.alt, Units.smul_def, Units.smul_def]
    exact map_zsmul (aeval _) _ _
  · rw [hs]
    refine le_trans ?_ h.rank
    exact v894845 (RingHom.id K)
      (aeval (fun i => (∑ j, C (g.val i j) * X j : v288669 N K)) : v288669 N K →ₐ[K] v288669 N K).toRingHom.toAddMonoidHom
      (fun a x => map_smul (aeval (fun i => (∑ j, C (g.val i j) * X j : v288669 N K)) : v288669 N K →ₐ[K] v288669 N K) a x) (w553143 d F)
  · exact (k.nice N n d a b K _ (w553143 d F) h.nice).2 _ g hs
  · obtain ⟨F₀, h0, -, I, hI⟩ := w733344 s N _ d K ⊤ F g h.w248965
      (fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) (w156094 k h)
    refine ⟨I, ?_⟩
    rw [← h0, ((k.w547636 s N _ F₀).2.2.2.2.2.1 _ _).2.2.1 I]
    have := hI.map (⊤ : ValuationSubring K).subtype
    rw [RingHom.map_det] at this
    exact this.ne_zero
  · unfold w001567
    rw [w553629 hs, (k.move N K (gen (w553143 d F)) g).2.2.2.2.1, (k.move N K (gen (w553143 d F)) g).2.2.2.1]

theorem w821253 (k : w566127) {s N n d a b : ℕ} {K : Type} [Field K] {F : w572068 s N K} (h : w371974 n d a b F) (u : Kˣ) :
    w371974 n d a b (C (u : K) * F) ∧ w001567 d (C (u : K) * F) = w001567 d F := by
  have hs : Submodule.span K (Set.range (w553143 d (C (u : K) * F))) = Submodule.span K (Set.range (w553143 d F)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨β, rfl⟩
    · rw [w320400 k]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
    · have e : w553143 d F β = (u : K)⁻¹ • w553143 d (C (u : K) * F) β := by
        rw [w320400 k, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  refine ⟨⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mul_ne_zero (fun h0 => u.ne_zero (C_injective _ _ (h0.trans C_0.symm))) h.ne
  · rw [C_mul']
    exact support_smul.trans h.w248965
  · intro π
    rw [map_mul, rename_C, h.alt, Units.smul_def, Units.smul_def, mul_smul_comm]
  · rw [hs]
    exact h.rank
  · refine (k.nice N n d a b K _ (w553143 d F) h.nice).2 _ 1 ?_
    rw [hs]
    congr 2
    funext β
    exact ((k.subst N K _).1).symm
  · obtain ⟨I, hI⟩ := h.trans
    refine ⟨I, ?_⟩
    have e : w141780 I (C (u : K) * F) = (u : K) • w141780 I F := by
      ext q r
      simp only [w141780, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pderiv_C_mul]
      rw [← coeff_C_mul, Finset.mul_sum]
      exact congrArg (fun f : w572068 s N K => f.coeff (I q))
        (Finset.sum_congr rfl fun l _ => mul_left_comm (X (l, r.2) : w572068 s N K) _ _)
    rw [e, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ u.ne_zero) hI
  · unfold w001567
    rw [w553629 hs]

theorem w494663 (k : w566127) {s N n d a b : ℕ} {K L : Type} [Field K] [Field L] {F : w572068 s N K} (h : w371974 n d a b F)
    (φ : K →+* L) : w371974 n d a b (map φ F) := by
  refine ⟨h.pos, ?_, ((k.w547636 s N K F).2.2.2.2.2.1 _ φ).2.2.2.2 d h.w248965, ?_, ?_, ?_, ?_⟩
  · intro h0
    exact h.ne (map_injective φ φ.injective (h0.trans (map_zero _).symm))
  · intro π
    rw [← map_rename, h.alt, Units.smul_def, Units.smul_def, map_zsmul]
  · rw [w590659 k]
    refine le_trans ?_ h.rank
    exact v894845 φ (map φ : v288669 N K →+* v288669 N L).toAddMonoidHom (fun a x => by
      show map φ (a • x) = φ a • map φ x
      rw [← C_mul', ← C_mul', map_mul, map_C]) (w553143 d F)
  · rw [w590659 k]
    exact (k.nice N n d a b K _ (w553143 d F) h.nice).1 L φ
  · obtain ⟨I, hI⟩ := h.trans
    refine ⟨I, ?_⟩
    rw [((k.w547636 s N K F).2.2.2.2.2.1 _ φ).2.2.1 I]
    have := (IsUnit.mk0 _ hI).map φ
    rw [φ.map_det] at this
    exact this.ne_zero

end w399263

open w399263 in
theorem w071930 : w566127 → w296071 → w202802 → w198649 := by
  intro k w733344 gg s N n d a b K _ _ F
  refine ⟨fun h => ⟨w712651 k w733344 h, w821253 k h, w156094 k h⟩, fun L _ φ => ⟨fun h => ?_, fun h => w494663 k h φ⟩⟩
  have hm : w294144 d F := by
    have := h.w248965
    unfold w294144 at this ⊢
    rwa [support_map_of_injective F φ.injective] at this
  obtain ⟨u, hu, hφ⟩ := gg s N n d a b K K F hm
  have := hφ L φ (fun h0 => hu (φ.injective (h0.trans (map_zero φ).symm))) h
  have e : map (algebraMap K K) F = F := map_id F
  rwa [e] at this

end w675311
