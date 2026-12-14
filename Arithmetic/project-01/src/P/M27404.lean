import P.M69248
import P.M46779
import P.M52781

namespace w595962

open w807688 NumberField IntermediateField Matrix

variable {K : w870640} [NumberField K] {n : ℕ}

theorem w555237 {p : ℕ} [Fact p.Prime] {ι : w340002 →+* PadicAlgCl p} {v : Fin n → w340002}
    (h : ∀ γ : v419327 K, w963085 ι 1 γ.1 → ∀ i, γ.1 (v i) = v i) {M : Submodule (v942309 ι) (Fin n → w340002)}
    (hM : ∀ γ : v419327 K, γ.1 ∘ v ∈ M) : v ∈ Submodule.span (v942309 ι) {u ∈ M | ∀ i, u i ∈ K} := by
  classical
  have := v790910.w171972.w196243 K
  let L := adjoin K (Set.range v)
  have : FiniteDimensional K L := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField L := .of_module_finite K L
  let x (i) : L := ⟨v i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have int (τ : L →ₐ[K] w340002) (y : 𝓞 L) : τ y ∈ v942309 ι := w217432.w711555.w265827 (ι.comp τ.toRingHom) y
  have sep (τ : L →ₐ[K] w340002) : ∃ y : 𝓞 L, τ ≠ L.val → 1 ≤ ‖ι (L.val y - τ y)‖ := by
    by_contra! c
    refine (c 0).1 (AlgHom.ext fun z => ι.injective (RingHom.congr_fun (w960682 (ι := ι.comp L.val.toRingHom)
      (τ := ι.comp τ.toRingHom) (fun z => ?_) fun y => (congrArg norm (map_sub ι _ _)).ge.trans_lt (c y).2) z).symm)
    obtain ⟨w, e⟩ := w217432.w711555.w847113 K p ι z fun γ f =>
      (adjoin_le_iff (F := K) (T := ((γ.1 : w340002 →+* w340002).eqLocusField
      (RingHom.id w340002)).toIntermediateField fun a : K => γ.2 a a.2)).2 (Set.range_subset_iff.2 (h γ f)) z.2
    exact ⟨algebraMap K L w, e, congrArg ι (τ.commutes w)⟩
  choose y hy using sep
  have key (S : Finset (L →ₐ[K] w340002)) : ∀ a : 𝓞 L, ∑ τ : L →ₐ[K] w340002, ((∏ s ∈ S, (τ (y s) - s (y s))) * τ a) • τ ∘ x ∈
      Submodule.span (v942309 ι) {u ∈ M | ∀ i, u i ∈ K} := by
    induction S using Finset.induction_on with
    | empty =>
      refine fun a => Submodule.subset_span ⟨sum_mem fun τ _ => ?_, fun i => ?_⟩
      · let γ := AlgEquiv.ofBijective (τ.liftNormal w340002) (AlgHom.normal_bijective K w340002 w340002 _)
        rw [Finset.prod_empty, one_mul, show τ ∘ x = γ ∘ v from funext fun i => (τ.liftNormal_commutes w340002 (x i)).symm]
        exact M.smul_mem ⟨_, int τ a⟩ (hM ⟨γ.toRingEquiv, fun z m => γ.commutes ⟨z, m⟩⟩)
      · simp only [Finset.prod_empty, one_mul, Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, ← map_mul,
          ← trace_eq_sum_embeddings]
        exact Subtype.mem _
    | insert s S o ih =>
      intro a
      convert sub_mem (ih (y s * a)) (Submodule.smul_mem _ ⟨_, int s (y s)⟩ (ih a)) using 1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change _ = _ - (s (y s) : w340002) • (_ : Fin n → w340002)
      push_cast
      rw [Finset.prod_insert o, map_mul, smul_smul, ← sub_smul]
      congr 1
      ring
  have := key (Finset.univ.erase L.val) 1
  rw [Finset.sum_eq_single L.val (fun τ _ o => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨o, Finset.mem_univ _⟩) (sub_self _), zero_mul, zero_smul])
    fun o => (o (Finset.mem_univ _)).elim] at this
  generalize hu : (∏ s ∈ _, _ : w340002) * _ = u at this
  have one : 1 ≤ ‖ι u‖ := by
    rw [← hu, show L.val (1 : 𝓞 L) = 1 from rfl, mul_one, map_prod, norm_prod]
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun s m => hy s (Finset.ne_of_mem_erase m)
  convert Submodule.smul_mem _ ⟨u⁻¹, by rw [w584839, map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ one⟩ this
  exact (inv_smul_smul₀ (fun o : u = 0 => by rw [o, map_zero, norm_zero] at one; exact one.not_gt one_pos) v).symm

theorem w758815 {w : w793557 K} (E : v200799 w) (e : w340002 →+* ℂ) {T : Type} {v : T → Fin n → w340002}
    (int : ∀ t i, v t i ∈ v942309 E.e) (w050415 : ∀ (γ : v419327 K) t, ∃ t', γ.1 ∘ v t = v t')
    (fixed : ∀ γ : v419327 K, w963085 E.e 1 γ.1 → ∀ t i, γ.1 (v t i) = v t i) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) w340002) (B : Matrix (Fin n) (Fin m) w340002), (∀ l i, A l i ∈ K) ∧
      (∀ t, B *ᵥ A *ᵥ v t = v t ∧ ∀ l, (A *ᵥ v t) l ∈ v942309 E.e) ∧ ∀ c : Fin m → ℂ,
        (∀ t, c ⬝ᵥ e ∘ (A *ᵥ v t) ∈ (v942309 E.e).toSubring.map e) → ∀ l, c l ∈ (v942309 E.e).toSubring.map e := by
  have val {a : K} : a ∈ w461946 w ↔ (a : w340002) ∈ v942309 E.e := v790910.w248003.v570682 ⟨E.p, E.e, E.above⟩
  let N := Submodule.span (v942309 E.e) (Set.range v)
  let M : Submodule (w461946 w) (Fin n → w461946 w) :=
    { carrier := {u | (fun i => ((u i : K) : w340002)) ∈ N}
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a _ => N.smul_mem ⟨_, val.1 a.2⟩ }
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun _ _) M
  obtain ⟨f, hf⟩ := (Matrix.of fun i l => ((b l).1 i : K)).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing (w461946 w) K).1
      (b.linearIndependent.map' ((Algebra.linearMap _ K).compLeft _ ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
        fun x y q => Subtype.ext (funext fun i => Subtype.ext (congrFun q i)))))))
  replace hf := congrArg (fun g => (LinearMap.toMatrix' g).map (algebraMap K w340002)) hf
  simp only [LinearMap.toMatrix'_comp, ← toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id,
    Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hf
  set A := (LinearMap.toMatrix' f).map (algebraMap K w340002)
  set B := (Matrix.of fun i l => ((b l).1 i : K)).map (algebraMap K w340002)
  refine ⟨m, A, B, fun _ _ => Subtype.mem _, fun t => ?_, fun c h l => ?_⟩
  · have := w555237 (M := N) (fun γ q => fixed γ q t) fun γ =>
      (w050415 γ t).elim fun t' q => Submodule.subset_span ⟨t', q.symm⟩
    generalize v t = u at this
    induction this using Submodule.span_induction with
    | mem u q =>
      have all : N ≤ Submodule.pi Set.univ fun _ => LinearMap.range (Algebra.linearMap (v942309 E.e) w340002) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun t i _ => ⟨⟨_, int t i⟩, rfl⟩)
      let u' : M := ⟨fun i => ⟨⟨u i, q.2 i⟩, val.2 ((all q.1 i trivial).elim fun z (r : z.1 = u i) => r ▸ z.2 :)⟩, q.1⟩
      rw [show u = B *ᵥ fun l => ((b.repr u' l : K) : w340002) from funext fun i => by
        refine (congrArg (fun z => ((z.1 i : K) : w340002)) (b.sum_repr u')).symm.trans ?_
        generalize b.repr u' = c
        simp [B, mulVec, dotProduct, mul_comm],
        mulVec_mulVec _ A, hf, one_mulVec]
      exact ⟨rfl, fun l => val.1 (Subtype.mem _)⟩
    | zero => simp
    | add _ _ _ _ p q => exact ⟨by rw [mulVec_add, mulVec_add, p.1, q.1], fun l => by
        rw [mulVec_add]
        exact add_mem (p.2 l) (q.2 l)⟩
    | smul a _ _ p => exact ⟨by rw [mulVec_smul, mulVec_smul, p.1], fun l => by
        rw [mulVec_smul]
        exact mul_mem a.2 (p.2 l)⟩
  have all (u) (q : u ∈ N) : c ⬝ᵥ e ∘ (A *ᵥ u) ∈ (v942309 E.e).toSubring.map e := by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun t r => r ▸ h t
    | zero => simp [dotProduct]
    | add _ _ _ _ p q => simpa [mulVec_add, dotProduct, mul_add, Finset.sum_add_distrib, -Subring.mem_map] using add_mem p q
    | smul a u _ p =>
      rw [mulVec_smul, show e ∘ (a • A *ᵥ u) = e a • e ∘ (A *ᵥ u) from funext fun _ => map_mul e _ _, dotProduct_smul]
      exact mul_mem ⟨a, a.2, rfl⟩ p
  have := all (B *ᵥ Pi.single l 1) (mulVec_single_one B l ▸ (b l).2)
  rw [mulVec_mulVec, hf, one_mulVec] at this
  simpa [dotProduct, Pi.single_apply, apply_ite e, -Subring.mem_map] using this

end w595962
