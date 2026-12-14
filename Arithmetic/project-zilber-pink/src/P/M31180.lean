import P.M17183
import P.M58126
import P.M53612

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.A
open Matrix Finset Filter Topology w581521.w851932 w581521.L Polynomial Complex
open w380013 (w871026 w036862)
open w380013.H (w025910 w770129)
open w692049 (w793557 Eqv)

variable {n : ℕ} {U : w508236 n}
theorem w210872 (σ : w509195) {v : w295602 n ℂ} (h : v ∈ v015092 U) : σ ∘ v ∈ v015092 U := w101330.2 fun φ => w101330.1 h (φ ∘ₗ (w626589 σ).toLinearMap)
theorem w318149 {x : w295602 n ℝ} : v337716 x ∈ v015092 U ↔ x ∈ w398963 U := ⟨fun h => w990276.2 fun φ => w101330.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
  fun h => w101330.2 fun φ => w990276.1 h (φ ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)⟩
theorem w121806 {W : w943200 n ℂ} (h : ∀ a ∈ U, w161593 ℂ a ∈ W) : v015092 U ≤ W := Submodule.span_le.2 (Set.forall_mem_image.2 h)
theorem w041353 {δ : w427199 n ℚ} {b : ℂ} : b ∈ w025910 δ ↔ b ∈ w022064 δ := w380013.H.w509458.trans (mem_rootSet_of_ne (w380013.H.w251442 δ)).symm
theorem rel {ι : Type} [Fintype ι] {δ : w427199 n ℚ} {k : Top.w559729} {wt : ℂ → ℤ} {q : ℕ} {w : w793557 q} {Q : ℚ[X]} {u : ℕ → w427199 n ℤ}
    (hr : ∀ b ∈ w022064 δ, b ∈ k ∧ ‖b‖ = 1) (f : v050344 k w.σ) (w074350 : ¬ q ∣ 3) (h3 : w217210 3 (u 3) 1)
    (h1 : ∀ b ∈ w022064 δ, ‖aeval b Q‖ = 1 ∧ w.ν (aeval b Q) = w.ν q ^ wt b)
    (h2 : ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ Q) (w692049.w277309 (u M))) (b : ι → ℂ) (hb : ∀ i, b i ∈ w022064 δ) (m : ι → ℤ) :
    ((∀ σ : w509195, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
      ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : w509195, ∑ i, m i * wt (σ (b i)) = 0 := by
  classical
  have q0 := w.ν.pos (Nat.cast_ne_zero.2 w.hp.1.ne_zero : (q : ℂ) ≠ 0)
  have e : ∀ σ : w509195, σ (∏ i, aeval (b i) Q ^ m i) = ∏ i, aeval (σ (b i)) Q ^ m i := fun σ => by simp only [map_prod, map_zpow₀, w468006]
  have v : ∀ σ : w509195, w.ν (σ (∏ i, aeval (b i) Q ^ m i)) = w.ν q ^ ∑ i, m i * wt (σ (b i)) := fun σ => by
    rw [e]
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i S a ih => rw [prod_insert a, sum_insert a, map_mul, ih, zpow_add₀ q0.ne', map_zpow₀, (h1 _ (v482624 σ (hb i))).2,
        ← _root_.zpow_mul, mul_comm (m i)]
  have y := w725338 (wt := 0) (u := fun _ => u) (fun b m => ⟨(hr b m).1, (hr b m).2, rfl⟩) (fun _ _ => h3) w w074350 f (fun b m => (h1 b m).1) h2
  refine ⟨fun h => w595371 (mem_algebraicClosure_iff.1 (prod_mem fun i _ => zpow_mem (IntermediateField.adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 ⟨_, mem_rootSet.1 (hb i)⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _
      (aeval_mem_adjoin_singleton ℚ _))) _)) (fun r p => ?_) (fun σ => by simp [e, fun i => (h1 _ (v482624 σ (hb i))).1, -map_prod])
    fun z => w903799 (v176317 z) (z.ν.nonneg _) fun i => w386347 (v176317 z) ((y 3 z fun x => w074350 x.symm.dvd).2 _ (hb i)).2 _, fun t t0 h σ =>
      (zpow_eq_one_iff_right₀ q0.le (v176317 w).ne).1 ((v σ).symm.trans (w319515 t0.ne' (by rw [← map_pow, h, map_one])))⟩
  rcases eq_or_ne r q with rfl | x
  · exact ⟨w, fun σ => by rw [v, h, zpow_zero]⟩
  · exact (w578716 p).imp fun z _ σ => by rw [e]; simp [map_prod, fun i => ((y r z x).2 _ (v482624 σ (hb i))).1]

variable {D : w063846} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ} {δ : w427199 D.n ℚ}
theorem w973730 {U : w508236 D.n} (h : x ∈ D.X) (m : x ∈ w398963 U) (a : U ≤ D.w481399 U) : ∃ 𝔱, w871026 D 𝔱 x ∧ U ≤ 𝔱 := by
  obtain ⟨M, ⟨l, c⟩, z⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W : w508236 D.n | U ≤ W ∧ W ≤ D.w481399 W} ⟨U, le_rfl, a⟩
  refine ⟨M, ⟨⟨h, fun a p b q => w860166.1 (c q) a p ▸ zero_mem _, w156905.2 l m⟩, fun b => ⟨fun p => w860166.1 (c p), fun p =>
    (le_sup_left.eq_of_not_lt (z (M ⊔ ℚ ∙ b) ⟨l.trans le_sup_left, fun s hs => w860166.2 fun t ht => ?_⟩)).ge
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))⟩⟩, l⟩
  obtain ⟨s, hs', _, r, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨t, ht', _, r', rfl⟩ := Submodule.mem_sup.1 ht
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 r
  obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 r'
  simp [w512220, w758509, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, w567354, w605519 b s, p s hs', p t ht',
    w860166.1 (c hs') t ht']
theorem w125672 (mt : w871026 D 𝔱 x) : v015092 (D.v804134 x) = .span ℂ (Set.range fun σ : w509195 => σ ∘ (I • v337716 x)) := by
  have c : ∀ U, x ∈ w398963 U → Submodule.span ℂ (Set.range fun σ : w509195 => σ ∘ (I • v337716 x)) ≤ v015092 U := fun U h =>
    Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => w210872 σ (Submodule.smul_mem _ _ (w318149.2 h)))
  refine le_antisymm (w121806 fun a h => (sInf_le (s := {U | D.Sub U ∧ x ∈ w398963 U})
    (a := 𝔱 ⊓ ((Submodule.span ℂ (Set.range fun σ : w509195 => σ ∘ (I • v337716 x))).restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _))
    ⟨fun a p b q => (mt.2 b).1 q.1 a p.1 ▸ zero_mem _, w318149.1 ((Submodule.smul_mem_iff _ I_ne_zero).1 (v467982
      (V := .span ℂ (Set.range fun σ : w509195 => σ ∘ (I • v337716 x))) (fun σ v h => ?_)
      (fun m h => ?_) (Submodule.subset_span ⟨1, rfl⟩)))⟩ h).2) (c _ (w958473 mt.1.1).2.2)
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨τ, rfl⟩ := h; exact Submodule.subset_span ⟨σ * τ, rfl⟩
    | zero => exact (_root_.funext fun _ => map_zero σ : σ ∘ (0 : w295602 D.n ℂ) = 0).symm ▸ zero_mem _
    | add a b _ _ p q => exact (_root_.funext fun _ => map_add σ _ _ : σ ∘ (a + b) = σ ∘ a + σ ∘ b) ▸ add_mem p q
    | smul c a _ p => exact (_root_.funext fun _ => map_mul σ _ _ : σ ∘ (c • a) = σ c • σ ∘ a) ▸ Submodule.smul_mem _ _ p
  · rw [show (Int.cast ∘ m : w295602 D.n ℂ) = v337716 (w729349 (w684624 m)) from _root_.funext fun i => by simp [v337716, w729349, w684624]] at h ⊢
    exact w318149.2 (w663332 ⟨w619814.1 (w318149.1 (c _ mt.1.2.2 h)), h⟩)
theorem tor (mt : w871026 D 𝔱 x) (sp : v405171 D 𝔱 δ) : ∃ (ω : ℂ → w295602 D.n ℂ →ₗ[ℂ] ℂ) (wt : ℂ → ℤ), ∀ b ∈ w025910 δ, (∀ t ∈ v015092 𝔱, ∀ v,
    w770129 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : w509195, ω b (σ.symm ∘ (I • v337716 x)) = wt (σ b) := by
  have : ∀ b ∈ w025910 δ, ∃ ω : w295602 D.n ℂ →ₗ[ℂ] ℂ, ∀ t ∈ v015092 𝔱, ∀ v, w770129 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω t • v := fun b m => by
    obtain ⟨z, z0, e⟩ := w380013.H.w583687 m
    obtain ⟨φ, p⟩ := Module.Projective.exists_dual_eq_one ℂ z0
    refine ⟨φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ w447472 D.L ℂ, fun t h v w => w121806 (W := LinearMap.eqLocus
      (toLin'.toLinearMap.flip v ∘ₗ w447472 D.L ℂ) ((φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ w447472 D.L ℂ).smulRight v)) (fun a h => ?_) h⟩
    obtain ⟨c, k⟩ := (w380013.H.v094498 sp.2.2.1 sp.1.2.2 sp.2.2.2).2 (ad D.L ℚ a + 1) (by
      rw [add_mul, mul_add, sp.1.1.1, sp.1.2.2 a h, one_mul, mul_one]) (fun s p => by
        rw [add_mulVec, (mt.2 s).1 p a h, zero_add, one_mulVec]) b m
    simp only [map_add, map_one, add_mulVec, one_mulVec, ← eq_sub_iff_add_eq, show w770129 ℂ (ad D.L ℚ a) = ad D.L ℂ (w161593 ℂ a) from
      v620471 (algebraMap ℚ ℂ) a] at k
    change ad D.L ℂ (w161593 ℂ a) *ᵥ v = φ (ad D.L ℂ (w161593 ℂ a) *ᵥ z) • v
    rw [k v w, k z e, map_sub, map_smul, p, smul_eq_mul, mul_one, sub_smul, one_smul]
  choose! ω h using this
  have μ : I • v337716 x ∈ v015092 𝔱 := Submodule.smul_mem _ _ (w318149.2 mt.1.2.2)
  have : ∀ b ∈ w025910 δ, ∃ w : ℤ, ω b (I • v337716 x) = w := fun b m => by
    obtain ⟨z, z0, e⟩ := w380013.H.w583687 m
    have c := congrArg (· *ᵥ z) (show ad D.L ℂ (I • v337716 x) ^ 3 = ad D.L ℂ (I • v337716 x) by
      rw [w758509, _root_.smul_pow, w178239 (v286093.w409743 mt.1.1), I_pow_three, neg_smul_neg])
    simp only [pow_three, ← mulVec_mulVec, h b m _ μ z e, mulVec_smul, smul_smul] at c
    replace c := smul_left_injective ℂ z0 c
    generalize ω b _ = s at c
    rcases mul_eq_zero.1 (show s * ((s - 1) * (s + 1)) = 0 by linear_combination c) with h | h
    · exact ⟨0, by simp [h]⟩
    exact (mul_eq_zero.1 h).elim (fun h => ⟨1, by simp [sub_eq_zero.1 h]⟩) fun h => ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
  choose! wt hw using this
  refine ⟨ω, wt, fun b m => ⟨h b m, fun σ => ?_⟩⟩
  obtain ⟨z, z0, e⟩ := w380013.H.w583687 m
  have m' := w041353.2 (v482624 σ (w041353.1 m))
  have := congrArg (σ.symm.toRingHom ∘ ·) (h _ m' _ μ (σ ∘ z) (((congrArg (· *ᵥ _) (Matrix.ext fun _ _ =>
    (map_ratCast σ _).symm)).trans (w026722 σ.toRingHom _ z).symm).trans (e ▸ _root_.funext fun _ => map_mul σ _ _)))
  simp only [w026722, v620471, hw _ m', show σ.symm.toRingHom ∘ σ ∘ z = z from _root_.funext fun _ => σ.symm_apply_apply _] at this
  exact smul_left_injective ℂ z0 ((h b m _ (w210872 σ.symm μ) z e).symm.trans (this.trans (_root_.funext fun i => by simp)))

theorem v844889 {l : ℕ} [Fact l.Prime] {F : Type} [NormedField F] (J : ℚ_[l] →+* F) (h : ∀ a, ‖J a‖ = ‖a‖)
    (w173738 : IsNonarchimedean (norm : F → ℝ)) : IsUltrametricDist F ∧ Continuous J :=
  ⟨IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm w173738, (AddMonoidHomClass.isometry_of_norm J h).continuous⟩
section
variable {ω : ℂ → w295602 D.n ℂ →ₗ[ℂ] ℂ} {wt : ℂ → ℤ} (mt : w871026 D 𝔱 x) (hω : ∀ b ∈ w025910 δ, (∀ t ∈ v015092 𝔱, ∀ v,
  w770129 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : w509195, ω b (σ.symm ∘ (I • v337716 x)) = wt (σ b))
include mt hω
theorem v233583 {l : ℕ} [Fact l.Prime] (w553964 : w938007) (P : v921748 l) {F : Type} [NormedField F] [CharZero F] (e : ℂ →+* F)
    (w175595 : Continuous (e.comp P.j)) (Q : ℕ → ℚ[X]) (g : w427199 D.n ℚ_[l]) (y : w295602 D.n ℚ_[l]) (i : ∀ s, w036862 D 𝔱 (aeval δ (Q s)))
    (h : w435135 g (ad D.L _ y)) (t : Tendsto (fun s => (aeval δ (Q s)).map (Rat.castHom ℚ_[l])) atTop (𝓝 g)) : P.j ∘ y ∈ v015092 𝔱 ∧
      ∀ b ∈ w025910 δ, ∃ t, Tendsto (fun s => e (aeval b (Q s))) atTop (𝓝 t) ∧ w046264 l t (e (ω b (P.j ∘ y))) := by
  have w223984 : P.j ∘ y ∈ v015092 𝔱 := w346008 _ (w395428.2 fun φ => (mt.2 _).2 fun a m => _root_.funext fun c => by
    have f : g *ᵥ w161593 ℚ_[l] a = w161593 _ a := tendsto_nhds_unique
      (((continuous_id.matrix_mulVec (continuous_const (y := w161593 ℚ_[l] a))).tendsto g).comp t) (tendsto_const_nhds.congr fun s =>
        (congrArg (w161593 ℚ_[l]) ((i s).2.2 a m)).symm.trans (w026722 (Rat.castHom ℚ_[l]) (aeval δ (Q s)) a))
    have := congrArg φ (congrFun ((w605519 (w161593 ℚ_[l] a) y).trans (neg_eq_zero.2 ((v201174 w553964 P h).v407508 f))) c)
    rw [← show (ad D.L ℚ a).map (Rat.castHom ℚ_[l]) = ad D.L _ (w161593 ℚ_[l] a) from v620471 _ a] at this
    simpa [mulVec, dotProduct, ← Rat.smul_def] using this)
  refine ⟨w223984, fun b m => ?_⟩
  obtain ⟨z, z0, w⟩ := w380013.H.w583687 m
  obtain ⟨c, zc⟩ := Function.ne_iff.1 z0
  replace zc := (_root_.map_ne_zero e).2 zc
  have e1 : ∀ A : w427199 D.n ℚ, (A.map (Rat.castHom ℚ_[l])).map (e.comp P.j) *ᵥ (e ∘ z) = e ∘ (w770129 ℂ A *ᵥ z) := fun A => by
    rw [w026722]
    exact congrArg (· *ᵥ (e ∘ z)) (Matrix.ext fun a b => (map_ratCast (e.comp P.j) (A a b)).trans (map_ratCast e (A a b)).symm)
  have t' : ∀ c, Tendsto (fun s => e (aeval b (Q s)) * e (z c)) atTop (𝓝 ((g.map (e.comp P.j) *ᵥ (e ∘ z)) c)) := fun c =>
    (tendsto_pi_nhds.1 ((((continuous_id.matrix_map w175595).matrix_mulVec (continuous_const (y := e ∘ z))).tendsto g).comp t) c).congr
      fun s => (congrFun (e1 (aeval δ (Q s))) c).trans (by rw [w380013.H.w087108 w]; exact map_mul e _ _)
  have t1 := ((t' c).div_const (e (z c))).congr fun s => mul_div_cancel_right₀ _ zc
  refine ⟨_, t1, w485212 (π := of fun i _ => e (z i)) ((v201174 w553964 P h).map w175595) (fun p => zc (congrFun (congrFun p c) c))
    (Matrix.ext fun i _ => tendsto_nhds_unique (t' i) (t1.mul_const _)) (Matrix.ext fun i _ => ?_)⟩
  show ((ad D.L _ y).map (e.comp P.j) *ᵥ (e ∘ z)) i = _
  rw [RingHom.coe_comp, ← Matrix.map_map, ← w026722, v620471, (hω b m).1 _ w223984 z w]
  exact map_mul e _ _
theorem w181772 (sp : v405171 D 𝔱 δ) {y : w295602 D.n ℂ} (w223984 : y ∈ v015092 𝔱) (r : ∀ c : w025910 δ → ℤ, (∀ σ : w509195, ∑ b, c b * wt (σ b) = 0) →
    ∑ b, c b * ω b y = 0) : y ∈ v015092 (D.v804134 x) := by
  classical
  have le : D.v804134 x ≤ 𝔱 := sInf_le mt.1.2
  let Ω : w295602 D.n ℂ →ₗ[ℂ] w025910 δ → ℂ := LinearMap.pi fun b => ω b
  obtain ⟨y', m', z⟩ : Ω y ∈ (v015092 (D.v804134 x)).map Ω := by
    by_contra z
    obtain ⟨φ, p, p'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem z inferInstance
    obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ (w025910 δ)).surjective φ
    refine p ((dotProduct_comm _ _).trans (v467982 (V := ⨅ σ : w509195, LinearMap.ker (dotProductEquiv ℂ _ fun b : w025910 δ => (wt (σ b) : ℂ)))
      (W := LinearMap.ker (dotProductEquiv ℂ _ (Ω y))) (fun τ v h => (Submodule.mem_iInf _).2 fun σ => by
        simpa [dotProduct] using congrArg τ ((Submodule.mem_iInf _).1 h σ)) (fun c h => ?_)
      ((Submodule.mem_iInf _).2 fun σ => (dotProduct_comm _ _).trans ((congrArg (c ⬝ᵥ ·) (_root_.funext fun b =>
        ((hω b b.2).2 σ).symm)).trans (p'.le ⟨_, ⟨_, (w125672 mt).ge (Submodule.subset_span ⟨σ.symm, rfl⟩), rfl⟩, rfl⟩)))))
    simpa [dotProduct, mul_comm, Ω] using r c fun σ => Int.cast_injective (α := ℂ) (by
      simpa [dotProduct, mul_comm] using (Submodule.mem_iInf _).1 h σ)
  obtain rfl : y' = y := w304938 (v286093.w409743 mt.1.1) (toLin'.injective (LinearMap.ext ((w380013.H.w084669 sp.2.2.1).ext fun b m v w =>
    ((hω b m).1 _ (Submodule.span_mono (Set.image_mono le) m') v w).trans ((congrArg (· • v) (congrFun z ⟨b, m⟩)).trans
      ((hω b m).1 _ w223984 v w).symm))))
  exact m'
theorem w692204 (sp : v405171 D 𝔱 δ) {w : w295602 D.n ℂ} {χ : w295602 D.n ℂ →ₗ[ℂ] ℂ} (hw : w ≠ 0 ∧ ∀ z ∈ v015092 (D.v804134 x), Lie.w059037 D.L ℂ z w = χ z • w) :
    ∃ b ∈ w025910 δ, ∀ z ∈ v015092 (D.v804134 x), χ z = ω b z := by
  have le : D.v804134 x ≤ 𝔱 := sInf_le mt.1.2
  have K := w380013.H.w084669 sp.2.2.1
  obtain ⟨b, w841755, p⟩ := exists_ne_zero_of_sum_ne_zero ((sum_mulVec _ _ _).symm.trans_ne (by rw [K.v122109, one_mulVec]; exact hw.1))
  refine ⟨b, w841755, fun z a => smul_left_injective ℂ p ?_⟩
  have a' := Submodule.span_mono (Set.image_mono le) a
  have c : ad D.L ℂ z * w770129 ℂ δ = w770129 ℂ δ * ad D.L ℂ z := toLin'.injective (LinearMap.ext <| K.ext fun c m v w => by
    simp only [toLin'_apply, ← mulVec_mulVec, w, mulVec_smul, (hω c m).1 z a' v w, smul_comm c])
  simp only [← mulVec_smul, ← hw.2 z a, Lie.w059037]
  rw [mulVec_smul, ← (hω b w841755).1 z a' _ (K.w648953 b _), mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ _) (w982358 c _).symm
end

theorem w422961 (w553964 : w938007) (pl : w435401) (w748634 : w234091.w276988) (w127399 : w969626) (sep : w973852) (w109143 : w851079) (fin : w383877) (S : w911996) (ord : w453838 S) : w065527 S :=
    fun D x k l _ P w660186 w996693 cm => by
  classical
  have w085426 : D.v804134 x ≤ D.w481399 (D.v804134 x) := fun a p => w860166.2 fun b q => cm.2.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
  obtain ⟨𝔱, mt, le⟩ := w973730 cm.1 (w958473 cm.1).2.2 w085426
  obtain ⟨k₁, _, ord⟩ := ord D w996693
  obtain ⟨δ, sp, w455305, -⟩ := sep D 𝔱 x mt
  obtain ⟨N, w314287, ord⟩ := ord 𝔱 x δ mt sp
  obtain ⟨ω, wt, hω⟩ := tor mt sp
  obtain ⟨E₀, _, w012955, dp⟩ := deep w553964 P w748634 fin w660186
  have := (w937951 δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := w022064 δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨E, _, w702372, l1⟩ : ∃ E : Top.w559729, FiniteDimensional ℚ E ∧ E₀ ≤ E ∧ k₁ ⊔ IntermediateField.adjoin ℚ (w022064 δ) ≤ E :=
    ⟨E₀ ⊔ _, inferInstance, le_sup_left, le_sup_right⟩
  rw [← w814196 w553964 P (w012955.trans w702372), w840135, w476996, inf_eq_left.2 w085426]
  have nm : ∀ ψ, w036862 D 𝔱 ψ → ∀ b ∈ w022064 ψ, ‖b‖ = 1 := fun ψ h => (w109143 D x mt.1.1 ψ h.1.1 h.2.1 (w934931 (W := LinearMap.eqLocus
    (w343542 ψ).mulVecLin LinearMap.id).2 (fun a m => (w506176 ψ a).trans (congrArg w729349 (h.2.2 a m))) mt.1.2.2)).2.2.1
  have H : ∀ q (w : w793557 q) u, ¬ q ∣ 3 * N * l → One w E → (S.C D).w180751 w.σ x x u → ∃ Q : ℚ[X], w036862 D 𝔱 (aeval δ Q) ∧
      (∀ s, ∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (w692049.w277309 (u (l ^ s)))) ∧ ∀ (ι : Type) [Fintype ι] (b : ι → ℂ),
        (∀ i, b i ∈ w022064 δ) → ∀ m : ι → ℤ, ((∀ σ : w509195, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
          ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : w509195, ∑ i, m i * wt (σ (b i)) = 0 := fun q w u nd o m => by
    obtain ⟨ψ, i, e, s⟩ := ord q w u (fun z => nd ((z.mul_left 3).mul_right l)) (o.mono l1) m
    obtain ⟨Q, rfl⟩ := w455305 ψ i
    have c := (w.hp.1.coprime_iff_not_dvd.2 fun z => nd (z.mul_left _)).symm
    refine ⟨Q, i, fun s => ⟨q, c, e _ (w265582 s) (c.pow_left s)⟩, fun ι _ => rel (fun b m => ⟨l1 (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m⟩) o.v062926 (fun z => nd ((z.mul_right N).mul_right l))
      ((S.C D).wf _ _ _ _ m).2.2.1 (fun b m => ?_) e⟩
    obtain ⟨z, z0, h⟩ := w380013.H.w583687 (w041353.2 m)
    exact ⟨nm _ i _ (mem_rootSet.2 ⟨w380013.H.w251442 _, (smul_eq_zero.1 ((w380013.H.w087108 (w380013.H.w087108 h Q) _).symm.trans (by
      rw [minpoly.aeval, map_zero, zero_mulVec]))).resolve_right z0⟩), s z _ _ z0 (((hω b (w041353.2 m)).1 _ (Submodule.smul_mem _ _
        (w318149.2 mt.1.2.2)) z h).trans (congrArg (· • z) ((hω b (w041353.2 m)).2 1))) (w380013.H.w087108 h Q)⟩
  obtain ⟨F, _, e, _, w175595, n1⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), IsUltrametricDist F ∧ Continuous (e.comp P.j) ∧
      ‖(l : F)‖ < 1 := by
    obtain ⟨v, w573381⟩ := (pl l).2 P (.refl ℂ)
    have := @v844889 l _ ℂ v.ν.toNormedField P.j w573381 v.w173738
    exact ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, this.1, this.2, v176317 v⟩
  have := charZero_of_injective_ringHom e.injective
  have key := v233583 mt hω w553964 P e w175595
  have h1 : v750528 (S.C D) E x P ≤ v015092 (D.v804134 x) := w087556.2 fun σ g y f ⟨⟨u, m, t⟩, h⟩ => by
    have : ∀ s, ∃ Q : ℚ[X], w036862 D 𝔱 (aeval δ Q) ∧ (∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (w692049.w277309 (u (l ^ s)))) ∧
        ∀ c : w025910 δ → ℤ, (∀ σ : w509195, ∑ b, c b * wt (σ b) = 0) → ∏ b, aeval b.1 Q ^ c b = 1 := fun s => by
      obtain ⟨E', _, hE⟩ := (fin D _ k x w660186 _ (w265582 (l := l) s)).2
      obtain ⟨q, w, nd, o, a⟩ := w127399 E (E ⊔ E') σ (3 * N * l) inferInstance le_sup_left f (mul_pos (by omega) (w265582 1 |>.trans_eq (pow_one l)))
      have f' : v050344 (E ⊔ E') (σ⁻¹ * w.σ) := fun b m => σ.symm_apply_eq.2 (a b m)
      obtain ⟨u₁, m₁⟩ := (w748634 D _ k x w660186).2.1 _ fun b m => f' b (le_sup_left (b := E') (w702372 (w012955 m)))
      obtain ⟨Q, i, v, r⟩ := H q w (fun N => u N * u₁ N) nd o
        ((congrArg ((S.C D).w180751 · x x _) (mul_inv_cancel_left σ w.σ)).mp ((S.C D).mul _ _ _ _ _ _ _ m₁ m))
      exact ⟨Q, i, (v s).imp fun _ v => ⟨v.1, w554892 dvd_rfl (w191849.1 (by
        rw [map_mul, w191849.2 (hE _ _ (fun b m => f' b (le_sup_right (a := E) m)) m₁), map_one, mul_one])) v.2⟩,
        fun c => (r _ _ (fun b : w025910 δ => w041353.1 b.2) c).1⟩
    choose Q i v r using this
    obtain ⟨w223984, p⟩ := key Q g y i h (t.v048702 v)
    choose τ p1 p2 using fun b : w025910 δ => p b b.2
    refine w181772 mt hω sp w223984 fun c h => e.injective ?_
    have a := w101086 n1 p2 c
    have t0 : ∀ b, τ b ≠ 0 := fun b z => one_ne_zero (tendsto_nhds_unique ((p2 b).v122109 n1) (by
      simp only [z, zero_pow (w265582 _).ne']; exact tendsto_const_nhds))
    rw [tendsto_nhds_unique (tendsto_finset_prod univ fun b _ => (p1 b).zpow₀ (c b) (.inl (t0 b))) (tendsto_const_nhds.congr fun s => by
      simpa only [map_prod, map_zpow₀, map_one] using congrArg e (r s c h).symm)] at a
    simpa using tendsto_nhds_unique a w161521
  refine ⟨h1, fun s m w χ hw h => ?_⟩
  choose b w841755 hb using fun i => w692204 mt hω sp (hw i)
  obtain ⟨q, v, nd, o, -⟩ := w127399 E E 1 (3 * N * l) ‹_› le_rfl (fun _ _ => rfl) (mul_pos (by omega) (w265582 1 |>.trans_eq (pow_one l)))
  obtain ⟨g, y, ⟨u, mu, t⟩, lo⟩ := dp _ (o.mono w702372).v062926
  obtain ⟨Q, i, ev, r⟩ := H q v u nd o mu
  have w253539 := w087556.1 (le_refl (v750528 (S.C D) E x P)) _ g y o.v062926 ⟨⟨u, mu, t⟩, lo⟩
  choose τ p1 p2 using fun i' => (key (fun _ => Q) g y (fun _ => i) lo (t.v048702 ev)).2 _ (w841755 i')
  have a := w101086 n1 p2 m
  rw [show ∑ i, m i * e (ω (b i) (P.j ∘ y)) = 0 by
    simpa [fun i => hb i _ (h1 w253539)] using congrArg e (h _ ⟨h1 w253539, Submodule.mem_sup_left w253539⟩)] at a
  obtain ⟨c, c0, a⟩ := a.fin n1
  have := (r _ b (fun i => w041353.1 (w841755 i)) m).2 c c0 (e.injective (by
    simpa only [map_pow, map_prod, map_zpow₀, map_one, fun i => tendsto_nhds_unique tendsto_const_nhds (p1 i)] using a))
  intro z w646542
  simp only [fun i => hb i z w646542]
  simpa using ((w125672 mt).le.trans (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => by
    simpa [← fun i => (hω _ (w841755 i)).2 σ.symm] using congrArg (Int.cast : ℤ → ℂ) (this σ.symm))) :
      _ ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω (b i))) w646542

end w581521.w260135.A
