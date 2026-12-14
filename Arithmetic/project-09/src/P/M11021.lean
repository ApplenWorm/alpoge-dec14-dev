module
public import P.M83298

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v131027.v155653
open Module w351061 Filter Matrix w439130.V.w564828.v786994

def w146596 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (f : Fin r → K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

theorem w063276 {K K' : Type} [Field K] [CharZero K] [Field K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (h : w693344 v f ≠ 0) : ((w146596 v f).map j).det ≠ 0 := by
  have e : ((w146596 v f).map j).det = j (w146596 v f).det := (RingHom.map_det j _).symm
  rw [e]
  exact (map_ne_zero j).2 h

theorem w934035 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (k : Fin r) :
    u (j (f k)) / j (f k) = (c ᵥ* (w146596 v f).map j) k := by
  simp only [hu, vecMul, dotProduct, Matrix.map_apply, w146596, Matrix.of_apply, map_div₀, Finset.sum_div,
    mul_div_assoc]

theorem w369093 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (h : Fin r → K') :
    w563317 (fun k => j (f k)) h u = c ⬝ᵥ ((w146596 v f).map j *ᵥ h) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  show ∑ k, h k * (u (j (f k)) / j (f k)) = ∑ k, h k * (c ᵥ* (w146596 v f).map j) k
  exact Finset.sum_congr rfl fun k _ => by rw [w934035 j v u c hu f k]

theorem w549300 {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (hM : M.det ≠ 0) (c d : Fin r → ℚ)
    (h : ∀ a, ∑ k, c k * M a k = ∑ k, M a k * d k) : c = d := by
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hM (funext fun a => ?_))
  have e : ∑ k, M a k * (c k - d k) = ∑ k, c k * M a k - ∑ k, M a k * d k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  show ∑ k, M a k * (c k - d k) = 0
  rw [e, h a, sub_self]

theorem w844463 {𝒮 : w192698} (X : w156643 𝒮) (S : Finset X.K) :
    ∃ Φ : Finset X.K, X.w302273 Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ := by
  classical
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have h := X.basis.1.transcendental i
    refine ⟨fun h0 => h (h0 ▸ isAlgebraic_zero), fun h1 => h ?_⟩
    rw [h1]
    simpa using isAlgebraic_algebraMap (R := X.κ) (A := X.K) (-1)
  let Φ := (S ∪ Finset.univ.biUnion fun i => ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K)).filter (· ≠ 0)
  refine ⟨Φ, ⟨fun f hf => (Finset.mem_filter.1 hf).2, fun i => ?_⟩,
    fun f hf h0 => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hf, h0⟩⟩
  have mem : ∀ y ∈ ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K), y ≠ 0 → y ∈ Φ := fun y hy h0 =>
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩), h0⟩
  obtain ⟨h0, h1⟩ := hT i
  refine ⟨mem _ (by simp) h0, mem _ (by simp) fun h => h1 (by linear_combination h), mem _ (by simp) fun h => h1 ?_⟩
  field_simp at h
  linear_combination h

end w439130.V.w564828.v131027.v155653

namespace w439130.V.w564828.v131027
open Module w351061 Filter Matrix w439130.V.w564828.v786994 w439130.V.w564828.v131027.v155653

theorem w648463 : w859125 := by
  intro values adjoin w799321 w215121 w609506 w464261 𝒮 X Φ r v μ hΦ w573381 ⟨θ, hθ, w968821⟩
  classical
  obtain ⟨-, -, -, w092921, -, w530215, -, w032659⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Fin r → X.K, w693344 v f₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := w968821.exists
    obtain ⟨f, -, -, hf, -⟩ := hi none
    exact ⟨f, hf⟩
  have hB₀ := w063276 X.ι v f₀ hf₀
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin r → 𝒮.𝔸.L, (w146596 v f₀).map X.ι *ᵥ c₀ = θ :=
    ⟨((w146596 v f₀).map X.ι)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB₀), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hθ (by rw [← hc₀, show c₀ = 0 from funext h, mulVec_zero])
  obtain ⟨X', j, g, hj, hg, hgen⟩ := adjoin 𝒮 X (Fin r) fun k => c₀ k / c₀ i₀
  have hg₁ : g i₀ = 1 := X'.ι.injective (by rw [hg, map_one, div_self hi₀])
  have w673175 : c₀ = c₀ i₀ • fun k => X'.ι (g k) := funext fun k => by
    show c₀ k = c₀ i₀ * X'.ι (g k)
    rw [hg]
    field_simp
  have w965426 : ∀ (f : Fin r → X.K) (h : Fin r → X'.K), (w146596 v f).map X.ι *ᵥ (fun k => X'.ι (h k)) =
      fun a => X'.ι (((w146596 v f).map j *ᵥ h) a) := by
    intro f h
    funext a
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hj]
  obtain ⟨W, hW, hsurj, hinv⟩ := w799321 𝒮 X X' j r v hj w573381.1
  have hA₀ := w063276 j v f₀ hf₀
  have w018716 : ∀ y : Fin r → X'.K, ∃ u ∈ W, ∀ k, u (j (f₀ k)) / j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, w960908⟩ := hsurj (y ᵥ* ((w146596 v f₀).map j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [w934035 j v u _ w960908, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ W, (∀ k, u (j (f₀ k)) / j (f₀ k) = 0 ∧ u (g k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨-, c, hc⟩ := (hW.mem_iff u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← w934035 j v u c hc]
      exact (h k).1)
    exact hgen u (fun x => by simp [hc, hc0]) fun k => (h k).2
  obtain ⟨w484899, cn, b, w640354, w621878, hb, w477261, w106091, w441061, w365541, w062432, w557112⟩ :=
    w215121 X'.K (Fin r) W (fun k => j (f₀ k)) g (hinv w573381) ⟨i₀, hg₁⟩ w018716 hsep
  have w225853 : ∀ u ∈ W, ∀ x ∈ X'.κ, u x = 0 := fun u hu => ((hW.mem_iff u).1 hu).1
  have w994756 : ∀ x, b x ∈ W := fun x => w477261 ▸ Submodule.subset_span ⟨x, rfl⟩
  let e := Fintype.equivFin ((Fin w484899 ⊕ Fin cn) ⊕ Unit)
  have w487726 : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = W := by
    rw [← w477261]
    exact congrArg _ (e.symm.surjective.range_comp b)
  have w921805 : X'.w026923 fun a => b (e.symm a) := ⟨fun a => w225853 _ (w994756 _), hb.comp _ e.symm.injective⟩
  obtain ⟨good, w926297⟩ : ∃ good : Finset (Fin r → Φ), ∀ F, F ∈ good ↔ w693344 v (fun k => (F k : X.K)) ≠ 0 :=
    ⟨Finset.univ.filter fun F => w693344 v (fun k => (F k : X.K)) ≠ 0, fun F => by simp⟩
  obtain ⟨w983202, w295084⟩ : ∃ w983202 : (Fin r → Φ) → Fin r → X'.K, ∀ F ∈ good,
      (w146596 v fun k => (F k : X.K)).map j *ᵥ w983202 F = (w146596 v f₀).map j *ᵥ g :=
    ⟨fun F => ((w146596 v fun k => (F k : X.K)).map j)⁻¹ *ᵥ ((w146596 v f₀).map j *ᵥ g), fun F hF => by
      dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (w063276 j v _ ((w926297 F).1 hF))),
        one_mulVec]⟩
  obtain ⟨𝒯, w228200⟩ : ∃ 𝒯 : Finset ((Fin r → X'.K) × (Fin r → X'.K)),
      ∀ p, p ∈ 𝒯 ↔ ∃ F ∈ good, ((fun k => j (F k : X.K)), w983202 F) = p := ⟨good.image _, fun p => Finset.mem_image⟩
  obtain ⟨Φ', w763155, hsub⟩ := w844463 X' (Φ.image j ∪ 𝒯.biUnion fun p =>
    Finset.univ.biUnion fun kl : Fin r × Fin r => {p.2 kl.1 / p.2 kl.2, 1 + p.2 kl.1 / p.2 kl.2})
  have w420520 : ∀ f ∈ Φ, j f ∈ Φ' := fun f hf =>
    hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero j).2 (hΦ.1 f hf))
  have w361832 : ∀ p ∈ 𝒯, (∀ x, w563317 p.1 p.2 (b x) = w563317 (fun k => j (f₀ k)) g (b x)) ∧ ∀ k l,
      (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ') ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ') := by
    intro p hp
    refine ⟨fun x => ?_, fun k l => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := (w228200 p).1 hp
      obtain ⟨-, c, hc⟩ := (hW.mem_iff (b x)).1 (w994756 x)
      exact (w369093 j v (b x) c hc _ (w983202 F)).trans
        ((congrArg (c ⬝ᵥ ·) (w295084 F hF)).trans (w369093 j v (b x) c hc f₀ g).symm)
    · have mem : ∀ y ∈ ({p.2 k / p.2 l, 1 + p.2 k / p.2 l} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (hsub y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (by simp), mem _ (by simp)⟩
  have w947525 : ∀ᶠ i in 𝒮.U, ∀ F ∈ good, (∀ a, 𝒮.𝔸.val i (θ a) = ∑ k,
      𝒮.𝔸.val i (((w146596 v fun k => (F k : X.K)).map X.ι) a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (w983202 F k))) ∧
      ((((w146596 v fun k => (F k : X.K)).map X.ι).map (𝒮.𝔸.val i)).det ≠ 0) := by
    refine (Filter.eventually_all_finset good).2 fun F hF => ?_
    have w826614 : θ = (w146596 v fun k => (F k : X.K)).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (w983202 F k)) :=
      calc θ = (w146596 v f₀).map X.ι *ᵥ c₀ := hc₀.symm
        _ = (w146596 v f₀).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (g k)) := congrArg _ w673175
        _ = _ := by rw [mulVec_smul, mulVec_smul, w965426, w965426, w295084 F hF]
    obtain ⟨B, hB⟩ : ∃ B, B = (w146596 v fun k => (F k : X.K)).map X.ι := ⟨_, rfl⟩
    rw [← hB] at w826614 ⊢
    have w842139 : B.det ≠ 0 := hB ▸ w063276 X.ι v _ ((w926297 F).1 hF)
    have w883577 : ∀ᶠ i in 𝒮.U, ∀ a, 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (w983202 F k))) =
        ∑ k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (w983202 F k))) :=
      Filter.eventually_all.2 fun a => (w530215 (Fin r) Finset.univ fun k => B a k * (c₀ i₀ * X'.ι (w983202 F k))).mono
        fun i h => h.1
    have w064262 : ∀ᶠ i in 𝒮.U, ∀ a k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (w983202 F k))) =
        𝒮.𝔸.val i (B a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (w983202 F k)) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun k => 𝒮.𝔸.val_mul _ _
    filter_upwards [w883577, w064262, w032659 (Fin r) B, w092921 _ w842139] with i hs hm hd hn
    refine ⟨fun a => ?_, by rwa [← hd]⟩
    rw [w826614]
    show 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (w983202 F k))) = _
    rw [hs a]
    exact Finset.sum_congr rfl fun k _ => hm a k
  have w000881 : ∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ' ∧ X'.w806907 i w (p.1 k) ∧
      w440787 w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (p.2 k))) ≤ bound 𝒮 μ i w := by
    filter_upwards [w968821, w947525] with i hi hl w
    obtain ⟨f, c, hfc, hf, w103763⟩ := hi w
    let F : Fin r → Φ := fun k => ⟨f k, (hfc k).1⟩
    have hF : F ∈ good := (w926297 F).2 hf
    have hcd := w549300 _ (hl F hF).2 c (fun k => 𝒮.𝔸.val i (c₀ i₀ * X'.ι (w983202 F k)))
      fun a => (w103763 a).symm.trans ((hl F hF).1 a)
    refine ⟨((fun k => j (f k)), w983202 F), (w228200 _).2 ⟨F, hF, rfl⟩, fun k => ⟨w420520 _ (hfc k).1, ?_, ?_⟩⟩
    · intro q hq hE
      show w440787 w (𝒮.𝔸.val i (X'.ι (j (f k)))) = 1
      rw [hj]
      exact (hfc k).2.1 q hq hE
    · show w440787 w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (w983202 F k))) ≤ _
      calc _ = w440787 w (c k) := by rw [hcd]
        _ ≤ _ := (hfc k).2.2
  have w169087 := w464261 𝒮 X' Φ' r w484899 cn _ (fun k => j (f₀ k)) g b (fun a => b (e.symm a)) (c₀ i₀) μ 𝒯 w763155
    ⟨fun a => w225853 _ (w994756 a), hb⟩ w921805 hi₀ (by rw [w477261, w487726]) (by rw [w477261]; exact hinv w573381) w441061 w365541 w062432
    w557112 w361832 w000881
  have w846333 := w609506 𝒮 X X' j Φ Φ' r _ v (fun a => b (e.symm a)) hΦ w763155 w420520 w573381.1 w921805 (by rw [w487726]; exact hW)
  refine ⟨X', Φ', w484899, fun a => b (.inl (.inl a)), by simpa using w640354, w763155, ⟨⟨fun a => w225853 _ (w994756 _),
    hb.comp _ (Sum.inl_injective.comp Sum.inl_injective)⟩, fun a a' => w106091 _ (Submodule.subset_span ⟨a, rfl⟩) _
      (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast (by simpa using w621878 : cn + 2 ≤ 2 * r)
  have key : 2 * min μ (r * μ) ≤ (cn + 2) * μ := by
    rcases le_total 0 μ with h | h
    · have := min_le_left μ (r * μ)
      nlinarith [Nat.cast_nonneg (α := ℝ) cn]
    · have := min_le_right μ (r * μ)
      nlinarith
  unfold w156643.w481695 at w846333 ⊢
  linarith

end w439130.V.w564828.v131027
