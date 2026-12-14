import Mathlib
import P.M84265
import P.M01882
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w804539.v063066 {E d d' : Type} {D : Set E} {a : E → d → ℂ} (h : w804539 D a) {φ : d' → d}
    (hφ : Function.Injective φ) : w804539 D fun w k => a w (φ k) := fun P hP =>
  MvPolynomial.rename_injective φ hφ (by
    rw [map_zero]
    exact h _ fun w hw => by rw [MvPolynomial.eval_rename]; exact hP w hw)

theorem w073487.w112018 {E d d' : Type} {D : Set E} {a : E → d → ℂ} {f : E → ℂ} {φ : d' → d}
    (hφ : Function.Injective φ) (h : w073487 D (fun w k => a w (φ k)) f) : w073487 D a f := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.map (MvPolynomial.rename φ).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective φ hφ)).2 hP, fun w hw => ?_⟩
  have := h0 w hw
  unfold w634623 at this ⊢
  rw [Polynomial.map_map]
  convert this using 3
  ext <;> simp

theorem w831759 : w468407 := by
  intro w441847 w367541 w345179 w381377 w660457 w066881 w894543 w605206 w679501 w276143 g M 𝒯 hL c₀ v1 w573381 h0
  obtain ⟨L₁, W, w831488, hW, w557112, w451795⟩ := w381377 g (fun i => ((c₀ i : ℕ) : ℚ) / M) v1 w573381 h0
  obtain ⟨M₀, w646646, w378092⟩ := w441847 g
  have hk : 0 < M₀ * L₁ := Nat.mul_pos w646646 w831488
  obtain ⟨w942810, hL'⟩ := w378092 (M * (M₀ * L₁)) (Nat.mul_pos hL.1 hk) ⟨M * L₁, by ring⟩
  let up : w529675 g M → w529675 g (M * (M₀ * L₁)) := fun c i => ⟨c i * (M₀ * L₁), Nat.mul_lt_mul_of_pos_right (c i).2 hk⟩
  have w974735 : ∀ τ c, w814753 (M * (M₀ * L₁)) τ (up c) = w814753 M τ c := fun τ c => by
    unfold w814753
    congr 1
    funext i
    have : ((M₀ * L₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [up]
    rw [Nat.cast_mul, Nat.cast_mul M, mul_div_mul_right _ _ this]
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL'
  obtain ⟨T, hT, hχ⟩ := hB.w344779 _ w573381
  obtain ⟨U, hU⟩ := w066881 g _ w942810 hL' (up c₀) T hT
  obtain ⟨f, hf⟩ := w894543 g M 𝒯 hL c₀ v1 w573381 h0
  obtain ⟨𝓜, hM, w245098, hinv⟩ := w605206 g _ w942810 hL' (up c₀) T hT U hU fun p => up (f p)
  obtain ⟨n, hn, hw⟩ := w660457 g _ w942810 hL'
  obtain ⟨hΓ, w976298, hx⟩ := hU
  have hxr : ∀ v p, U.x v (some (up (f p))) = v455516 M c₀ (sym v) (f p) := fun v p => by
    rw [hx]
    simp only [w598970, Option.elim, v455516, w974735]
  have hmem : ∀ v ∈ U.Ω, v ∈ w624951 g ∧ w814753 M (sym v) c₀ ≠ 0 := fun v h => by
    rw [w976298] at h
    exact ⟨h.1, w974735 _ _ ▸ h.2.1⟩
  have hv1 : v1 ∈ U.Ω := by
    rw [w976298]
    exact ⟨w573381, by rw [w974735]; exact h0, hχ⟩
  simp only [w974735] at hinv
  obtain ⟨X, G, hF⟩ := w679501 g _ U _ 𝓜 hM v1 hv1 (fun v => (w814753 M (sym v) c₀)⁻¹ • W v)
    (fun v => (w814753 M (sym v) c₀)⁻¹ ^ (2 * n)) n hn (fun i j => 𝓜.mul_mem hinv (w245098 _ (hW i j)))
    (𝓜.pow_mem hinv _) (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) w557112)
    (pow_ne_zero _ (inv_ne_zero h0)) (fun γ hγ => by
      have hγ' : γ ∈ w006465 g (M * (M₀ * L₁)) := hΓ ▸ hγ
      have hd : ((2 * L₁ : ℕ) : ℤ) ∣ ((2 * (M * (M₀ * L₁)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 ⟨M * M₀, by ring⟩
      obtain ⟨ε, hε, hl⟩ := w451795 γ ((hB.w602365 γ hγ').imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h i j))
      refine ⟨ε, hε, fun v w573381 => ?_⟩
      obtain ⟨h1, h2⟩ := hmem v w573381
      have h3 := (hmem _ (U.w050415 γ hγ v w573381).1).2
      have h4 : w814753 M (sym v) c₀ • W (w177209 γ v) =
        (ε * w814753 M (sym (w177209 γ v)) c₀) • (den γ.1 (sym v) * W v) := hl v h1
      constructor
      · rw [show W (w177209 γ v) = (w814753 M (sym v) c₀)⁻¹ • w814753 M (sym v) c₀ • W (w177209 γ v) from
          (inv_smul_smul₀ h2 _).symm, h4, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      · have h5 := hw γ hγ' _ h1 (up c₀)
        rw [w974735, w974735, ← ((w345179 g v).2 γ (U.w795163 γ hγ v w573381)).2.1] at h5
        have w911673 := U.w795163 γ hγ v w573381
        rw [inv_pow, inv_pow, h5]
        field_simp)
  obtain ⟨C, hC, -⟩ := w276143 g _ U _ 𝓜 hM v1 hv1 (by simpa only [hxr] using hf) X G hF
  exact ⟨_, U, C, f, fun v h => (hmem v h).1, fun v p => by rw [hC]; exact hxr v p⟩

theorem w845290 {g : ℕ} (τ : w300491 g) : v034485 τ = pp (w473444 τ) := by
  unfold v034485 pp
  rw [add_comm]
  rfl

theorem w686264 {ι κ : Type} (s : Finset ι) (F : ℂ → ι → ℂ) (hF : w531691 0 fun u (i : s) => F u i.1)
    (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (f : ℂ → κ → ℂ) (hr : w890648 r f)
    (h : ∀ i ∈ t, ∃ k, ∀ u ∈ ball (0 : ℂ) 1, F u i = f u k) : t.card ≤ r := by
  by_contra hc
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) ↪ t) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  choose k hk using h
  obtain ⟨P, hP, h0⟩ := hr fun i => k _ (e i).2
  let φ : Fin (r + 1) → s := fun i => ⟨(e i).1, ht (e i).2⟩
  have hφ : Function.Injective φ := fun i j hij => e.injective (Subtype.ext (congrArg (fun x : s => x.1) hij))
  refine hP (MvPolynomial.rename_injective φ hφ ?_)
  rw [map_zero]
  refine hF _ (Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun u hu => ?_)
  have := h0 u hu
  simp only [← hk _ _ u hu] at this
  show MvPolynomial.eval _ _ = 0
  rw [MvPolynomial.eval_rename]
  exact this

theorem w594182 : w834761 := by
  intro w441847 w367541 w896944 w823203 conn w584494 g
  classical
  obtain ⟨M₀, w646646, w378092⟩ := w441847 g
  refine ⟨M₀, w646646, fun M hM hd τ c₀ ⟨w499379, hs, t1, w038255, w713276⟩ h0 => ?_⟩
  obtain ⟨𝒯, hL⟩ := w378092 M hM hd
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (w074208 (τ t)) = τ t := fun t ht => (w367541 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, w074208 (τ t) ∈ w624951 g := fun t ht => by
    show sym _ ∈ w499241 g
    rw [hsym t ht]
    exact hs t ht
  have w513829 : ∀ t ∈ ball (0 : ℂ) 1, w990159 (w074208 (τ t)) = w040329 (τ t) := fun t ht => by
    unfold w990159
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => w074208 (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (w499379 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (w074208 (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, w217862, w504272, w000881, s, hind, hdim⟩ := w584494 g _ U (fun t => w074208 (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h w038255
    exact w713276 (by rw [← hsym _ w038255, ← hsym _ hz]; exact congrArg sym this))
  have h3 := w823203 g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz w504272 (w896944 g 𝔫).1 w000881
  refine ⟨𝔫, ⟨hs 0 hz, w217862, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← w513829 0 hz]
    exact w504272 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← w513829 0 hz, ← w513829 t ht]
    exact (h3 t ht).2.1
  · have h1 := w686264 s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := w686264 s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (w990159 (w074208 (τ 0))) = v034485 (τ 0) := by rw [w845290, w990159, hsym 0 hz]
    unfold w457948 w398963
    rw [← h5]
    beta_reduce at hdim
    omega

end w810138.w468798
