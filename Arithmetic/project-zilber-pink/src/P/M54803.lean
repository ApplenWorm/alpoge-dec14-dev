import P.M94213

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace w047994

theorem w372223 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : 𝔩 = 𝔪 :=
  LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (S₁ := 𝔩.toSubmodule) (S₂ := 𝔪.toSubmodule) h r)
theorem w689103 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ 𝔪 :=
  Submodule.finrank_mono (s := 𝔩.toSubmodule) (t := 𝔪.toSubmodule) h
theorem w208748 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (τ : w300491 g) : v460018 𝔩 τ ⊆ v460018 𝔪 τ :=
  fun _ a => ⟨a.1, Submodule.span_mono (Set.image_mono h) a.2⟩
theorem w020860 (c0 : v458626) {ρ : ℂ ≃+* ℂ} {a b : w300491 g} {u : ℕ → v460876 g ℤ} (m : w180751 ρ a b u) :
    ∀ N, 0 < N → ∃ v, w217070 N (u N * v) 1 :=
  let ⟨u', _, h⟩ := (c0 g ρ a b u m).1
  fun N hN => ⟨u' N, (h N hN).2.1⟩
theorem w670338 (c0 : v458626) (w915672 : w534748) {ρ : ℂ ≃+* ℂ} {a b : w300491 g} {u : ℕ → v460876 g ℤ} (m : w180751 ρ a b u)
    {𝔩 w431854 : Lie g} (c : v743419 u w431854 𝔩) : Module.finrank ℚ w431854 ≤ Module.finrank ℚ 𝔩 :=
  (w915672 g u m.w555095 (w020860 c0 m) w431854.toSubmodule 𝔩.toSubmodule c).1
theorem w948725 {ρ : ℂ ≃+* ℂ} {a b x y : w300491 g} {u v : ℕ → v460876 g ℤ} (m : w180751 ρ a b u) (mv : w180751 ρ x y v)
    {N N' : ℕ} (h0 : 0 < N') (d : N ∣ N') (c : w217070 N' (v N') (u N')) : w217070 N (v N) (u N) :=
  w944662 (mv.w555095 N N' h0 d) (w944662 (w628060 d c) (w828437 (m.w555095 N N' h0 d)))

theorem w118672 (h2 : v972529) (w004267 : w973823) (w754179 : w814132) (h12 : w997614) (w331580 : w410663) {𝔩 𝔪 : Lie g} {τ x : w300491 g}
    {Γ : Subgroup (w467740 g)} (ht : v970510 𝔩 τ) (hm : w496948 𝔪 x) (s : v460018 𝔩 τ ⊆ w059429 Γ (v460018 𝔪 x))
    (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : ∃ γ ∈ Γ, w773707 (v886128 γ.1) 𝔪 𝔩 ∧
      v089970 γ.1 '' v460018 𝔪 x = v460018 𝔩 τ ∧ Module.finrank ℚ 𝔩 = Module.finrank ℚ 𝔪 := by
  obtain ⟨γ, hγ, h⟩ := ((w331580 g 𝔪 x hm).2 Γ).2 𝔩 τ ht.1 s
  obtain ⟨w123794, c, r', h'⟩ := move h2 h12 γ 𝔪
  obtain ⟨n, -, e, -⟩ := h' x hm.1
  rw [e] at h
  have : 𝔩 = w123794 := w372223 (((w754179 g 𝔩 τ).2 ht).2.2 w123794 _ (n hm) h) (r'.le.trans r)
  subst this
  exact ⟨γ, hγ, c, e.trans ((w004267 g 𝔩 _ (n hm)).2.1 τ (h (w004267 g 𝔩 τ ht.1).1)).2.1.symm, r'⟩

theorem w548892 (h2 : v972529) (w004267 : w973823) (w754179 : w814132) (h12 : w997614) (w331580 : w410663) (alg : w773193) (c0 : v458626) (c1 : v739701) (w915672 : w534748)
    (w905775 : w790561) (w550517 : w930921) (tr : F.w975152) : w570065 := by
  intro g M σ τ τ' u 𝔩 w731930 w548667 mk ht
  obtain ⟨𝒯, l⟩ := w731930.2 M w731930.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := w731930.1; positivity
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have fl : flip (w202300 σ.symm u' (2 * M ^ 2)) = w202300 σ u (2 * M ^ 2) := by
    funext a b; exact propext ((hu' _ p0).2.2 a b).symm
  obtain ⟨w075773, x₁, y₁, u₁, t₁, -, m₁, k₁, s₁⟩ := w550517 g M σ.symm τ' τ u' 𝔩 τ w731930 w548667 mk' ht
  obtain ⟨w575188, x₂, y₂, w188269, t₂, -, m₂, k₂, s₂⟩ := w550517 g M σ τ τ' u w075773 x₁ w731930 w548667 mk t₁
  rw [fl] at s₁
  have co := tr _ _ _ _ (c1 g σ τ τ' u M _ mk p0 dvd_rfl)
  have w512847 := (alg g M 𝒯 l).1 𝔩 τ ht.1
  have w641926 := (alg g M 𝒯 l).1 w075773 x₁ t₁.1
  have s₀ : w059429 (w006465 g M) (v460018 𝔩 τ) ⊆ F.w373349 (flip (w202300 σ u (2 * M ^ 2))) (w059429 (w006465 g M) (v460018 w075773 x₁)) := by
    intro p hp
    rw [← (co.2 _ w512847.1.1).2.2.1] at hp
    obtain ⟨q, hq, r⟩ := hp
    exact ⟨q, s₁ hq, r⟩
  have r₁ := w670338 c0 w915672 m₁ k₁
  have r₂ := w670338 c0 w915672 m₂ k₂
  obtain ⟨γ, hγ, -, e, r⟩ := w118672 h2 w004267 w754179 h12 w331580 ht t₂.1 (((w828154 h2 _ _).trans s₀).trans s₂) (r₂.trans r₁)
  rw [← w471515 h2 hγ (w343154 w575188 x₂), e] at s₂
  have ch := ((tr _ _ _ _ co.1).2 _ w641926.1.1).2.2.2.2
  rw [← Set.Subset.antisymm s₀ s₂] at ch
  have em : w457948 w075773 x₁ = w457948 𝔩 τ := by
    rw [← w512847.2, ← w641926.2]; exact congrArg sSup ch.symm
  obtain ⟨δ, -, hδ, w995028⟩ := w905775 g M σ τ τ' u w075773 x₁ (v460018 𝔩 τ) w731930 mk t₁.1 (w004267 g 𝔩 τ ht.1).1
    (fun M' a b => let ⟨w942810, l'⟩ := w731930.2 M' a b; (alg g M' w942810 l').2 𝔩 τ ht.1)
    fun p hp => s₀ (w828154 h2 _ _ hp)
  obtain ⟨w431854, -, r', h'⟩ := move h2 h12 δ w075773
  obtain ⟨-, t, e', d⟩ := h' x₁ t₁.1.1
  rw [e'] at hδ w995028
  obtain ⟨-, e₂, d₂⟩ := (w004267 g w431854 _ (t t₁).1).2.1 τ' hδ
  exact ⟨w431854, ((w754179 g w431854 _).2 (t t₁)).1 τ' hδ, by omega, by omega, e₂ ▸ w995028⟩

theorem w421463 (h2 : v972529) (w004267 : w973823) (w754179 : w814132) (h12 : w997614) (w331580 : w410663) (c0 : v458626) (c2 : w171972) (w915672 : w534748) (w550517 : w930921) :
    w182288 := by
  intro g M σ τ τ' u 𝔩 w431854 w731930 w548667 mk ht ht' rk w995028
  have p0 : 0 < 2 * M ^ 2 := by have := w731930.1; positivity
  have hX' := w343154 w431854 τ'
  constructor
  · obtain ⟨𝔪, x'', x, w188269, t₂, gen, m₂, k₂, s₂⟩ := w550517 g M σ τ τ' u w431854 τ' w731930 w548667 mk ht'
    obtain ⟨γ, -, w391106, e, -⟩ := w118672 h2 w004267 w754179 h12 w331580 ht t₂.1 (Γ := w006465 g M)
      (fun p hp => let ⟨q, hq, r⟩ := w995028 _ p0 p hp; s₂ ⟨q, w828154 h2 _ _ hq, r⟩)
      ((w670338 c0 w915672 m₂ k₂).trans rk.le)
    intro N hN A hA
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := w995028 N hN (v089970 γ.1 x'') (e ▸ ⟨x'', (w004267 g 𝔪 x'' t₂.1).1, rfl⟩)
    obtain ⟨β, rfl, cβ⟩ := (c0 g σ x'' x w188269 m₂).2 γ q u₁ m₁
    have w246440 := (c2 g w431854 τ' β ht' (gen.2 β hq)).1
    have eA : γ.1 * ((γ⁻¹).1 * A * γ.1) * (γ⁻¹).1 = A := by
      rw [← mul_assoc, ← mul_assoc, w842521, one_mul, mul_assoc, w842521, mul_one]
    obtain ⟨B, hB, w010438⟩ := k₂ N hN ((γ⁻¹).1 * A * γ.1) ((w391106 _).2 (by
      rw [w973586, ← w231131, ← w231131, eA]; exact hA))
    refine ⟨β.1 * B * (β⁻¹).1, ?_, ?_⟩
    · have := (w246440 _).1 hB
      rwa [w973586, ← w231131, ← w231131] at this
    · have e1 := w343131.1 c₁
      have e2 := w343131.1 (cβ N hN)
      have w694113 := w343131.1 w010438
      have w033666 := congrArg (w293067 N) (w842521 γ)
      have w574061 := congrArg (w293067 N) (w069599 β)
      have w727708 := congrArg (w293067 N) eA
      rw [w343131]
      simp only [map_mul, map_one] at *
      rw [e1] at e2
      generalize w293067 N (γ⁻¹).1 * w293067 N A * w293067 N γ.1 = A' at *
      calc w293067 N (u N) * w293067 N A = w293067 N (u N) * w293067 N γ.1 * A' * w293067 N (γ⁻¹).1 := by
            rw [← w727708]; simp only [mul_assoc]
        _ = w293067 N β.1 * (w293067 N (w188269 N) * A') * w293067 N (γ⁻¹).1 := by rw [e2]; simp only [mul_assoc]
        _ = w293067 N β.1 * w293067 N B * (w293067 N (β⁻¹).1 * w293067 N β.1) * w293067 N (w188269 N) * w293067 N (γ⁻¹).1 := by
            rw [w694113, w574061]; simp only [mul_assoc, one_mul, mul_one]
        _ = w293067 N β.1 * w293067 N B * w293067 N (β⁻¹).1 * (w293067 N β.1 * w293067 N (w188269 N)) * w293067 N (γ⁻¹).1 := by
            simp only [mul_assoc]
        _ = _ := by rw [← e2]; simp only [mul_assoc, w033666, mul_one]
  · intro τ₁ h₁
    obtain ⟨q₀, -, u₀, m₀, -⟩ := w995028 1 one_pos τ₁ h₁
    obtain ⟨Y, -, h⟩ := w913018 ((w331580 g w431854 τ' ht'.1).1 {q₀} (Set.singleton_subset_iff.2 m₀.tgt) isCompact_singleton)
      (fun Y n => ∃ β : w467740 g, v089970 (β⁻¹).1 '' v460018 w431854 τ' = Y ∧ ∃ q ∈ v460018 w431854 τ', ∃ v, w180751 σ τ₁ q v ∧
        (∀ K, 0 < K → w217070 K (v K) (β.1 * u₀ K)) ∧ w217070 n (v n) (u n))
      (fun Y n n' a b ⟨β, e, q, hq, v, mv, c, d⟩ => ⟨β, e, q, hq, v, mv, c, w948725 mk mv a b d⟩)
      (fun n hn => by
        obtain ⟨q, hq, v, mv, c⟩ := w995028 n hn τ₁ h₁
        obtain ⟨β, e, cβ⟩ := (c0 g σ τ₁ q₀ u₀ m₀).2 1 q v (by rwa [v834731 h2])
        refine ⟨_, ⟨⟨β⁻¹, rfl⟩, q₀, ⟨q, hq, by rw [e, w107979 h2 _ m₀.tgt]⟩, rfl⟩, β, rfl, q, hq, v, mv,
          fun K hK => ?_, c⟩
        have := cβ K hK
        rwa [show v K * (1 : w467740 g).1 = v K from mul_one _] at this)
    obtain ⟨β, e, q, hq, v, mv, c, d⟩ := h 4 (by norm_num)
    refine ⟨q, hq, v, mv, fun N hN => ?_⟩
    have w182631 : 0 < 4 * N := by omega
    obtain ⟨β', e', q', -, v', w998745, c', d'⟩ := h (4 * N) w182631
    have key : ∀ K, 0 < K → K ∣ 4 * N → w217070 K (v K) ((β * β'⁻¹).1 * u K) := fun K hK hd => by
      refine w944662 (c K hK) ?_
      have := w904567 (w696348 K (β * β'⁻¹).1) (w944662 (w828437 (c' K hK)) (w948725 mk w998745 w182631 hd d'))
      rwa [← mul_assoc, show (β * β'⁻¹).1 * β'.1 = β.1 from congrArg Subtype.val (inv_mul_cancel_right β β')] at this
    refine ⟨β * β'⁻¹, ?_, ?_, key N hN (Dvd.intro_left 4 rfl)⟩
    · obtain ⟨w, hw⟩ := w020860 c0 mk 4 (by norm_num)
      have a := w904567 (w944662 (w828437 d) (key 4 (by norm_num) (Dvd.intro N rfl))) (w696348 4 w)
      have b := w904567 (w696348 4 (β * β'⁻¹).1) hw
      rw [mul_one, ← mul_assoc] at b
      exact w944662 (w828437 b) (w944662 (w828437 a) hw)
    · have := w758089 h2 hX' e
      rw [inv_inv] at this
      rw [w325085 h2 _ _ hX', e', this]

theorem conj : w887087 := by
  intro lv w548667 h4 w004267 w754179 w206190 w147580 w306891 c0 w915672 w548892 w421463 w858088 g
  obtain ⟨M₀, p₀, l₀⟩ := lv g
  obtain ⟨M₁, p₁, l₁⟩ := w548667 g
  have w731930 : w620892 g (M₀ * M₁) := ⟨Nat.mul_pos p₀ p₁, fun M' a b => l₀ M' a ((Dvd.intro M₁ rfl).trans b)⟩
  have w679522 : w089228 g (M₀ * M₁) := l₁ _ w731930.1 (Dvd.intro_left M₀ rfl)
  have adm : ∀ τ ∈ w499241 g, w668408 (v804134 τ) τ := fun τ h => ((h4 g).2.2.2.2 τ h).1
  have w755921 : ∀ σ (τ τ' : w300491 g) u, w180751 σ τ τ' u → ∃ w368453 w133268 𝔥 : Lie g, w496948 w368453 τ ∧ v460018 w368453 τ = v460018 (v804134 τ) τ ∧
      v970510 w133268 τ' ∧ v743419 u w368453 w133268 ∧ w668408 𝔥 τ' ∧ v460018 w133268 τ' ⊆ v460018 𝔥 τ' ∧ w457948 𝔥 τ' ≤ sd τ := by
    intro σ τ τ' u mk
    obtain ⟨n, w293545, -⟩ := (w206190 g τ).2.1 _ (adm τ mk.src)
    obtain ⟨w368453, -, t, e, -⟩ := (w754179 g _ τ).1 n
    obtain ⟨w133268, t', r, d, w995028⟩ := w548892 g _ σ τ τ' u w368453 w731930 w679522 mk t
    obtain ⟨x, hx, cm⟩ := Set.Nonempty.of_closure ⟨τ, w147580 g _ τ (adm τ mk.src)⟩
    obtain ⟨x', hx', v, mv, -⟩ := w995028 1 one_pos x (by rw [e, ← w293545]; exact hx)
    obtain ⟨n', e', d'⟩ := (w004267 g w133268 τ' t'.1).2.1 x' hx'
    obtain ⟨𝔥, a, s, -, d''⟩ := (w206190 g x').2.2.1 w133268 n'
    obtain ⟨w902915, w117276, -, w877789, -⟩ := (w206190 g x').2.1 𝔥 a
    rw [e'] at s
    have mem := s (w004267 g w133268 τ' t'.1).1
    obtain ⟨-, e₂, d₂⟩ := (w004267 g 𝔥 x' w902915).2.1 τ' (w117276 ▸ mem)
    have z := (w306891 g).2 x' (w858088 g σ x x' v mv cm)
    have le : w457948 w368453 τ ≤ sd τ := (((w004267 g w368453 τ t.1).2.2.2.1 _ n).2 e.subset).1
    exact ⟨w368453, w133268, 𝔥, t.1, e, t', (w421463 g _ σ τ τ' u w368453 w133268 w731930 w679522 mk t t' r w995028).1, (w877789 τ').1 mem,
      by rw [e₂, ← w117276]; exact s, by omega⟩
  have le : ∀ σ (τ τ' : w300491 g) u, w180751 σ τ τ' u → sd τ' ≤ sd τ := fun σ τ τ' u mk =>
    let ⟨_, _, 𝔥, _, _, _, _, a, _, d⟩ := w755921 σ τ τ' u mk
    ((w206190 g τ').2.1 𝔥 a).2.2.2.2.1.trans d
  intro σ τ τ' u mk
  obtain ⟨u', mk', -⟩ := (c0 g σ τ τ' u mk).1
  have w410163 : sd τ' = sd τ := le_antisymm (le _ _ _ _ mk) (le _ _ _ _ mk')
  refine ⟨w410163, fun 𝔩 t => ?_⟩
  obtain ⟨w431854, t', r, d, w995028⟩ := w548892 g _ σ τ τ' u 𝔩 w731930 w679522 mk t
  obtain ⟨k, last⟩ := w421463 g _ σ τ τ' u 𝔩 w431854 w731930 w679522 mk t t' r w995028
  refine ⟨w431854, t', k, r, d, fun hl => ?_, last⟩
  obtain ⟨w368453, w133268, 𝔥, n₀, e₀, t₀, k₀, a, s, w117276⟩ := w755921 σ τ τ' u mk
  have n' := ((w206190 g τ').2.1 _ (adm τ' mk.tgt)).1
  have e₁ : v460018 (v804134 τ') τ' = v460018 𝔥 τ' :=
    (((w004267 g _ τ' n').2.2.2.1 𝔥 ((w206190 g τ').2.1 𝔥 a).1).2
      (w208748 (((h4 g).2.2.2.2 τ' mk.tgt).2 𝔥 a.2.2) τ')).2 (w117276.trans w410163.ge)
  have l1 : w133268 ≤ v804134 τ' := ((w754179 g w133268 τ').2 t₀).2.2 _ τ' n' (e₁ ▸ s)
  have w079641 : 𝔩 ≤ w368453 := ((w754179 g 𝔩 τ).2 t).2.2 _ τ n₀ (e₀ ▸ w208748 hl τ)
  have k₁ : v743419 u 𝔩 (w431854 ⊓ w133268 : Lie g) :=
    (w915672 g u mk.w555095 (w020860 c0 mk) 𝔩.toSubmodule w431854.toSubmodule k).2.1 w133268.toSubmodule
      fun N hN A hA => k₀ N hN A (w079641 hA)
  have := w372223 (inf_le_left : w431854 ⊓ w133268 ≤ w431854) (r.le.trans (w670338 c0 w915672 mk k₁))
  exact this ▸ inf_le_right.trans l1

end w047994
end w810138
