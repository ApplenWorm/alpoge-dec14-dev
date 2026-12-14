import P.M85573
import P.M00485

set_option autoImplicit false
noncomputable section
namespace w299695
open w810138 MvPolynomial

theorem w078815 {α : Type} [Fintype α] (s : Set (α → ℂ)) : ∃ a : α → α → ℂ, ∀ x : α → ℂ,
    (∀ k, ∑ i, a k i * x i = 0) ↔ ∀ v ∈ s, ∑ i, v i * x i = 0 := by
  classical
  obtain ⟨p, hp⟩ := (Submodule.span ℂ s).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨fun k => p (Pi.single k 1), fun x => ?_⟩
  have e : ∀ v : α → ℂ, ∑ i, v i * x i = Fintype.linearCombination ℂ x v := fun v => by
    simp [Fintype.linearCombination_apply]
  simp only [e]
  refine ⟨fun h v w573381 => ?_, fun h k =>
    (Submodule.span_le (p := LinearMap.ker (Fintype.linearCombination ℂ x))).2 h (p (Pi.single k 1)).2⟩
  have h0 : Fintype.linearCombination ℂ x ∘ₗ (Submodule.span ℂ s).subtype ∘ₗ p = 0 :=
    (Pi.basisFun ℂ α).ext fun k => by
      rw [Pi.basisFun_apply]
      exact h k
  have h1 : p v = ⟨v, Submodule.subset_span w573381⟩ := LinearMap.congr_fun hp ⟨v, Submodule.subset_span w573381⟩
  have h2 := LinearMap.congr_fun h0 v
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, h1] at h2

theorem w048332 (g M : ℕ) (hM : 0 < M) {c : ℝ} (hc : 0 < c) : ∃ C, w230701 g M (v354052 c) C := by
  classical
  have H := fun (δ e : ℕ) (he : 0 < e) => v028199.w175165 (g := g) v028199.w733132 v028199.w423225 v028199.w049422 M hM
    (Finsupp.finite_of_degree_le (σ := w529675 g M) δ).toFinset
    (fun i : (Finsupp.finite_of_degree_le (σ := w529675 g M) δ).toFinset => monomial i.1 1) hc
    (show 0 < 1 / (e : ℝ) by positivity)
  choose! C hC using H
  refine ⟨fun δ e => ⌈C δ e⌉₊, ?_⟩
  rintro δ e _ he ⟨𝒢, h1, rfl⟩ T S v hT hS hcard
  obtain ⟨a, ha⟩ := w078815 ((fun (P : MvPolynomial (w529675 g M) ℂ)
    (i : (Finsupp.finite_of_degree_le (σ := w529675 g M) δ).toFinset) => P.coeff i.1) '' 𝒢)
  refine hC δ e he a _ (Set.ext fun τ => and_congr_right fun _ => ?_) T S v hT hS
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) hcard)
  rw [ha, Set.forall_mem_image]
  refine forall₂_congr fun P hP => ?_
  obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
  rw [Finset.sum_coe_sort _ fun m => P.coeff m * eval (w814753 M τ) (monomial m 1), ← Finset.sum_subset (s₁ := P.support)
    (fun m hm => by simpa using! (le_totalDegree hm).trans (hk'.totalDegree_le.trans hk))
    fun m _ hm => by rw [notMem_support_iff.1 hm, zero_mul], eval_eq]
  simp only [eval_monomial, one_mul, Finsupp.prod]

theorem w332822 (f : w409063) (hR : w883958) (hG : w496287) (hA : w468798) (hX : w650551) : v419420 := by
  intro g
  obtain ⟨c, hc, w418967⟩ := hR g
  obtain ⟨B, hB⟩ := f.w708259 g c hc
  obtain ⟨M₀, h₀, h⟩ := (((f.w678233 g).v873474 (hG g)).v873474 (hA g)).v873474 (hX g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, c', k, hk⟩ := h M hM hd
  obtain ⟨C, hC⟩ := w048332 g M hM hc
  obtain ⟨b, hb⟩ : ∃ b, 16 + M + M ^ (2 * g) + ⌈B⌉₊ + c' + k ≤ b := ⟨_, le_rfl⟩
  refine ⟨_, _, v761929 f g M 𝒯 _ c b C l ga as (by omega) (by omega) (by omega) hc w418967 (fun _ h => h)
    (fun 𝔩 τ N h1 h2 h3 => ?_) (fun d τ hτ hd => ?_) hC⟩
  · obtain ⟨v, a1, a2⟩ := hB 𝔩 τ N h1 h2 h3
    exact ⟨v, fun i j => (a1 i j).trans
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil B).trans (Nat.cast_le.2 (by omega))) (by positivity)), a2⟩
  · obtain ⟨𝔥, N, a1, a2, a3, w560602⟩ := hk d τ hτ hd
    obtain ⟨L, _, w583709, -⟩ := hd
    exact ⟨𝔥, N, a1, a2, a3, w560602.trans (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (Module.finrank_pos.trans_le w583709) (by omega)))⟩

end w299695
