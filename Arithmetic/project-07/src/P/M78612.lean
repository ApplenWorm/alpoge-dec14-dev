module

public import P.M80161
public import P.M16707

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.v174784.w011344

theorem w822658 {S : Type} {𝒰 : Filter S} {P Q : S → ℝ} {L : ℝ} (hP : Tendsto P 𝒰 (𝓝 L))
    (h : ∀ η : ℝ, 1 < η → ∀ᶠ j in 𝒰, P j ≤ η * Q j ∧ Q j ≤ η * P j) : Tendsto Q 𝒰 (𝓝 L) := by
  have pick : ∀ {a b : ℝ}, a < b → ∃ η : ℝ, η * a < b ∧ 1 < η := fun {a b} hab => by
    have : Tendsto (fun η : ℝ => η * a) (𝓝[>] 1) (𝓝 (1 * a)) :=
      ((continuous_mul_const a).tendsto 1).mono_left nhdsWithin_le_nhds
    exact ((this.eventually_lt_const (by rwa [one_mul])).and self_mem_nhdsWithin).exists
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨η, hη, h1⟩ := pick ha
    filter_upwards [h η h1, hP.eventually_const_lt hη] with j hj hlt
    exact lt_of_mul_lt_mul_left (hlt.trans_le hj.1) (zero_le_one.trans h1.le)
  · obtain ⟨η, hη, h1⟩ := pick hb
    filter_upwards [h η h1, (hP.const_mul η).eventually_lt_const hη] with j hj hlt
    exact hj.2.trans_lt hlt

theorem w418537 (F : Flat) {C R J : Type} {r : w879198 C R} {pc : J → ℝ → C} {pr : J → ℝ → R}
    {G : J → J → ℝ} {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) (ξ : J → Fin q → ℝ)
    (hξ : ∀ c i, 0 ≤ ξ c i) (hG : ∀ c c', ∑ i, ξ c i * ξ c' i * e i = G c c')
    (hlim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      Tendsto (fun j => (w482381 1 (fun k => (w890221 (n j) j (((b k).2.1 : ℝ) • ξ (b k).1)).up (-(b k).2.2))
        (fun i => (w890221 (n j) j (((a i).2.1 : ℝ) • ξ (a i).1)).up (a i).2.2) m).ex F 1) v706521
        (𝓝 (r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m))) :
    w180619 r pc pr G := by
  obtain ⟨r', hr', w537308⟩ := w004191 F n e he hn
  refine ⟨q, fun c => WithLp.toLp 2 fun i => ξ c i * √(e i), r', hr', fun c c' => ?_, fun b a m => ?_⟩
  · rw [← hG, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Real.mul_self_sqrt (he i).le
    simp only [RCLike.inner_apply, conj_trivial]
    linear_combination ξ c i * ξ c' i * this
  · have h0 : ∀ (p : J × ℝ≥0 × ℝ) i, 0 ≤ ((p.2.1 : ℝ) • ξ p.1) i := fun p i => mul_nonneg p.2.1.2 (hξ _ i)
    have := tendsto_nhds_unique (hlim b a m) (w537308 (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
      (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m (fun k => h0 (b k)) fun i => h0 (a i))
    have hs : ∀ (y : ℝ) c, (WithLp.toLp 2 fun i => (y • ξ c) i * √(e i) : EuclideanSpace ℝ (Fin q)) =
        y • WithLp.toLp 2 fun i => ξ c i * √(e i) := fun y c => by
      ext i
      simp [mul_assoc]
    rw [NNReal.coe_inj.1 this]
    simp only [Function.comp_def, Tag.map, hs]

end w357961.v174784.w011344
