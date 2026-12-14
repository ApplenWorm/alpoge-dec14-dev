import P.M23935
import P.M87253
import P.M79214

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w303889.w735001
open w541206 w742786
open w772194 (v506607 w142498)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type} [TopologicalSpace Y]

structure w135080 (φ : A) (U : w166840 Y 1) (x : Y → A →ₐ[ℂ] ℂ) : Prop where
  w023062 : U.w712291
  proj : ∀ z ∈ U.Ω, x z φ = U.p z 0
  injOn : InjOn x U.Ω
  cofinite : (x '' U.Ω)ᶜ.Finite
  exists_ne_zero : ∀ y : A, y ≠ 0 → ∃ z ∈ U.Ω, x z y ≠ 0
  w998366 : ∀ y : A, U.w418478 fun z => x z y
  w725473 : ∀ h, U.w418478 h → (∃ z ∈ U.Ω, h z ≠ 0) → {z ∈ U.Ω | h z = 0}.Finite

private theorem w958828 {n : ℕ} {U : w166840 Y n}
    (H : ∀ h : Y → ℂ, U.w750543 h → (∀ z, h z = 0 ∨ h z = 1) → (∀ z ∈ U.Ω, h z = 0) ∨ ∀ z ∈ U.Ω, h z = 1) :
    IsPreconnected U.Ω := by
  classical
  intro U₁ U₂ hU₁ hU₂ hsub ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
  by_contra w713276
  have w499379 : U.w750543 fun z => if z ∈ U₁ then 1 else 0 := by
    intro O σ hσ ξ hξ
    have hcont : ContinuousAt σ ξ := hσ.2.1.continuousAt (hσ.1.mem_nhds hξ)
    have key : ∀ᶠ η in 𝓝 ξ, (σ η ∈ U₁ ↔ σ ξ ∈ U₁) := by
      rcases hsub (hσ.2.2 ξ hξ).1 with h | h
      · filter_upwards [hcont.preimage_mem_nhds (hU₁.mem_nhds h)] with η hη using iff_of_true hη h
      · filter_upwards [hcont.preimage_mem_nhds (hU₂.mem_nhds h), hσ.1.mem_nhds hξ] with η hη hO
        exact iff_of_false (fun h' => w713276 ⟨σ η, (hσ.2.2 η hO).1, h', hη⟩) fun h' => w713276 ⟨σ ξ, (hσ.2.2 ξ hξ).1, h', h⟩
    refine ((differentiableAt_const (if σ ξ ∈ U₁ then (1 : ℂ) else 0)).congr_of_eventuallyEq
      (key.mono fun η hη => ?_)).differentiableWithinAt
    simp only [Function.comp, hη]
  rcases H _ w499379 (fun z => by split_ifs <;> simp) with h | h
  · simpa [h₁] using h z₁ hz₁
  · have n : z₂ ∉ U₁ := fun h' => w713276 ⟨z₂, hz₂, h', h₂⟩
    simpa [n] using h z₂ hz₂

private theorem w738451 {U : w166840 Y 1} {h : Y → ℂ} (hh : U.w418478 h) : ∃ a : ℕ, ∀ β : ℂ, ∃ M : ℝ,
    ∀ z ∈ U.Ω, U.p z 0 ∈ ball β 1 → ‖MvPolynomial.eval (U.p z) U.Δ ^ a * h z‖ ≤ M := by
  obtain ⟨a, C, hC, H⟩ := (v776857.w822464 hh).exists
  refine ⟨a, fun β => ⟨C * (1 + (‖β‖ + 1) ^ 2) ^ (a * (U.Δ.totalDegree + 1)), fun z hz hβ => ?_⟩⟩
  have hn : ‖U.p z 0‖ ≤ ‖β‖ + 1 := (norm_lt_of_mem_ball hβ).le
  have hq : w142498 (U.p z) ≤ (‖β‖ + 1) ^ 2 := by
    rw [w142498, Fin.sum_univ_one]
    gcongr
  have h0 := v776857.w584610 (U.p z)
  rw [norm_mul, norm_pow]
  refine (H z hz).trans ?_
  gcongr

theorem w815482 (E : w900437) {γ : ℕ} (hA : w060579 A γ) (hc : IsIntegrallyClosed A) :
    ∃ (k : ℕ) (φ : A) (b : Fin k → A) (U : w166840 (ℂ × ℂ) 1) (x : ℂ × ℂ → A →ₐ[ℂ] ℂ),
      φ.1.order < 0 ∧ v359387 φ b ∧ w135080 φ U x := by
  obtain ⟨k, hk, hγ⟩ : ∃ k, 0 < k ∧ 2 * γ ≤ k := ⟨2 * γ + 1, by omega, by omega⟩
  obtain ⟨hj, -⟩ := E.w340082.2 A γ hA
  obtain ⟨φ, hφA, hφ⟩ := hj k hγ
  obtain ⟨f, hfA, hf⟩ := hj (k + 1) (by omega)
  lift φ to A using hφA
  lift f to A using hfA
  obtain ⟨⟨b, hb⟩, ⟨c, hc0, -⟩, hfin, hF⟩ := E.w474180 A γ k φ f hA hk hφ hf
  let u : w209440 k 0 := (c, fun i => i.elim0)
  obtain ⟨Δ, x, w217862, -, hx, hinj, w245098⟩ := E.w918602 A γ k 0 φ f u hA hk hφ hf hc0 hc
  have H := w599689 E.w474180 hA hk hφ hf (u := u) hc0 hb hx
  have hsep := (hF 0 u hc0).1
  have w713276 : ∀ y : A, y ≠ 0 → ∃ z ∈ u.w482450 univ, x z y ≠ 0 := fun y hy => by
    by_contra! h
    exact hy (hinj y h)
  have hxi : InjOn x (u.w482450 univ) := fun z hz z' hz' e =>
    Prod.ext (by rw [← (hx z hz).1, ← (hx z' hz').1, e]) (by rw [← (hx z hz).2, ← (hx z' hz').2, e])
  refine ⟨k, φ, b, w349048 u Δ, x, by rw [hφ.v490586]; omega, hb, ⟨w217862, ?_, ?_⟩, fun z hz => (hx z hz).1, hxi, ?_, w713276,
    fun y => ((w245098 _).1 ⟨y, fun _ _ => rfl⟩).1, fun h hh ⟨z₀, hz₀, h₀⟩ => ?_⟩
  · obtain ⟨z, hz, -⟩ := w713276 1 one_ne_zero
    exact ⟨z, hz⟩
  · refine w958828 fun h w499379 w254759 => ?_
    have hle : ∀ z, ‖h z‖ ≤ 1 := fun z => by rcases w254759 z with e | e <;> simp [e]
    obtain ⟨e, he⟩ := (w245098 h).2 ⟨⟨w499379, 0, 1, fun z _ => by simpa using hle z⟩,
      fun β => ⟨1, one_pos, 1, fun z _ => hle z⟩⟩
    have hee : e * (e - 1) = 0 := hinj _ fun z hz => by
      rw [map_mul, map_sub, map_one, ← he z hz]
      rcases w254759 z with e | e <;> simp [e]
    refine (mul_eq_zero.1 hee).imp (fun h0 z hz => ?_) fun h1 z hz => ?_
    · rw [he z hz, h0, map_zero]
    · rw [he z hz, sub_eq_zero.1 h1, map_one]
  · refine ((eventually_cofinite.1 hsep).biUnion fun T _ => hfin T).subset fun w hw => ?_
    exact mem_biUnion (x := w φ) (fun hs => hw ⟨_, H.w497052 hs⟩) rfl
  · obtain ⟨a, ha⟩ := w738451 hh
    obtain ⟨y, hy⟩ := (w245098 fun z => MvPolynomial.eval ((w349048 u Δ).p z) Δ ^ a * h z).2
      ⟨v776857.w234660 (v776857.w852067 (v776857.w113339 Δ) a) hh, fun β =>
        (ha β).elim fun M hM => ⟨1, one_pos, M, fun z hz => hM z ⟨mem_univ _, hz.2⟩ hz.1⟩⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact mul_ne_zero (pow_ne_zero a (w217862.2.1 z₀ hz₀)) h₀ ((hy z₀ hz₀).trans (map_zero _))
    refine Finite.of_finite_image (f := x) ((w725473 hb hfin y hy0).subset ?_) (hxi.mono fun z hz => hz.1)
    rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩
    exact (hy z hz).symm.trans (by rw [h0, mul_zero])

end w439130.w705092.w303889.w735001
