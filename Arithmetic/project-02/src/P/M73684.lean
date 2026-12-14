import P.M31690

namespace w439130.w902588.w647378

open w439130.w902588 w753944

theorem w728561 : w719665 := by
  intro hL hP hD hS g hg
  have hcop : (2 * g + 1).Coprime (2 * g + 2) := by
    rw [show 2 * g + 2 = 1 + (2 * g + 1) by ring]
    exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  obtain ⟨Ω, F, _, _, _, _, _, c, x, y, P, s, w618899, hgen, w592256, hs, halg⟩ :=
    hS g (2 * g + 1) (2 * g + 2) (by omega) (by omega) hcop (by
      rw [show 2 * g + 1 - 1 = 2 * g by omega, show 2 * g + 2 - 1 = 2 * g + 1 by omega]
      nlinarith)
  have hx0 : ∀ e : Ω, x ≠ algebraMap Ω F e := by
    intro e he
    have h1 := w618899.pole.1
    by_cases he0 : e = 0
    · rw [he, he0, map_zero, P.v511322] at h1
      omega
    · rw [he, hL.w041664 Ω F P e he0] at h1
      omega
  obtain ⟨D, w252782⟩ := hL.w348956 Ω F x hx0
  let X : Frame Ω F := ⟨x, D, w252782⟩
  obtain ⟨θ, w041433, w151230, -, -⟩ := (hP Ω F X).2
  obtain ⟨w753226, w574958⟩ := w146800 hD Ω w592256
  obtain ⟨w045833, w307500⟩ := w098469 hL hP hD X rfl w618899 hcop (by omega) (by omega)
    (by omega) (by omega) halg
  have w441061 := w931496 hL hP X θ w151230
  have w043364 := w822621 hL X
  have : FiniteDimensional Ω (X.R 2 0) := hL.w581873 Ω F _
  have hrn := LinearMap.finrank_range_add_finrank_ker (θ.domRestrict (w664705 Ω))
  have hle : Module.finrank Ω (LinearMap.range (θ.domRestrict (w664705 Ω))) ≤
      Module.finrank Ω (X.R 2 0) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq).le
  have w637352 := Subspace.dual_finrank_eq (K := Ω) (V := X.R 2 0)
  have w566702 : w236986 Ω F = g := by
    omega
  have htop : LinearMap.range (θ.domRestrict (w664705 Ω)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [w637352]
    omega
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, X, s,
    w566702, w592256, ?_⟩
  intro q hq w099518
  by_contra w190203
  have w363424 : (⟨q, hq⟩ : X.R 2 0) ≠ 0 := fun h => w190203 (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Ω (X.R 2 0), φ ⟨q, hq⟩ ≠ 0 := by
    by_contra h
    exact w363424 ((Module.forall_dual_apply_eq_zero_iff Ω _).mp fun φ => by_contra fun h' => h ⟨φ, h'⟩)
  obtain ⟨d, hd⟩ : φ ∈ LinearMap.range (θ.domRestrict (w664705 Ω)) := htop ▸ Submodule.mem_top
  obtain ⟨hlift, -⟩ := v505094 hP X ((d : Derivation ℤ Ω Ω), 0)
  have h1 := w099518 d _ d.2 hlift
  rw [w041433 d _ hlift ⟨q, hq⟩] at h1
  apply hφ
  rw [← hd]
  exact h1

end w439130.w902588.w647378
