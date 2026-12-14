import P.M52151
import P.M92043
import P.M64586
import P.M72936

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

namespace w765280

variable {G : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem w730708 {Ω : Matrix (Fin G) (Fin G) ℂ} (h : w421579 Ω) (a : V (Fin G)) :
    w632358 Ω a = ex ((4 : ℕ) ^ 2 * (w040329 a.1 ⬝ᵥ w443008 Ω a)) • w619250 4 Ω (w443008 Ω a) := by
  rw [← h.w176660]
  funext i
  exact w791820 h _ i

theorem w290939 (W : w544855 G 1 Γ) {a a' : V (Fin G)} {κ : ℂ}
    (e : w632358 W.Ω a = κ • w632358 W.Ω a') : a - a' ∈ W.v610481 := by
  have E := w037338 W.w499241 (by decide : Even 4) four_ne_zero
  rw [w730708 W.w499241, w730708 W.w499241, smul_smul] at e
  obtain ⟨l, hl⟩ := w308501.1 ((E.fibre (w443008 W.Ω a) (w443008 W.Ω a')).1
    ⟨_, by rw [mul_smul, ← e, inv_smul_smul₀ (w561525.w714227 _)]⟩)
  obtain ⟨P, hP⟩ := W.w499241.w867373
  rw [← hP, ← map_sub, P.injective.eq_iff] at hl
  refine w544855.w030019.2 ⟨w647555 l, ?_, by rw [w135044, hl]⟩
  simpa using W.exponent _ (w361434 l)

end w765280

open w765280 in
theorem w116030 : w969875 := by
  intro G Γ W σ b b' hk
  obtain ⟨d, -, hd⟩ := hk
  have form (i) : w463289 W.Ω W.lattice (4 ^ 2) (w871485 4 W.Ω i) :=
    w956239.w453399 four_ne_zero (by decide) i
  have fwd (c) (hs : W.w581457 σ b c) : w439130.w611278.v274497.w581457 (w632358 W.Ω) σ.1 b c := by
    obtain ⟨κ, -, hκ⟩ := hs 4 four_ne_zero (by decide)
    refine ⟨κ * d, funext fun i => ?_⟩
    have w628307 : w463289 W.Ω W.lattice (4 ^ 2) (d • w871485 4 W.Ω i) :=
      (w168773 W.Ω W.lattice (4 ^ 2)).smul_mem d (form i)
    have k := hκ _ _ (form i) w628307 (hd i)
    simp only [Pi.smul_apply, smul_eq_mul] at k ⊢
    rw [k]
    ring
  refine ⟨fwd b', fun ⟨w568087, h₀⟩ => ?_⟩
  obtain ⟨c, hc⟩ := w086093 w401481 G 1 Γ W σ b
  obtain ⟨κ₁, h₁⟩ := fwd c hc
  obtain ⟨i, hi⟩ := (w528260 G 1 Γ W 4 four_ne_zero (by decide)).2.1 b
  have w613468 : w568087 ≠ 0 := by
    rintro rfl
    have k := congrFun h₀ i
    simp only [zero_smul, Pi.zero_apply, map_eq_zero] at k
    exact hi k
  have e : w632358 W.Ω b' = (w568087⁻¹ * κ₁) • w632358 W.Ω c := by
    rw [mul_smul, ← h₁, h₀, inv_smul_smul₀ w613468]
  refine ((w951998 w401481 G 1 Γ W σ).1 b c b b' hc (by rw [sub_self]; exact zero_mem _)).2 ?_
  exact w290939 W e

end w595962.v274497
