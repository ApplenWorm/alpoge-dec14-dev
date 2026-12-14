import P.M86570
import P.M60607
import P.M95143

namespace w595962.v240081

open w242173.K w123946 Matrix w544855

namespace w333016

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w658463 (h : w421579 Ω) : Function.Bijective (w443008 Ω) := by
  obtain ⟨P, hP⟩ := h.w867373
  exact hP ▸ P.bijective

theorem w884063 (h : w421579 Ω) (n : ℕ) (z : V (Fin g)) : w443008 Ω (n • z) = n • w443008 Ω z := by
  obtain ⟨P, hP⟩ := h.w867373
  rw [← hP]
  exact map_nsmul P n z

theorem w154198 (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ q ∈ w829584 (Fin g), v382633 q = w502884 l := by
  have e : v382633 ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) = w502884 l := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [v382633, w502884]
  exact ⟨_, w663529.w495393.2 ⟨l, e⟩, e⟩

variable {g' k' k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Y : w544855 g' k' Γ} {X : w544855 g k Γ}

theorem w352049 {φ : Hom Y X} (h : φ.v917309) : Function.Injective φ.real := by
  refine (injective_iff_map_eq_zero φ.real).2 fun a ha => ?_
  have key : ∀ b, sym a b = 0 := fun b => by rw [← h.isometry, ha]; simp [sym]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [sym, dotProduct, Pi.single_apply] using key (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using key (Pi.single i 1, 0)

end w333016

theorem v348889 : w695760 → w333016 := by
  intro cut g k Γ X G W ψ χ g' k' Y φ a b ν hψ w434349 hφ hν hsep hab
  classical
  obtain ⟨w757374, w618186⟩ := ψ.linear
  obtain ⟨w453705, w074086⟩ := φ.linear
  obtain ⟨w280932, w463126⟩ := χ.linear
  have w034423 := w333016.w658463 X.w499241
  have w397505 := w333016.w658463 Y.w499241
  have w188202 := w333016.w658463 W.w499241
  have full : (LinearMap.range φ.w129731).comap ψ.w129731 = ⊤ := by
    by_contra hU
    set U := (LinearMap.range φ.w129731).comap ψ.w129731 with w119769
    have sub : Submodule.span ℝ (v382633 '' (U : Set (w811617 (Fin g)))) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hu)
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨v382633 y, by rw [φ.w871221, hy, ψ.w871221]⟩)
    have hcx : v520048 X.Ω U := by
      intro v w573381 w hw
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 (sub w573381))
      obtain ⟨y', hy'⟩ := w397505.2 (Complex.I • w443008 Y.Ω y)
      refine w333016.w769568 ψ.w129731 ψ.real ψ.w871221 φ.w129731 φ.real φ.w871221 w y' (w188202.1 ?_)
      rw [w618186, hw, Matrix.mulVec_smul, ← w618186, ← hy, w074086, w074086, hy', Matrix.mulVec_smul]
    obtain ⟨w, -, hw⟩ := w595962.w544855.w030019.1 hab
    obtain ⟨x₀, y₀, h₀⟩ := w333016.w919977 ψ.w129731 ψ.real ψ.w871221 φ.w129731 φ.real
      φ.w871221 w (ν • a) b (by rw [map_nsmul, hw])
    have hE : ν • a - v382633 x₀ ∈ Submodule.span ℝ (v382633 '' (U : Set (w811617 (Fin g)))) := by
      refine w333016.w769568 ψ.w129731 ψ.real ψ.w871221 φ.w129731 φ.real φ.w871221 _ (b - v382633 y₀) ?_
      have e₁ : v382633 (ψ.w129731 x₀) = v382633 (φ.w129731 y₀) + v382633 w := by
        rw [← h₀]
        exact (congrArg v382633 (add_sub_cancel (φ.w129731 y₀) (ψ.w129731 x₀))).symm.trans
          (map_add w313896 (φ.w129731 y₀) (ψ.w129731 x₀ - φ.w129731 y₀))
      rw [map_sub, map_sub, map_nsmul, ψ.w871221, φ.w871221, e₁, hw]
      abel
    obtain ⟨m, hm, w874352⟩ := w663529.w876982 x₀
    have hν' : k * m * ν ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero X.ne_zero hm) hν
    obtain ⟨r, hr, w795422, F, hF0, hF, w307406⟩ := cut g k Γ X U (k * m * ν) hU hν' hcx
    refine hF0 (hsep r hr w795422 F hF ?_)
    rintro _ ⟨j, rfl⟩
    have w573381 : j • ((k * m) • (ν • a - v382633 x₀)) ∈ Submodule.span ℝ (v382633 '' (U : Set (w811617 (Fin g)))) :=
      zsmul_mem (nsmul_mem hE _) j
    refine w307406 (j • a) _ w573381 (w595962.w544855.w030019.2
      ⟨j • (k • (m • x₀)), zsmul_mem (X.exponent _ w874352) j, ?_⟩)
    have e : v382633 (j • (k • (m • x₀))) = j • (k • (m • v382633 x₀)) := by
      change w313896 _ = _
      rw [map_zsmul, map_nsmul, map_nsmul]
      rfl
    rw [e]
    module
  have w327451 : ∀ u, ∃ y, φ.w129731 y = ψ.w129731 u := fun u =>
    LinearMap.mem_range.1 (Submodule.mem_comap.1 (full.ge Submodule.mem_top))
  have w830234 : ∀ x, ∃ y, φ.real y = ψ.real x := by
    have hle : Submodule.span ℝ (Set.range v382633) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := w327451 u
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨v382633 y, by rw [φ.w871221, hy, ψ.w871221]⟩)
    exact fun x => LinearMap.mem_range.1 (Submodule.mem_comap.1 (hle (w333016.w855526.ge Submodule.mem_top)))
  have w801191 : Function.Injective w453705.mulVecLin := by
    intro z z' hz
    obtain ⟨y, rfl⟩ := w397505.2 z
    obtain ⟨y', rfl⟩ := w397505.2 z'
    simp only [Matrix.mulVecLin_apply, ← w074086] at hz
    rw [w333016.w352049 hφ (w188202.1 hz)]
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective w453705.mulVecLin (LinearMap.ker_eq_bot.2 w801191)
  have w610328 : ∀ z, LinearMap.toMatrix' P *ᵥ (w453705 *ᵥ z) = z := fun z => by
    rw [LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hP z
  refine ⟨LinearMap.toMatrix' P * w757374, k' • (w280932 * w453705), ?_, ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨x, rfl⟩ := w034423.2 v
    obtain ⟨y, hy⟩ := w830234 x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← w618186, ← hy, w074086,
      w610328, ← w074086, hy, ← w463126, w434349]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := w595962.w544855.w030019.1 hx
    obtain ⟨y, hy⟩ := w327451 u
    have hyL : y ∈ Y.lattice := hφ.reflects y (by rw [hy]; exact ψ.lattice u hu)
    obtain ⟨l, hl⟩ := w663529.w495393.1 (Y.le hyL)
    refine ⟨l, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← w618186, ψ.w871221, ← hy, ← φ.w871221, w074086, w610328, hl]
  · intro l
    obtain ⟨q, hq, w329053⟩ := w333016.w154198 l
    refine ⟨v382633 (χ.w129731 (φ.w129731 (k' • q))),
      w595962.w544855.w030019.2 ⟨_, χ.lattice _ (φ.lattice _ (Y.exponent q hq)), rfl⟩, ?_⟩
    have e : v382633 (k' • q) = k' • v382633 q := map_nsmul w313896 k' q
    rw [← χ.w871221, ← φ.w871221, e, map_nsmul, map_nsmul, w333016.w884063 X.w499241, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← w329053, ← w074086, ← w463126]

end w595962.v240081
