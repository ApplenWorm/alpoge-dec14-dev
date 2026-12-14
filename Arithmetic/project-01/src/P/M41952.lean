import P.M61882
import P.M76701
import P.M61083

namespace w595962

open w807688 w242173.K CategoryTheory AlgebraicGeometry Matrix

variable {K : w870640} {A A' : w589644 K} {e : w340002 →+* ℂ} {g k : ℕ} {ι : Type}

private theorem w874488.w564361 (c : w874488 A.X ι) {σ U} {t : Fin g → _} {u : _ →+ w300491 A σ}
    (x : w236420 (U := U) t u) {y : (Fin g → ℂ) → ι → ℂ} (hy : Continuous y) (y₀ : ∀ z, y z ≠ 0) {D} (hD : Dense D)
    (h : ∀ z ∈ D, c.w375031 (u z).v207258 (y z)) (z : Fin g → ℂ) : c.w375031 (u z).v207258 (y z) := by
  let c' : w123946.v209447 A.X ι :=
    { U := c.domain, t := c.ratio, w255389 := c.affine, cover := c.cover, one := c.w614925, inf := c.inf_eq,
      mul := c.ratio_mul, gen := c.generate }
  obtain ⟨-, j, hj, -⟩ := c'.w360555 (u z).v207258
  have key (i) : y z i = y z j * ev (u z).v207258 (c.domain j) (c.ratio j i) := by
    obtain ⟨o, d⟩ := x.w499379 (c.domain j) (c.ratio j i)
    refine Set.EqOn.of_subset_closure (f := fun w => y w i)
      (g := fun w => y w j * ev (u w).v207258 (c.domain j) (c.ratio j i)) (fun w hw => ?_) (by fun_prop)
      (((continuous_apply j).comp hy).continuousOn.mul d.continuousOn) Set.inter_subset_left
      (hD.open_subset_closure_inter o) hj
    obtain ⟨k₁, k₂⟩ := w123946.v209447.w588642.w667821 c' (h w hw.2) j
    exact k₂ (k₁.1 hw.1) i
  exact ⟨j, hj, Ne.isUnit fun n => y₀ z (funext fun i => by rw [key, n, zero_mul, Pi.zero_apply]), key⟩

private theorem w683817.v103658 (F : w683817 A e g) :
    DenseRange fun q : v589840 g → ℚ => F.period *ᵥ fun i => (q i : ℂ) :=
  F.w154870.2.2.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)) (by fun_prop)

variable [NumberField K]

open private w683817.w474459 w836993.v157865 w683817.w010000
  from P.M10231 in
private theorem w683817.w332316 (F : w683817 A e g) (F' : w683817 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : v419327 K) (P : w207321 A) (P' : w207321 A') z w, IsOfFinAddOrder P → w300491.map A e rfl P = F.exp z →
      w300491.map A' e rfl P' = F'.exp (T z) → w300491.map A e rfl (s • P) = F.exp w → w300491.map A' e rfl (s • P') = F'.exp (T w)) :
    ∃ f : A.X ≅ A'.X, ∀ q : v589840 g → ℚ, (F.exp (F.period *ᵥ fun i => (q i : ℂ))).v207258 ≫ f.hom.left =
      (F'.exp (T (F.period *ᵥ fun i => (q i : ℂ)))).v207258 := by
  obtain ⟨a, ha⟩ := w683817.w474459 F F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := w683817.w474459 F' F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (w836993.v157865 F.w154870 ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (w072622 F.w154870 F'.w154870).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.w546581 F' linear
  have value : ∀ q, w300491.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (w300491.map A' e rfl : w207321 A' →+ _) := v790910.w350878 (w357067.w664428.w321856 A') e rfl
  obtain ⟨f, ψ, hf, hψ⟩ := (w842965 K A A' e g F F' a linear).2 unit fun s =>
    (w683817.w951574 hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.w151986 s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (w683817.w010000 F N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  refine ⟨f, fun q => ?_⟩
  rw [← value, ← F.map_torsion, hφ, ← hψ]
  exact (Category.assoc _ _ _).trans
    (congrArg (w756521 e ≫ ·) (congrArg CommaMorphism.left (hf (F.torsion q))).symm)

open private w874488.v663963 w874488.w859746 from P.M10231 in
private theorem w683817.v372544.w465219 [Fintype ι] {F : w683817 A e g} {X : v748001 g k _ _}
    (cover : F.v372544 X) {ψ : ι → V (Fin g) → ℂ} (s : X.w528823 ψ)
    (w363672 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ c : w874488 A.X ι, ∀ a, c.w375031 (X.map a).v207258 fun i => ψ i (16 • a) := by
  obtain ⟨f, Λ, h⟩ := s.w039242
  have tor := h.tor (e := e) w363672
  obtain ⟨B, c, u, hu⟩ := tor.w493826 K fun σ hσ =>
    h.w998937 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((w700985 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩
  obtain ⟨N, N₀, hN⟩ := cover.1
  obtain ⟨P, hP⟩ := X.w499241.w867373
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have val (z) : F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (L.symm z) := (hT _).trans (congrArg u (by simp))
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (w443008 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (val _).trans (congrArg u (L.symm_apply_apply _))⟩
  obtain ⟨φ, hφ⟩ := F.w332316 F' (L.symm.trans T.symm.toLinearEquiv) (fun z => by
    obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _) fun γ Q Q' z w fin hQ hQ' hw => by
      obtain ⟨a, ha, ha'⟩ := rep z
      obtain ⟨b, hb, hb'⟩ := rep w
      obtain ⟨σ, hσ⟩ := w239205.T.w141057 e γ.1
      obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
      rw [hb']
      refine (hu.w670872 (g := γ) hσ (hQ'.trans ha') _).2 (h.v251235 s
        (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
        (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) ?_)
      rw [← ha, ← hb, ← hQ, ← hw]
      exact cover.w683870 hσ Q
  let c' : w874488 B.X ι := ⟨c.U, c.t, c.w255389, c.cover, c.one, c.inf, c.mul, c.gen⟩
  have all := (w874488.v663963 c' φ).w564361 F.w930496 (y := fun z => f (L.symm z))
    (h.embeds.differentiable.continuous.comp L.symm.toLinearMap.continuous_of_finiteDimensional)
    (fun z => h.embeds.ne_zero _) F.v103658 (by
      rintro _ ⟨q, rfl⟩
      rw [w874488.w859746, hφ, val]
      exact hu.co _)
  refine ⟨w874488.v663963 c' φ, fun a => ?_⟩
  obtain ⟨d, d₀, hd⟩ := h.value a
  have := all (L (w443008 X.Ω a))
  rw [L.symm_apply_apply, hd, w874488.w859746] at this
  rw [hN, w874488.w859746]
  exact (w123946.v209447.w588642.smul c this).2 ⟨(Units.mk0 d d₀)⁻¹, (inv_smul_smul₀ d₀ _).symm⟩

theorem w823400 : w211150 := by
  rintro K _ A e g F χ E k _ hχ hE k₀ inv N₀ ⟨n, rfl⟩
  have n₀ : n ≠ 0 := right_ne_zero_of_mul N₀
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨X, ⟨L, L₀, hL⟩, act⟩ := F.w575774 hχ hE k₀ inv
  obtain ⟨Y, w976298, hact, hY⟩ := X.w666821 n₀
  have cover : F.v372544 Y := ⟨⟨((n : ℝ)⁻¹ : ℝ) • L, by rw [det_smul_of_tower]; simp [L₀, n₀], fun a => by
    rw [hY, hL, w976298, w371225, mulVec_smul, smul_mulVec]
    rfl⟩, hact ▸ act⟩
  have M₀ : 16 * (k * n) * (k * n) ≠ 0 := by positivity
  obtain ⟨B, κ, ω, w568087, split, low⟩ := cover.w452641 M₀ (dvd_mul_right _ _)
  obtain ⟨m, -, ψ, s, hψ⟩ := v748001.w401965 M₀ dvd_rfl split w568087 (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨c, hc⟩ := cover.w465219 s fun i => (hψ i).w363672
  obtain ⟨ker, exp⟩ := X.w517974 (u := fun z => F.exp (L *ᵥ z)) hL
  have up (x : V (Fin g)) : Y.map (n • x) = F.exp (L *ᵥ w443008 X.Ω x) := by
    rw [hY, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ r₀, hL]
  have level (x : V (Fin g)) : 16 • n • x = ((16 * n : ℕ) : ℝ) • x := by rw [Nat.cast_smul_eq_nsmul, mul_smul]
  refine ⟨m, ⟨⟨F.w667821, F.parameter, F.exp, X.Ω, L, c, fun l x => ψ l (((16 * n : ℕ) : ℝ) • x), F.dim_eq, F.w930496,
    X.w499241, L₀, k₀, ker, exp, fun l => ?_, fun l x hx => funext fun y => ?_, fun b => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨f, hf, val⟩ := (s.isTheta l).1
    refine ⟨fun z => f (((16 * n : ℕ) : ℂ) • z), by fun_prop, fun x => ?_⟩
    simp only [val, w976298, Prod.smul_fst, w024670, w371225, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_natCast]
    congr 2
    push_cast
    ring
  · have := congrFun ((s.isTheta l).2 _ ((up x).trans hx)) (((16 * n : ℕ) : ℝ) • y)
    rw [← this, level, v159054, v159054, smul_add, w767514, w314944]
    congr 2
    push_cast
    ring
  · obtain ⟨v, w573381⟩ := s.w489998 (t := v749107 b) fun y hy => by
      obtain ⟨l, hl⟩ := X.integral _ ((hY y).symm.trans hy)
      rw [(inv_smul_eq_iff₀ r₀).1 hl, w561525.w971033, smul_smul, w767514, w314944, w684247]
      generalize (w561525.up b).1 ⬝ᵥ l.2 - (w561525.up b).2 ⬝ᵥ l.1 = z
      exact ⟨z, by push_cast; field_simp⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, funext fun x => ?_⟩
    rw [w791820 X.w499241, ← w976298, w573381, Finset.sum_apply]
    rfl
  · have := hc (n • x)
    rwa [up, level] at this

end w595962
