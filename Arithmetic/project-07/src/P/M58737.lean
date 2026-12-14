module
public import P.M43195
public import P.M32915

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open scoped Manifold Topology in
private theorem w355572 {D f g : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hf : MDiff f) (hg : MDiff g) (hfg : ∀ τ, D τ ≠ 0 → f τ = g τ) : f = g := by
  obtain ⟨τ₀, w242663⟩ := hD0
  have w000881 : ∀ᶠ z in 𝓝 τ₀, (f - g) z = 0 :=
    (hD.continuous.continuousAt.eventually_ne w242663).mono fun z hz =>
      sub_eq_zero.2 (hfg z hz)
  have h0 := UpperHalfPlane.eq_zero_of_frequently (hf.sub hg)
    (w000881.filter_mono nhdsWithin_le_nhds).frequently
  exact sub_eq_zero.1 h0

open scoped Manifold in
private theorem w536164 {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ => f (γ • τ) := by
  have h := hf.slash 0 (γ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ModularForm.SL_slash_def] at h
  simpa using h
theorem w694834 (hL : w286646) (hW : w341627) (hE : w032589) (hG : w673922) (hS : w786731) (w513829 : w207341) (hR : w964972) (w725057 : w871048) (hO : w828645) (hp : 1000 ≤ p) {a : ℕ → ℤ} (ha : w935909 1 1 w949631 (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (w605702 : ∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0) :
    ∃ G, w427299 G (w006719 lam) := by
  obtain ⟨D, G, hD, hD0, w378007, w868476, w432260, w707638, w232560, w286148, y₀, hy₀⟩ :=
    w511799 hL hW hE hG hS w513829 w725057 ha ha0 lam w605702
  obtain ⟨G', hG', hGG'⟩ :=
    w788613 hL hW hE hG hS w513829 hR w725057 hO hp hD hD0 w378007 w868476 w432260 w707638 w232560 w286148
  have hT : ∀ X τ, G' X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G' X τ := by
    intro X
    refine congrFun (w355572 (f := fun τ => G' X (ModularGroup.T • τ))
      (g := fun τ => ZMod.stdAddChar X.det * G' X τ) hD hD0
      (w536164 (hG' X) _) (mdifferentiable_const.mul (hG' X)) fun τ hτ => ?_)
    rw [hGG' X _ ((w432260 τ).1 hτ), hGG' X τ hτ, w232560 X τ hτ]
  have hper : ∀ X (τ : ℍ), G' X ((p : ℝ) +ᵥ τ) = G' X τ := by
    intro X τ
    have hn : ∀ n : ℕ, G' X ((n : ℝ) +ᵥ τ) = ZMod.stdAddChar X.det ^ n * G' X τ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_comm, add_vadd, ← UpperHalfPlane.modular_T_smul, hT, ih, pow_succ]
        ring
    rw [hn p, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul]
  refine ⟨G', fun X => ?_, fun m X hm => ?_, fun X => ?_⟩
  · refine w979185 (hG' X) (hper X) (y₀ := y₀) fun τ hτ => ?_
    obtain ⟨w512329, hsum⟩ := hy₀ τ hτ
    rw [hGG' X τ w512329]
    exact hsum X
  · have hmem : Finsupp.single (m, X) (1 : ℚ) ∈ w431246 p ⊔ w367238 p :=
      Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))
    simp [w006719, w605702 _ hmem]
  · open scoped Manifold in
    have hrhs : MDiff fun τ : ℍ => (τ : ℂ) ^ 2 *
        (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-w624301 X Y) * G' Y τ) := by
      refine (UpperHalfPlane.mdifferentiable_coe.pow 2).mul (mdifferentiable_const.mul ?_)
      have := MDifferentiable.sum (t := Finset.univ)
        (fun Y _ => mdifferentiable_const.mul (hG' Y) :
          ∀ Y ∈ Finset.univ, MDiff fun τ : ℍ => ZMod.stdAddChar (-w624301 X Y) * G' Y τ)
      convert this using 1
      funext τ
      simp
    refine congrFun (w355572 hD hD0 (w536164 (hG' X) _) hrhs
      fun τ hτ => ?_)
    rw [hGG' X _ ((w868476 τ).1 hτ), w707638 X τ hτ]
    congr 2
    exact Finset.sum_congr rfl fun Y _ => by rw [hGG' Y τ hτ]

end w387988
