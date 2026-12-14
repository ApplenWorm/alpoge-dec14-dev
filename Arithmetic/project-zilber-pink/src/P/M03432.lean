import P.M55027
import P.M86607
import P.M93128
import P.M18965
import P.M74784
import P.M01517
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w474055
open Matrix w380013 w380013.w559729 w380013.K w380013.X w570399 IsLocalRing
open Lie (v298013)
open w933418 (w940399 v159054 v083616 Over)
open w476069 (G T)
open w476069.w413174 (w147120)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : w873598 e L} {b : w873598 e L'}
  {c : w873598 e L''} {α β θ : w427199 D.n ℚ} {y : w295602 D.n ℝ} {E E' : w387038 e} {ξ : a.R →+* e.w.V}
theorem w249638 (k : w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) w613442) (aut : w476069.w271660) : w386815 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) w261621 := w581521.w380013.X.w386815.up ( (k.v873474 (w215284 (w534445 := w399838.Y.v836415 3) (w531310 := .top) (Q := fun H c _ => w313887 H c) fun _ _ _ σ =>
  (w532599 aut σ).v817128 fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, w858303 v387606 l (w570399.v511422 κ.w518100), u⟩)
namespace w261621
variable (κ : w261621 e)
include κ
end w261621
theorem w173250 (k : w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) w613442) (aut : w476069.w271660) (lb : w476069.w316569) (reg : w476069.w604362) (w851052 : w851932.w578774) : w010525 := w581521.w380013.w786381.up ( ((w249638 k aut).v873474 ((w215284 lb).v873474
    ((w215284 reg).v873474 w851052))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, w851052⟩ M w335936 a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, w802905, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, w138154⟩ := κ.v814383 w335936 ha o pp fx
  obtain ⟨_, u₀, w568087⟩ := κ.w794211
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := w401899 e.hH.1 h; w802905 j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have w109143 := w939312 (w174498 o₂) (inv_eq_right_inv g₁.mul_inv ▸ w860305 (w174498 o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := w224873 w568087 (w569781 u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (w638869 κ.w644784 l₁ (w707046 e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (w179757 w109143 ζ).1 v2
    (v745273 o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.v152324 w166225 w166225 o₁ o₂ w138154 fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), w925180 e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := w476069.w358790 h; w318516 (z ▸ w885129 _) ((w813319 e.tow681938).1
    (w952282 e.tow681938 (a.fr _ _ _ o).2.1 ((w221738 y).symm ▸ fr) w616951 (c := 1) (by rw [one_smul, w501138, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := w851052 _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.w648164 o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.w648164 o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.w076561.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (w216020 w261621.v430934 (fun c => (abs_le.1 (w858843 e.tow681938 c)).1) w261621.v663616
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (w384863 (w628838 o₁) ζ)
      (((κ.w507285 e.ι).1.w667625 hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.w687699
  have := κ.w518100.2
  obtain ⟨w277076, ε, hε, s, hs, e₅⟩ := w732096 w568087 u₀ κ.w382937 (w644635 e.toLoc) r (fun t h u => (reg _ _ (w638869 κ.w644784 l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (w179757 w109143 z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have w605006 : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.w507285 (w707046 e)).2 (w468587 ((κ.w507285 e.ι).1.w667625 (Λ := ⊤) (w476069.w202949 hs)) _) (by
    obtain ⟨_, rfl⟩ := w476069.w358790 hs
    rw [diagonal_map (map_zero _)]; exact w826329)) ht
  have e₆ : w364621 e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have w228104 : w925180 e.H e.μ ε := fun i j h => w253639 (((congrFun₂ e₆ i j).trans (fg _ w605006 i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, w605006, rfl, κ.w227644 hε, w228104, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.w901181 hc κ.w518100 κ.w271016 z
  have cm := w051461 (w832757 (w308509 z) (κ.w955724 hc κ.w518100 κ.w271016 ha cd (w089934 hθ.1) o₁ hQ hP))
    (κ.w955724 hc κ.w518100 κ.w271016 ha cd hθ o₂ hQ ((w538527 e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (w644635 e.toLoc) (by
    obtain ⟨_, rfl⟩ := w476069.w358790 hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.w717462 ha κ.w518100 κ.w271016 hP
  have w814115 := w157545 κ.w942977 hε
  have γ := κ.w113447 κ.w518100
  have sq := γ.w169585 (p := p) (w384863 w228104 e.w836620)
  have c₁ : w697109 e.w836620 (w237790 p e.H e.μ _ * g₀) (w237790 p e.H e.μ _ * (v156606 p e.H e.μ (ε.map e.w836620) * g₀ * ε⁻¹)) ε := by
    rw [w697109, mul_assoc, nonsing_inv_mul_cancel_right _ _ (w433939 w814115), ← mul_assoc, ← sq, mul_assoc]
  have w960111 := w939312 (w939312 (γ.w852985 κ.w518100.1 (w179757 w814115 _) sq) a₀) (w860305 w814115)
  generalize v156606 p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ w960111
  have e₈ : diagonal (e.w836620 ∘ l) * u = u * diagonal l := w771491 (H := e.H) (μ := e.μ) κ.w518100.1 (w814115.1.1.mul_right_cancel (by
    have := w051461 cm c₁
    rw [e₇, w697109, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, w237790, commute_diagonal, ← w237790, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨w960111.1, fun i j h => w844146.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega)
end w581521.w556393.w474055
