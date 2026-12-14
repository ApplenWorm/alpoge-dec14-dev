import P.M71912
import P.M76765
import P.M06019
import P.M96860
import P.M63005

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
variable (e) in
structure w261621 : Prop extends w613442 e where
  w794211 : ∃ c, IsUnit (c.factorial : e.W) ∧ w313887 e.H c
theorem w776711 (k : w820043 w613442) (aut : w476069.w781405) : w820043 w261621 := (k.v873474 (w688903 (Q := fun H c _ => w313887 H c) fun _ _ _ σ =>
  (w794211 aut σ).imp fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, w858303 v387606 l (w570399.v511422 κ.w518100), u⟩
variable (e) in
abbrev w707046 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem w253639 : Function.Injective (w707046 e) := e.w.V.subtype_injective.comp (w644635 e.toLoc)
theorem w014189 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : w364621 e (g * h) = w364621 e g * w364621 e h :=
  Matrix.map_mul (f := w707046 e)
theorem w243675 : w364621 e (1 : w397618 e) = 1 := w823280 (w707046 e)
theorem w538527 {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => w644635 e.toLoc (DFunLike.congr_fun h r)
theorem w166225 : 3 ∣ 3 * M := dvd_mul_right 3 M
namespace w261621
variable (κ : w261621 e)
include κ
theorem w507285 (j : e.W →+* A) : w476069.w753623 e.H A ∧ w476069.v011509.w112899 e.H A := let ⟨_, u, k⟩ := κ.w794211; k.w858857 A (w569781 u j)
theorem w942977 : w476069.w161820 e.H e.W := (κ.w507285 (.id _)).1.tow161820
theorem v271234 : w476069.w161820 e.H ℂ := (κ.w507285 (w707046 e)).1.tow161820
theorem w227644 {g : w397618 e} (h : g ∈ G e.H ⊤ ⊤) : w060560 e.H g := ⟨κ.w942977.w667625 h, fun _ _ f => w147120 f κ.w942977.two (fun _ _ => trivial) h⟩
theorem v807956 {g : w397618 e} (a : v298013 e.H.L g) (h : w364621 e g ∈ G e.H ⊤ ⊤) : g ∈ G e.H ⊤ ⊤ := let ⟨_, u, k⟩ := κ.w794211; k.loc _ u g a ℂ (w707046 e) h
theorem w382937 : (w584435 p e.W).IsMaximal := show (Ideal.span _).IsMaximal from κ.w894606 ▸ maximalIdeal.isMaximal e.W
theorem w687699 : ∃ ρ : e.w.V →+* e.W ⧸ w584435 p e.W, ρ.comp e.ι = Ideal.Quotient.mk _ := by
  let ε := RingEquiv.ofBijective (Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.v387518.ge) ⟨Ideal.quotientMap_injective' κ.v387518.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.w644784.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((X.w382937 _ _).2 t)).symm⟩⟩
  exact ⟨ε.symm.toRingHom.comp (Ideal.Quotient.mk _), RingHom.ext fun w => ε.symm_apply_apply (Ideal.Quotient.mk _ w)⟩
theorem comp (l : 3 ∣ L) (l' : 3 ∣ L') (hb : b ∈ e.𝒜 L') {η g η' g'} (o : Over a b η g α) (o' : Over b c η' g' β) :
    Over a c (η.comp η') (Units.map η.mapMatrix.toMonoidHom g' * g) (β * α) := by
  obtain ⟨φ, f⟩ := w990750.w305302 e hb
  have := a.w619158
  refine ⟨fun i => ?_, (w813319 e.tow681938).2 (w318516 (w384863 (w628838 o') η) (w628838 o)), fun v => (one_smul _ _).trans
    (e.hH.2.1 ▸ (w939312 (w179757 (w174498 o') η) (w174498 o)).1.2 v), fun x y E h => ?_⟩
  · have h := w581521.w568236.w126605 (w848484 o (.id _) φ i) ((w581521.w568236.w254398 (w990750.w219399 e hb f)).w933898 (x := η)
      (Ideal.mem_span_singleton_self (p : a.R)) (w848484 o' φ (.id _)) (a.d i))
    rw [w373940, e.hH.2.1] at h
    simp only [w579524.v157470, RingHom.id_apply, v714144] at h
    exact h
  obtain ⟨E₁, u, v⟩ := w121208 κ.v371353 l o h
  obtain ⟨E₂, u', v'⟩ := w121208 κ.v371353 l' o' u
  refine ⟨E, E₂, h, w354353 β α y ▸ u', ?_⟩
  rw [Nat.cast_one, one_smul, w728465, ← Matrix.mul_assoc, v', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
  exact congrArg (· * E) (Matrix.map_mul (f := e.w.V.subtype.comp x) (L := g'.1.map η)).symm
theorem v814383 {a : w873598 e (3 * M)} {ξ} (w335936 : M.Coprime p) (ha : a ∈ e.𝒜 _) (o : a.w662836 ξ y E) (h : v747052 D p θ) (f : v159054 θ y = y) :
    ∃ M', M'.Coprime p ∧ ∃ c ∈ e.𝒜 (3 * M'), ∃ η g η' g' ζ E', Over c a η g 1 ∧ Over c a η' g' θ ∧ RingHom.comp ζ η = ξ ∧
      RingHom.comp ζ η' = ξ ∧ c.w662836 ζ y E' := by
  obtain ⟨d, cd, h⟩ := h
  obtain ⟨a₁, m₁, x₁, η₁, g₁, E₁, u₁, v₁, o₁⟩ := w548916 ha (mul_assoc 3 M _).symm w335936 cd (w089934 h.1) (w035550 o) ((w221738 y).symm ▸ o)
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, w188269, v₂, o₂⟩ := w548916 ha (mul_assoc 3 M _).symm w335936 cd h (w035550 o) (f.symm ▸ o)
  obtain ⟨c, m, η, η', g, g', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.w369873.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ w188269
  exact ⟨_, w335936.mul_left (cd.pow_left 2), c, m, _, _, _, _, ζ, E', mul_one (1 : w427199 D.n ℚ) ▸ κ.comp w166225 w166225 m₁ w₁ o₁,
    mul_one θ ▸ κ.comp w166225 w166225 m₂ w₂ o₂, v₁, v₂, w⟩
theorem v152324 (l : 3 ∣ L) (l' : 3 ∣ L') {η g η' g'} (o : Over a b η g 1) (o' : Over a b η' g' θ) (u : a.w662836 ξ y E) (f : v159054 θ y = y)
    (h : ξ.comp η' = ξ.comp η) (v : b.w662836 (ξ.comp η) y E') : E' * v083616 θ = ((g'.1 * g⁻¹.1).map ξ).map e.w.V.subtype * E' := by
  obtain ⟨E₂, s, t⟩ := w121208 κ.v371353 l o' u
  rw [f, h] at s
  rw [← w918133 κ.v371353 l' v s, t, w918133 κ.v371353 l' (w463428 κ.v371353 l o u) s, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
    Units.inv_mul_cancel_right]
omit κ in
theorem v663616 (i) : i ∈ Set.range (fun j => (e.s.low j).1) ↔ e.H.wt i ⬝ᵥ e.μ = -1 := by
  have := e.hH.2.2 i
  refine ⟨fun ⟨j, h⟩ => ?_, fun h => ⟨e.s.low.symm ⟨i, Fin.ext (by show _ = 0; omega)⟩, by simp⟩⟩
  rw [show e.s.w i = 0 from h ▸ (e.s.low j).2] at this
  exact eq_neg_of_add_eq_zero_left this
omit κ in
theorem v430934 : Function.Injective fun j => (e.s.low j).1 := Subtype.val_injective.comp e.s.low.injective
theorem w648164 {η g} (o : Over a b η g α) : (of fun i j => a.d i (η (b.t j))) * (of fun i j => b.A i (e.s.low j).1).map η =
    (of fun i j => a.A i (e.s.low j).1) * (g.1.submatrix (fun j => (e.s.low j).1) fun j => (e.s.low j).1)ᵀ := Matrix.ext fun i j => by
  have : (∑ r, a.d i (η (b.t r)) • fun c => η (b.A r c)) _ = (g.1 *ᵥ ∑ r, a.d i (a.t r) • fun c => a.A r c) _ :=
    w076561 (κ.w113447 ⟨a.w589363, a.w619158⟩) (w848484 o (.id _) (.id _) i) (w174498 o).1 (w628838 o) ((v663616 _).1 ⟨j, rfl⟩)
  rw [v714144, Finset.sum_apply] at this
  exact this.trans ((w489325 v430934 (fun c => (abs_le.1 (w858843 e.tow681938 c)).1) v663616 (w628838 o) _ j).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
end w261621

theorem w657326 (k : w820043 w613442) (aut : w476069.w781405) (lb : w476069.w741524) (reg : w476069.w672629) (w851052 : w851932.w850733) : w779700 := ((w776711 k aut).v873474 ((w688903 lb).v873474
    ((w688903 reg).v873474 w851052))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, w851052⟩ M w335936 a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, w802905, pm⟩ => by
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
  rw [sub_dotProduct]; omega

end w581521.w556393.w474055
