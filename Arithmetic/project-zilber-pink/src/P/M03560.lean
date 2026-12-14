import P.M29692
import P.M86607
import P.M09274
import P.M26411
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.N
open Matrix w380013 w380013.w559729 w380013.K w380013.A
open w063846 hiding mk
open w933418 (w940399 v159054 v083616 Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)
section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : w798693 p W m} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {g g' G G' : w427199 n A}
end
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : w873598 e L} {b b' : w873598 e L'} {c : w873598 e L''}
  {α α' β β' : w427199 D.n ℚ} {U : w110935 e} {A : Type} [CommRing A] {y y' y'' : w295602 D.n ℝ} {k k' : w427199 D.n (w119390 p)} {E E' : w387038 e}
  {ξ : a.R →+* e.w.V} {w005195 : a'.R →+* e.w.V} {Γ : w427199 e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R}
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
variable (κ : X.w613442 e) (w166225 : 3 ∣ L)
include κ w166225
omit w166225
variable (ha : a ∈ e.𝒜 L)
include ha
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (w694113 : w258687) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : w427199 e.s.N U.S}
include ha' hb' w694113 w166225
omit κ ha hb ha' hb' w694113 w166225
theorem w726224 (w644784 : w460388) (w910061 : w748115) (e1 : w842124) (e2 : w914625) (w694113 : w258687) (w763651 : w937554) (w227681 : w153586) : w220994 := w581521.w380013.w786381.up (
  (((w422338 w644784).v873474 (Q := fun {D _ _ _} _ => w581521.E.w102596 D) (w844077 fun D _ _ _ e s _ => (w763651 D _ s e.w641148).1)).v873474 w227681).mono
    fun {D _ p _} e ⟨⟨κ, w597550⟩, w227681⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', w576969, h'⟩ r r'
      M w335936 a ha a' ha' ξ w005195 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ w940399 D D d β ∧ w940399 D D d β' :=
    ⟨_, cd.mul_left w576969, X.w514161 h h'.1, mul_comm d' d ▸ X.w514161 h' h.1⟩
  obtain ⟨L, w809109, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (w335936.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← w354353, r, w354353] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, w518282 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := w511153 κ (ξ := z.comp x) hb ha w335936 cd h w809109 l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := w511153 κ (ξ := z.comp x') hb' ha' w335936 cd h' w809109 l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, w293545, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : w110935 e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      w954675 U T π ∧ T.w806956 ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, w456038, rfl, rfl⟩ := ext κ m hb o w910061 e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, w293545, w475049, rfl, rfl⟩ := ext κ m' hb' o' w910061 e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, w293545, congrArg π.comp w456038.symm, w475049.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.w380327 := (hm.w403562 w).symm.trans s
  have fa := (w227681 M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change w279396 e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have w166225 := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.w399798 w809109))
  obtain ⟨_, w368920, k, fa⟩ := w655517 κ w166225 m hb m' hb' w694113 (dvd_mul_right _ _) o o' w293545 fa fun z j =>
    ⟨w895681 κ m e1 e2 w694113 w293545 s v z j, w895681 κ m' e1 e2 w694113 w293545 s v' z j⟩
  have t := w497020 κ w166225 o o' (dvd_mul_right _ _) v v' t w608540 (v817012 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (w227681 L w809109 c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (v762676 s)
  obtain ⟨_, e', t', -⟩ := w518415 t' v v'
  obtain rfl := w255494 κ w166225 w597550 t t' e'
  obtain ⟨_, _, fa⟩ := w234668 κ w166225 m ha m' ha' w694113 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, w829639 κ w166225 cd l' h h' q q' r r' t w608540 (v817012 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩)
end w581521.w556393.N
