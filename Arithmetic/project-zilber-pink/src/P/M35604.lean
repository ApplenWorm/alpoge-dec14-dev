import P.M55812
import P.M86607
import P.M32157
import P.M95365
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.Y
open Matrix K A MvPowerSeries IsLocalRing
open w559729 (w179757 w860305 w433939 w939312 w835229 w384863 w318516 v165967 w769529 w449680)
open w990750 hiding w993321
open w933418 (w940399 v159054 v083616 w289150)
abbrev w030765 {w185926 Sₜ} {Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop} (_ : w786381 w185926 Sₜ Q) {D : w063846} {C : D.v410370} {p : ℕ}
  [Fact p.Prime] (e : w579524 D C p) : Prop := Q e 0
abbrev w346580 {w185926 Sₜ} {Q : ∀ (_ : ℕ) {n l : ℕ}, w692049.w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop} (_ : w453426 w185926 Sₜ Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : w063846} {𝒞 : D.v410370} {p N N' m : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {P Q : w300491 e} {Λ : w476069.v574918 e.l} {h h' h₃ b : w427199 e.s.N e.K}
  {r : w682062 e.toLoc} {G G' Γ k k' : w427199 e.s.N (w413510 m e.W)} {G₀ γ : w427199 e.s.N e.W} {ε : w413510 m e.W →+* e.w.V} {φ : w413510 m e.W →+* w413510 m e.W}
variable (E : w199358 e) (w603763 : w300258)
include E
theorem w535271 {w120220 : w886833} (nb : w346580 w120220 e.toLoc) (Δ : v930162 Λ P) (φ i) : w373940 e.H Δ.a (e.v157470 Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, w207706, w816711⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.w332229
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.w836620 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (w219399 e u.1 f) (w499225 E Δ)
    ⟨1, (E.K Λ).v122109 o (w612098 v387606 E.v371353 o.pad.1) Δ.a.φ, (one_mul _).symm⟩ w207706 (w832757 w816711 ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (w244202 (w271016 E) (E.w644784.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
include w603763
theorem w039733 {w005201 : w303756} (w356495 : w346580 w005201 e.toLoc) (Δ : v930162 Λ P) (w247127 : e.w696482 Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.w660190 h₃ Δ.h)
    {G : w427199 e.s.N (w413510 1 e.W)} (wn : w102026 p e.H e.μ Λ G) (w : e.w696482 Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, w889322 p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ w568236 e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ w313887 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ w476069.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * w364621 e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, w624511⟩ := sl
  obtain ⟨j, w630743, rfl⟩ := E.w942977.1 s2
  have o := Δ.ok.1
  have w367541 : w364621 e j ∈ w476069.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (w364621 e j) (w884060 w.1), ← w624511]; exact mul_mem (w067874 e.hH.1 w.1).1 w247127.1
  have cm : w697109 e.w836620 (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := w663732 ((E.v745273 (w193338 w.1) w.2.2).1.mul_left_cancel (by
    have := w247127.2.2
    rw [w624511, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : w664428 p e.H Δ.a e.w836620 constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [v337716 w603763 v387606 (w499225 E Δ)]; exact (E.K Λ).v122109 o E.v592540 _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := w356495 Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.w857491.1 (w933866 E w603763) fb wn
    ⟨(E.v905798 (.id _) w630743).1.1, fun a b c => w888890 w367541 a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, w501625, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.v592540 y.1).2 Y y
  obtain ⟨_, w289932, w145921⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, w279399 E w603763 a1 ?_, w630743, w624511⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (w433939 y2), map_mul]
  exact mul_mem w367541 ((E.v905798 (.id _) (w289932.aut w145921 (w289932.w305471 w145921 y2 (E.w382937 ▸ w501625))).2).2.2 _)
theorem w726162 {w120220 : w886833} (nb : w346580 w120220 e.toLoc) {w005201 : w303756} (w356495 : w346580 w005201 e.toLoc) (w419095 : ∀ P Q : w300491 e, w625294 P Q → w625294 Q P) (Δ : v930162 Λ P)
    (m : w704268 P h b) (sl : e.w660190 h h₃) {G : w427199 e.s.N (w413510 1 e.W)} (wn : w102026 p e.H e.μ Λ G) (w : e.w696482 Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : w413510 Δ.m e.W →+* w413510 1 e.W) (κ : w427199 e.s.N (w413510 1 e.W)) (P' : w300491 e), w231902 e.H Λ κ ∧ w925180 e.H e.μ κ ∧ w313887 0 Λ κ ∧
      v974137 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ w625294 P P' ∧ P'.a ∈ w784683 D p 3 ∧ w196953 P' h₃ b ∧
      w854281 Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨w456038, s1, w247127⟩ := w332229 E w603763 w419095 Δ m
  obtain ⟨ξ, κ, Y, fa, y, w535702, w630743, w624511⟩ := w039733 (r := r) E w603763 w356495 Δ w247127 (w063916 (w032466 sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, w207706, w816711⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.w332229
  have o := Δ.ok.1
  have K := E.K Λ
  have w075445 : w231902 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := w603763 p 1 _ _ v387606 E.v204373 (w271016 E)
  have q := v337716 w603763 v387606 r.w857491.1
  have w002935 := w278907 K o (E.K ⊤) (w219399 e u.1 f) w075445 (w535271 E nb Δ φ) f2 w207706 w816711 le_top z.2.2.1 (z.2.1 _ r.w857491.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ w568236 e.H (v157470 Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, w803677 (pull K o (E.K ⊤) (w219399 e u.1 f) w075445 (w535271 E nb Δ φ) E.v592540 y.1 y) (v157470 Δ.c).φ (v157470 Δ.c).G⟩
  have w223984 := E.w305471 u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (w433939 (w179757 w075445 _)))
  obtain ⟨P', r', v⟩ := w496615 E.v371353 u (w078764.1 t.v269580) (w292559 e (h₃ * w364621 e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : w625294 P P' := E.trans n (w041526 r' (by
    rw [show w321856 e (Y'.map e.ι) = w292559 e (w364621 e Y') from rfl, ← map_mul (w292559 e), Matrix.mul_assoc, ← map_mul (w364621 e), e1, map_mul (w364621 e) (_ * _),
      ← Matrix.mul_assoc, ← w624511, map_mul (w292559 e)]
    exact u) v t)
  obtain ⟨y', a', E', s, w488808, on⟩ := w506488 v
  have w475049 : (κ * Δ.k.map ξ).map constantCoeff ∈ w476069.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (w433939 (E.v905798 (.id _) w223984).1), e1]
    exact mul_mem (mul_mem w630743 w456038) (E.v905798 (.id _) w223984).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, w535702, y.1, w018981 n' s, w488808, ?_, ⟨φ, f, w002935⟩, E', on, rfl⟩
  obtain ⟨-, w583709, F', w462446, w810668⟩ := w002935
  exact ⟨_, E.w942977.2 ⟨_, w475049, rfl⟩, w384863 (w384863 w583709 _) _, mul_mem (w193338 w.1) ((E.v905798 (.id _) w475049).2.2 _), Δ.c, _, w400288 v s, φ, _, f,
    w501676 w462446 _ q, w683317 w.2.2 (w796729 w810668 _ q)⟩
end w581521.w380013.Y
