import P.M23441
import P.M86607
import P.M76979
import P.M75325
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150 Over)
section
variable {n l p : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : w427199 n A}
end
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p}
theorem w445209 (k : w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) w613442) (w105050 : w300258) (w005201 : w303756) : w386815 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) w484388 := w581521.w380013.X.w386815.up ( (k.v873474 ((w919610 w005201).v873474 (w919610 (w741141 w105050)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, w105050, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.w518100 s).2.2 1 _ _ _ _ r.w857491.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩)
variable {L L' N d : ℕ} {r : w682062 e.toLoc} {𝔞 : w691908 r N} {P P' Q Q' : w300491 e}
namespace w484388
variable (κ : w484388 e)
include κ
section
variable {a : w289150 e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : w427199 e.s.N (w413510 1 e.W)} {f : a.R →+* w413510 1 e.W}
include ha
end
variable {a a' c : w289150 e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem w896976 (w292812 : w491688 (rfl : w899183 = w386815 (w185926 := _) (Sₜ := _) _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.w662836 (e.ι.comp x'') Q.y E) (s : 𝔞.v155653 a a' x (x''.comp η) P Q) : 𝔞.v155653 a c x x'' P Q := by
  obtain ⟨ha, ha', w717005, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have w166225 := dvd_mul_right 3 L
  have wn := w215020 (κ.w348426 r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have w042989 := w926592 F' constantCoeff (w824616 r)
  rw [e'] at w042989 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.w668957 (r := r) hc wn ((κ.w056275 hc κ.w518100 κ.w271016 ha' c1 w150567 o).2 w042989)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.w668957 ha' wn w042989).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.w212416 hc κ.pS (κ.w697152 r) ha' c1 w150567 o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (w308509 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.v592540 r.w318654.1
  obtain ⟨z, m, rfl⟩ := κ.w448990 hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.w649965 hc pd m
  obtain rfl := κ.w869118 ha' pd (t (.id _)).1 (κ.w714372 hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.w919447 ha T.1 hs
  refine ⟨ha, hc, w717005, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ w120384 κ.v371353 w166225 w166225 o w W'⟩, z, Y₁, t₁,
    w292812 L cp a ha _ _ _ (w318654 r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.v780494 hc w pd m) ?_⟩
  convert ψ using 1
  have i := w137143 (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (w308509 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end w484388
end w581521.w380013.X
