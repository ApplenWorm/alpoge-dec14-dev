import P.M57127
import P.M86607
import P.M93128
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w101995
open Matrix w380013 w380013.K w380013.A w063846 MvPolynomial
open w933418 (w940399 v159054 v083616 w846758 w253276 w263970)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L M N d k : ℕ} {a a' : w873598 e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (w427199 D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : w427199 e.s.N B}
  {α : w427199 D.n ℚ} {y : w295602 D.n ℝ} {E E' : w387038 e} {κ : w427199 D.n (w119390 p)}
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : w427199 e.s.N P} (T : w253276 a a' 𝓗 B ι ι' ω ζ k c)
include T
end
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : w427199 e.s.N P)
end
variable {a a' : w873598 e (3 * M)} (w335936 : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include w335936 m m'
omit w335936 m m' in
theorem w574295 : w822996 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ w335936 _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := w884758 w335936 m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := w884758 w335936 m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    v784864 w335936 m m'⟩⟩
end w581521.w556393.w101995
