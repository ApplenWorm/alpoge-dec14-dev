import P.M16444
import P.M55320
import P.M25263
import P.M80413
import P.M53917

set_option autoImplicit false
noncomputable section
namespace w399838.w814828
open Matrix w581521 w581521.w380013 w399838.w693945 NumberField
open w581521.w692049 (w793557)
variable (S : w911996) (D : w063846) (R : ℕ)
def w022118 := w236842 fun h : w209888.w933428 S ∧ w926680.v782114 D => h.1 D h.2
def w327415 := w236842 fun h : w209888.w238320 ∧ w926680.v782114 D => h.1 D h.2
def w955004 (k : ℕ) := w236842 fun h : H.w876214 ∧ ∀ i, D.w387038 3 k fun y => (S.C D).θ 3 y i => h.1 D _ k h.2
def w628305 : Prop := ∃ (g : w837581 D (S.C D)) (ζ : ℂ), w413139 R g ∧ w123946 R ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : w793557 p), R < p → w293723.w686899 v → v.σ ζ = ζ → ∃ e : w579524 D (S.C D) p, e.v = v ∧ e.tow837581 = g
structure w231743 : Prop where
  abs : v523025 R
  env : w628305 S D R
  w882505 : w123946 R ((S.C D).ζ 3)
  w190975 : w926680.v782114 D → (∃ c ≤ R, w022118 S D c) ∧ (∃ c ≤ R, w327415 D c) ∧ (∃ c ≤ R, v683949.w692142 S D c) ∧
    ∀ k, (∀ i, D.w387038 3 k fun y => (S.C D).θ 3 y i) → ∃ ζ, w123946 R ζ ∧ w955004 S D k ζ
def w196070 : Prop := w435519.w632332 → ∀ S D R (r₀ : ℕ) [Fact r₀.Prime], Top.w976102 D → w231743 S D R → 2 < r₀ → r₀ ≤ R → v426013 S D (ack 8 R) r₀

def w915926 : Prop := ∀ (s : w681938) R, w524132 R → v721114 s.s.L R → ∀ a, ∃ c ≤ A 9 R, w236842 (fun h : w438664.w928783 => h s a) c
def w169441 : Prop := ∀ (s : w681938) R, w524132 R → v721114 s.s.L R → ∃ c ≤ A 9 R, ∃ r ≤ A 9 R, w265926 (fun h : w438664.w102575 => h s) c r
def w567312 : Prop := ∀ d J R, w524132 R → d ≤ R → J ≤ R → ∃ c ≤ A 9 R, w236842 (fun h : w438664.w883935 => h d J) c
def w731320 : Prop := ∀ n R, w524132 R → n ≤ R → ∃ c ≤ A 9 R, w236842 (fun h : w438664.w511138 => h n) c
def w994463 : Prop := ∀ n l (H : w692049.w555103 n l) (σ : w476069.Std H) R, w524132 R → v721114 H.L R → ∃ N ≤ A 9 R, w236842 (fun h : w983227 => h n l H σ) N
def w134636 : Prop := ∀ S D R (a : Top.w976102 D) (b : Lie.v114827 D.L), w231743 S D R → ∃ c ≤ A 30 R, w236842 (fun h : w231710 S => h D a b) c

end w399838.w814828
