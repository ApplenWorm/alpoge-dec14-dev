import P.M31363
import P.M22063
import P.M85531
import P.M46262

set_option autoImplicit false
noncomputable section
namespace w399838.w693945
open w581521 w248003
open w581521.Top (w976102 w488272)
open w926680 (v782114)
def w236842 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def w265926 {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
def w648853 {X : Prop} {α β γ : Type} {P : α → β → γ → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : w911996) (D D' : w063846) (U₀ : w508236 D.n) (w804857 : w508236 D'.n) (n f R : ℕ)

def w047042 := w236842 fun h : E.w722121 => h
def w702484 := w236842 fun h : w810138.w527224.w164138 => h
def w694372 := w236842 fun h => w209888.w543396.w937140 h n
def w529003 : Prop := ∀ n (ε : w427199 n ℂ), w236842 (fun h => B.w367289 h ε) (2 * n ^ 2)
def w020244 := w265926 fun h : w209888.w248785 S ∧ w976102 D => h.1 D h.2
def w789735 := w236842 fun h : w234091.w481345 => h D
def w134802 (r₀ : ℕ) [Fact r₀.Prime] := w648853 fun h : w293723.w021439 S ∧ w976102 D ∧ 2 < r₀ => h.1 D h.2.1 r₀ h.2.2
def w185776 (r₀ : ℕ) [Fact r₀.Prime] := w265926 fun h : w380013.w870567 S ∧ w280036 ∧ w976102 D ∧ Lie.v114827 D.L ∧ 2 < r₀ => h.1 h.2.1 D h.2.2.1 h.2.2.2.1 r₀ h.2.2.2.2
def w051129 (C : ℕ) : Prop := ∀ x ∈ D.X, ∃ γ ∈ D.w499190 3, ∀ U N, D.w496948 U (v089970 γ x) → D.v699124 U N →
  ∃ v, D.v547096 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ)
def w117227 : Prop := D.n ≤ R ∧ ∀ i j k, (D.L.c i j k).natAbs ≤ R
def v523025 : Prop := w524132 R ∧ (∃ c ≤ R, w047042 c) ∧ ∃ c ≤ R, w702484 c
structure w231743 : Prop where
  w996693 : w488272 D U₀
  sz : w117227 D R
  w457948 : (S.C D).r 3 ≤ R ∧ w123946 R ((S.C D).ζ 3)
  w444202 : ∃ c ≤ R, ∃ n ≤ R, w020244 S D c n
  w265582 : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ w398963 U₀ → w306800.w943200 D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, w123946 R ζ ∧ w134802 S D r₀ c c' ζ) ∧ (v782114 D → ∃ c, ∃ c' ≤ R, w185776 S D r₀ c c')
def w252188 : Prop := v782114 D ∧ (∃ c ≤ R, w789735 D c) ∧ (∃ C ≤ R, w051129 D C) ∧ ∃ c ≤ R, w694372 (1 + D.n + D.n) c

def w937508 := w236842 fun h : E.w370804 => h n
def w890140 (l : ℕ) [Fact l.Prime] := w236842 fun h : E.w488489 => h n l
def w313688 := w236842 fun h : w608183.w164138 => h n
def w300103 := w236842 fun h : E.w415104 S => h D
def w131672 := w236842 fun h : E.w101002 S => h D
def w024799 := w236842 fun h : w108477 => h
def w419452 (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) := w236842 fun h : w090718 => h κ l d s
def w394579 := w236842 fun h : w210422 S ∧ w976102 D ∧ w976102 D' => h.1 D D' h.2.1 h.2.2
def w742290 := w236842 fun h : w739779 => h D
def w288116 := w648853 fun h : w022171 S ∧ w488272 D U₀ => h.1 D U₀ h.2
def w146363 := w236842 fun h : w191386 => h D
def w886181 := w236842 fun h : w802107 => h D
def w138110 := w265926 fun h : w510712 S ∧ w488272 D U₀ ∧ v782114 D => h.1 D U₀ h.2.1 h.2.2
def w131293 := w236842 fun h : v855993 => h n
def w561236 := w236842 fun h : w878625 => h D
def w465622 := w236842 fun h : w794137 => h D
def w108389 := w236842 fun h : w248003.w943397 S => h D
def w017693 := w236842 fun h : w248003.w164138 S => h f D
def w902182 := w236842 fun h : w894110 S => h D' D

def w778508 := w236842 fun h : w209888.w588463 S ∧ w488272 D U₀ => h.1 D U₀ h.2
def w099383 := w236842 fun h : w209888.w262011 S ∧ w488272 D U₀ ∧ v782114 D ∧ w488272 D' w804857 => h.1 f D U₀ D' w804857 h.2.1 h.2.2.1 h.2.2.2
def w106253 : Prop := ∀ D U₀ R, v523025 R → w231743 S D U₀ R → ∃ c ≤ A 300 R, w778508 S D U₀ c
def w953386 : Prop := ∀ D D' U₀ w804857 f R, v523025 R → w231743 S D U₀ R → w252188 D R → w231743 S D' w804857 R → f ≤ R → ∃ c ≤ A 300 R, w099383 S D D' U₀ w804857 f c
def w060631 : Prop := F.w249175 → F.w311857 → F.w814132 → F.w997614 → w883958 → w112019 → w234091.w481345 → w293723.w435401 → w810138.w527224.w248785 → w529003 →
  ∀ S, w209888.Ext S → w209888.w275183 S → w209888.w101737 → w106253 S ∧ w953386 S
end w399838.w693945
