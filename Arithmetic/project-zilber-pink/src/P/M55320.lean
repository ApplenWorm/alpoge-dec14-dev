import P.M19091
import P.M64508
import P.M86979
import P.M20025
import P.M79938
import P.M35247

set_option autoImplicit false
noncomputable section
namespace w399838.v683949
open w581521 w693945 w764516 Matrix
open w581521.Top (w488272)
open w926680 (v782114)
abbrev w597595 (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c
variable (S : w911996) (D D' : w063846) (U₀ : w508236 D.n) (w804857 : w508236 D'.n) (n s a R : ℕ)

def w188519 := w236842 fun h : w209888.w822534 => h n
def w212635 := w236842 fun h : w209888.w473236 => h n
def w254755 := w236842 fun h : w209888.w687506 => h n
def w373791 := w236842 fun h : w209888.w766726 => h n
def w531565 := w236842 fun h : w209888.w711653 => h n s
def w607671 := w236842 fun _ : True => w234091.w475849.v569334 n
def w598314 := w236842 fun h : w209888.w220970 => h D
def w201855 := w236842 fun h : w209888.w102403 => h D
def w787102 := w236842 fun h : w209888.w493627 => h D
def w307659 := w236842 fun h : w209888.w069435 S => h D
def w409214 := w236842 fun h : w209888.w044606 S => h D
def w930006 := w236842 fun h : w209888.w262085 ∧ v782114 D => h.1 D h.2
def w327415 := w236842 fun h : w209888.w238320 ∧ v782114 D => h.1 D h.2
def w897115 := w236842 fun h : w209888.w169845 S ∧ v782114 D => h.1 D h.2
def w022118 := w236842 fun h : w209888.w933428 S ∧ v782114 D => h.1 D h.2
def w828467 := w236842 fun h : w209888.w209483 S ∧ v782114 D => h.1 D h.2
def w739612 := w236842 fun h : w209888.w007594 S ∧ v782114 D => h.1 D h.2
def w957135 := w236842 fun h : w608183.w096297 ∧ W.v699051 D => h.1 D h.2
def w659573 := w236842 fun h : w608183.w339430 ∧ W.v699051 D => h.1 D h.2 n
def w057774 := w265926 fun h : w209888.w795634 ∧ W.v699051 D => h.1 D h.2
def w897510 := w236842 fun h : w926680.w181703 => h n
def w541095 := w236842 fun h : w926680.w786125 => h n
def w413900 := w236842 fun h : w926680.w484133 => h n
def w138125 := w236842 fun h : W.w411425 => h n
def w266818 := w236842 fun h : w873567.w098713 S => h n
def w754807 := w236842 fun h : w873567.w265044 S ∧ v782114 D ∧ w612598.w851393 (S.C D) => h.1 D h.2.1 h.2.2 n
def w191720 := w236842 fun h : w209888.w448263 S ∧ v782114 D => h.1 D h.2 n
def w803234 (j : ℕ) := w236842 fun h : w236842 (fun h : w209888.w811879 ∧ v782114 D => h.1 D D' h.2) n => h j
def w981233 := w236842 fun h : w209888.w282952 S ∧ w488272 D U₀ ∧ v782114 D ∧ w488272 D' w804857 => h.1 D U₀ D' w804857 h.2.1 h.2.2.1 h.2.2.2
def w014535 (α : w209888.w271790 D D') := w236842 fun h : E.w678753 S ∧ D.Hom D' α => h.1 D D' α h.2
def w453021 := w236842 fun h : E.w621591 S => h D
def w049798 := w585373 fun h : w926680.w926431 S ∧ v782114 D => h.1 D h.2 n
def w653217 := w585373 fun h : w632733.w926431 S ∧ v782114 D => h.1 D h.2 n

structure w094225 : Prop where
  w641148 : w524132 R
  sz : w693945.w117227 D R
  red : w199725 D R
  w942729 : w597595 R (w789735 D)
  w727795 : w597595 R (w201855 D)
  w777923 : w597595 R (w598314 D)
def w922881 : Prop := (S.C D).r 3 ≤ R ∧ ∃ k ≤ R, v568754.w654877 D 3 ((S.C D).θ 3) k
def w015360 : Prop := ∃ c ≤ R, ∃ r z, w049798 S D n c r z
abbrev w451517 : ℕ := (w825663 D.L ℤ).det.natAbs
def w930344 : Prop := ∃ c ≤ R, ∃ r z, w653217 S D n c r z ∧ ∀ Q : ℕ, ∃ Ξ, W.w241030 D 3 Q Ξ ∧ ∀ y ∈ Ξ,
  W.w467740 D ((w451517 D + Q + 5) ^ c) y ∧ W.v413262 ((w451517 D + Q + 5) ^ c : ℕ) (z D 3 y)
def w471342 {r : ℕ} (z : w295602 D.n ℝ → Fin r → ℂ) : Prop := ∀ w, W.v200799 D 3 w z a →
  ∃ ρ d : ℂ, ∃ k ≤ R, ρ ≠ 0 ∧ d ≠ 0 ∧ W.w134706 R d ∧ 0 < k ∧ W.v033979 D.X R d k w (fun x => ρ • z x) ((S.C D).θ 3)
def w166946 : Prop := ∃ c ≤ R, ∃ r z, w653217 S D n c r z ∧ w471342 S D ((w451517 D + 5) ^ c) R (z D 3)
def w692142 (c : ℕ) : Prop := ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
  W.w134706 ((Real.log N + 2) ^ c) d ∧ ∀ α, W.w748115 D D α N (w451517 D + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.w750543 j ∧
    W.v033979 D.X ((Real.log N + 2) ^ c) d w w' (fun y i => j y * (S.C D).θ 3 (W.w039537 α y) i ^ e) ((S.C D).θ 3)

def w021657 : Prop := ∀ e, w188519 e (e.factorial + 3 * e + 4) ∧ w212635 e (2 * e + 3) ∧ w254755 e (e + 4) ∧ w373791 e (e + 2) ∧
  ∀ s, w531565 e s (e * e * s + e + (e.factorial + 2 * e + (1 + e ^ 2 + 3 * e ^ 2)))
def w220639 : Prop := ∀ n R, w524132 R → n ≤ R → w597595 (A 20 R) (w607671 n)
def w220970 : Prop := ∀ D R, w524132 R → w693945.w117227 D R → w597595 R (w694372 (1 + D.n + D.n)) → w597595 (A 30 R) (w598314 D)
def w102403 : Prop := w220639 → ∀ D R, w524132 R → w693945.w117227 D R → w365036 D R → w597595 (A 60 R) (w201855 D)
def w493627 : Prop := w548538 → ∀ D R, w094225 D R → w597595 R (w694372 (1 + D.n + D.n)) → w597595 (A 40 R) (w787102 D)
def w262085 : Prop := w021657 → ∀ D R, v782114 D → w094225 D R → w015360 S D D.n R → w597595 (A 40 R) (w930006 D)
def w933428 : Prop := w021657 → ∀ D R, w524132 R → D.n ≤ R → w922881 S D R → w597595 R (w409214 S D) → w597595 R (w897115 S D) → w597595 (A 60 R) (w022118 S D)
def w069435 : Prop := ∀ D R, w094225 D R → w597595 (A 40 R) (w307659 S D)
def w209483 : Prop := w021657 → ∀ D R, w094225 D R → w922881 S D R → w597595 R (w930006 D) → w597595 R (w022118 S D) → w597595 R (w307659 S D) → w597595 (A 40 R) (w828467 S D)
def w007594 : Prop := w220639 → ∀ D R, w094225 D R → w597595 R (w828467 S D) →
  (∃ y k, (S.C D).w231743 k y ∧ (S.C D).v489348 k y R ∧ Module.finrank ℚ k ≤ R) → w597595 (A 60 R) (w739612 S D)
def w795634 : Prop := w365313 → ∀ D R R', W.v699051 D → w524132 R → D.n ≤ R → R ≤ R' → w597595 R' (w787102 D) → w597595 R' (w957135 D) →
  (∀ f ≤ A 9 R, w597595 R' (w313688 f) ∧ w597595 R' (w659573 D f)) → ∃ n ≤ R', w597595 (A 20 R') (w057774 D n)
def w238320 : Prop := ∀ D n R, v782114 D → w524132 R → w693945.w117227 D R → n ≤ R → w597595 R (w057774 D n) → w015360 S D (n + D.n) R → w597595 (A 30 R) (w327415 D)
def w098713 : Prop := ∀ n R, w524132 R → n ≤ R → w597595 R (w897510 n) → w597595 R (w541095 n) → w597595 R (w413900 n) → w597595 (A 60 R) (w266818 S n)
def w448263 : Prop := ∀ D n R, v782114 D → w524132 R → D.n ≤ R → w597595 R (w754807 S D n) → w597595 R (w266818 S n) → w597595 R (w897115 S D) → w597595 (A 40 R) (w191720 S D n)
def w592593 : Prop := ∀ F, w265480 F → w451509 F S → ∀ D R y, w224615 D R → w561525.w145145 D R y → w561525.w119390 (w733626 F R) ((S.C D).θ 3 y)
def w490898 : Prop := ∀ D n R R', w524132 R → w693945.w117227 D R → w922881 S D R → w597595 R (w138125 D.n) → w930344 S D n R → A 20 R ≤ R' →
  (∀ y, W.w467740 D (A 20 R) y → W.v413262 R' ((S.C D).θ 3 y)) → w166946 S D n (A 9 R')
def w265044 : Prop := ∀ D n R, v782114 D → w524132 R → w693945.w117227 D R → w166946 S D (n + D.n) R →
  w597595 (A 30 R) (w754807 S D n) ∧ w597595 (A 30 R) (w692142 S D) ∧ w597595 (A 40 R) (w897115 S D)
def w282952 : Prop := ∀ D U₀ D' w804857 R n w879939 w151872, w524132 R → w191720 S D n w879939 → w739612 S D w151872 → w597595 R (w803234 D D' n ((2 * w151872 + 4) * w879939)) →
  w597595 R (w099383 S D D' U₀ w804857 (n + 1)) → w597595 (A 60 R) (w981233 S D D' U₀ w804857)
def w300739 : Set (w508236 D.n) := {W | ∃ γ ∈ D.w499190 3, W = U₀.map (w430843 γ).mulVecLin}
variable {D D'} in
structure w957932 (α : w209888.w271790 D D') : Prop where
  hom : D.Hom D' α ∧ w488272 D' w804857 ∧ (∀ a, α *ᵥ a ∈ w804857) ∧ ∃ N ≤ R, D'.v699124 w804857 N
  w833574 : w094225 D' R ∧ w365036 D' R
  ht : w597595 R (w014535 S D D' α) ∧ w597595 R (w828467 S D') ∧ ∀ W ∈ w300739 D' w804857, w597595 R (w778508 S D' W)
def w883958 : Prop := ∀ (D : w063846) R (ι : Type) [Fintype ι] (E : ι → w063846) (α : ∀ j, w209888.w271790 D (E j)) (β : ∀ j, w209888.w271790 (E j) D) (U₀ : ∀ j, w508236 (E j).n),
  w524132 R → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, w957932 S (U₀ j) R (α j) ∧ w599178 R (β j) ∧ ∀ j', ∀ W ∈ w300739 _ (U₀ j), ∀ W' ∈ w300739 _ (U₀ j'),
    w597595 R (w981233 S (E j) (E j') W W')) → (∀ U y, w581521.E.w767836 D U y → Minimal (fun V => D.v970510 V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → w597595 (A 99 R) (w453021 S D)
end w399838.v683949
