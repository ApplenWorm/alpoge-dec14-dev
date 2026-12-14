import P.M70318
import P.M43018
import P.M68704
import P.M09907
import P.M17692
import P.M80857
import P.M96394
import P.M16618
import P.M74127
import P.M94773

set_option autoImplicit false
noncomputable section
namespace w399838.w020585
open w581521 w693945
open w581521.Top (w488272)
open w810138 (w613553)
variable (S : w911996) (D : w063846) (U₀ : w508236 D.n) (g R : ℕ)

def w453021 := w236842 fun h : E.w621591 S => h D
def w671489 : Prop := (∃ c ≤ R, w453021 S D c) ∧ (∃ c ≤ R, w300103 S D c) ∧ (∃ c ≤ R, w131672 S D c) ∧ (∃ c ≤ R, w024799 c) ∧
  ∃ c ≤ R, w419452 (Fin D.n) 3 (2 * D.n ^ 2) 1 c
def w971958 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := w236842 fun h : w810138.w672972 ∧ 0 < c => h.1 κ c h.2
structure w421579 : Prop where
  io : Fintype.card (w613553 g) ≤ R
  w499190 : ∃ M ≤ R, 0 < M ∧ 12 ∣ M ∧ (∃ c 𝒯, w810138.Base g M c 𝒯) ∧ w810138.w818897 g M ∧
    ∃ a ≤ R, ∃ b ≤ R, w265926 (fun h : w810138.w881073 ⊥ M (w810138.w499241 g) => h) a b
  w001567 : ∃ e ≤ R, w236842 (fun h : w810138.w660895 => h g) e
  red : ∃ c₀ c₁ c₂ C : ℝ, w236842 (fun h : w810138.w883958 => h g) c₀ ∧ w236842 (fun h : w810138.w005260 ∧ 0 < c₀ => h.1 g c₀ h.2) c₁ ∧
    w236842 (fun h : w810138.v532899 ∧ 0 < c₁ => h.1 (w613553 g) c₁ h.2) c₂ ∧ w971958 (w613553 g × w613553 g) (min c₁ c₂ ^ 2) C ∧ C ≤ R
def w149537 : Prop := ∀ g R, w524132 R → g ≤ R → w421579 g (A 9 R)

def w483016 := w236842 fun h : Top.w415423 S ∧ w488272 D U₀ => h.1 D U₀ h.2
def w415423 (F : ℕ → ℕ) : Prop := ∀ D U₀ R, w524132 R → w231743 S D U₀ R → w671489 S D R → ∃ c ≤ F R, w483016 S D U₀ c
structure w417289 : Prop where
  w412269 : w810138.F.w410957 ∧ w810138.v804937 ∧ w810138.v972529 ∧ w810138.w129794 ∧ w810138.w311857 ∧ w810138.w973823 ∧ w810138.w814132 ∧ w810138.w753698 ∧ w810138.w997614 ∧ w810138.w831177 ∧ w810138.w006228 ∧ w810138.w496287 ∧ w810138.w035968 ∧
    w810138.w645496.w514288 ∧ w230523.w817818 ∧ w230523.w459039
  xs : F.w311857 ∧ F.w814132 ∧ w183055 ∧ w700457 ∧ w234091.w706953 ∧ w234091.w276988 ∧ w418758.w818452 ∧ w260135.w086137 S ∧ w260135.w802107 S
  e : w248003.w090718 ∧ w209888.w289900 ∧ w248003.v512523 ∧ (E.w722121 → w248003.w108477) ∧ w248003.w621504 ∧ w248003.w413910 ∧ w209888.w938007 ∧ w248003.w813492 ∧ w248003.w739779 ∧ w248003.w109693 ∧ w209888.Ext S
def w260032 : Prop := K.w663842 → w529003 → w149537 → ∀ S, w417289 S → ∀ F, w265480 F → w682172.w001338 F → w415423 S (w733626 F)
end w399838.w020585
