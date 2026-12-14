import P.M71329
import P.M12611

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521 w581521.w063846 Matrix

def w042989 : ℕ → ℕ := ack 13
structure w886645 (F : ℕ → ℕ) : Prop extends w265480 F where
  w085608 : ∀ R, w042989 R ≤ F R
def w102596 {D : w063846} (C : D.v410370) : Prop := ∃ h : w811516 w042989, C = h.choose.C D
theorem w102596.v956908 {D D' : w063846} {C : D.v410370} {C' : D'.v410370} (h : w102596 C) (h' : w102596 C') : ∃ S, w451509 w042989 S ∧ S.C D = C ∧ S.C D' = C' :=
  let ⟨m, e⟩ := h; let ⟨_, e'⟩ := h'; ⟨_, m.choose_spec, e.symm, e'.symm⟩
theorem w801752 (h : w811516 w042989) : ∃ S, w451509 w042989 S ∧ ∀ D, w102596 (S.C D) := ⟨_, h.choose_spec, fun _ => ⟨h, rfl⟩⟩
def w923884 (P : ℕ → Prop) : ℕ∞ := ⨅ (R : ℕ) (_ : P R), (R : ℕ∞)
theorem w300970 {P : ℕ → Prop} {R : ℕ} (h : P R) : w923884 P ≤ R := iInf₂_le R h
theorem w782763 {P : ℕ → Prop} (m : ∀ a b, a ≤ b → P a → P b) {R : ℕ} (h : w923884 P ≤ R) : P R := by
  by_contra n
  have : ((R + 1 : ℕ) : ℕ∞) ≤ w923884 P := le_iInf₂ fun a p => Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun l => n (m _ _ l p)))
  exact absurd (Nat.cast_le.1 (this.trans h)) (Nat.not_succ_le_self R)

variable (F : ℕ → ℕ)
def w189009 (P : ∀ D : w063846, D.v410370 → ℕ → ℕ → Prop) : Prop := ∀ (D : w063846) (C : D.v410370) M R, w224615 D R → w102596 C → v080436 M R → P D C M R
def w604155 : Prop := w189009 fun D C M R => w399838.F.w704127 D M (C.θ M) (F R) (v778588 D.n (F R))
def w121733 : Prop := ∀ (D : w063846) (C : D.v410370) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, w399838.F.w704127 D M (C.θ M) b (v778588 D.n b)
def w837616 : Prop := w189009 fun _ C _ R => w988602 C (F R) ∧ w587303 C (F R) ∧ w130663 C (F R)
def w894720 : Prop := w189009 fun D C M R => w399838.F.w260641 D M (C.θ M) (F R)
def w077103 : Prop := ∀ F, w886645 F → w837616 F → w894720 (w733626 F)
def w937554 : Prop := w189009 fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → w196953 D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ v827334 D.L D.y₀ θ' M (F R) ζ' ∧ w399838.F.w534253 D (C.θ M) θ' ζ' a
def w397094 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ J' ∈ v202846 L J, (∀ Γ s c, (v185394 L J Γ s → v185394 L J' Γ s) ∧
  (w931419 L J' Γ c → w931419 L J Γ c)) ∧ ∀ M R r (θ' : Fin r → w196953 L J' → ℂ) ζ c k, v827334 L J' θ' M R ζ → v475981 L J' θ' M ζ c k →
    ∃ θ : Fin r → w196953 L J → ℂ, v827334 L J θ M R ζ ∧ v475981 L J θ M ζ c k
structure w290201 : Prop where
  w779923 : w886645 F ∧ ∀ R, w524132 R → F R ≤ ack 18 R
  w457948 : w811516 w042989
  w253539 : w279962 F
  w996675 : w604155 F
  w040329 : w894720 F
def w408297 : Prop := w399838.F.w007567 → w399838.F.w662694 → w397094 → ∀ F, w290201 F → w937554 F → w374723 ∧ w170950
def w705089 : Prop := w399838.F.w007567 → w399838.F.w662694 → w399838.F.w894720 → w399838.F.w937554 → (∃ S, w581521.w650551 S) → w121733 → w363232

end w399838
