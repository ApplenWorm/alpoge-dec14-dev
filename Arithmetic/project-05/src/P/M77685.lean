module

public import P.M88264
public import P.M82466
public import P.M33202

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w904143
variable {K : Type} [Field K] {Λ : w143928 K} {M : w322504.{0} K}

theorem w782484 (c : v174840 M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [w972463, w972463, w972463, ← mul_smul, Nat.cast_mul]
theorem w214673 (c : v174840 M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [w221066, w221066, w221066, ← mul_smul, Nat.cast_mul]

def w210189 (Λ : w143928 K) (f : ℕ) (s : OnePoint K) (c : v174840 M) (𝔟 : w657597 M) : M.Sub Unit :=
  𝔟.w467236 (w004295 (Λ.v485831 f s)) c

theorem w306609 {f : ℕ} {s : OnePoint K} {c c' : v174840 M} (𝔟 : w657597 M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    w210189 Λ f s c' 𝔟 = w210189 Λ f s c 𝔟 := w514251 (w783438 _) 𝔟 hz hz'

theorem w134516 (f : ℕ) (s : OnePoint K) (c : v174840 M) (𝔟 : w657597 M) :
    w210189 Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = w210189 Λ f s c 𝔟 :=
  w306609 𝔟 (by simp [w972463]) (by simp [w221066])

theorem w483443 (f : ℕ) (s : OnePoint K) (c : v174840 M) (𝔟 : w657597 M) :
    w210189 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = w210189 Λ f s c 𝔟 := by
  rw [w210189, w657597.w586146, Λ.w887152, w210189]

variable [Infinite K]

theorem v768555 (f k : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : ∃ w359321 h', w775528.gen Λ (f + k) w359321 h' = w775528.gen Λ f 𝔟 h ∧
    ∀ s c, w210189 Λ (f + k) s (c.smul (Λ.q ^ k)) w359321 = w210189 Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => w134516 f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨w359321, h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨w359321.pull Λ, (w359321.w101167 Λ).2.1.2 h', by rw [w775528.w927745 _ h', e], fun s c => ?_⟩
    rw [← e', ← w483443 (f + k) s]
    exact w306609 _ (by rw [w782484, pow_succ']) (by rw [w214673, pow_succ'])

def v834982 (Λ : w143928 K) (M : w322504.{0} K) (j : ℕ) : Set (w775528 Λ M) := {x | ∃ i 𝔟 h, x = w775528.gen Λ (j + i) 𝔟 h}

theorem w181668 (j : ℕ) (x : w775528 Λ M) : x ∈ w919496.v510590 (v834982 Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, w305471⟩ := x.2 _ (half_pos hε)
  obtain ⟨w359321, h', e, -⟩ := v768555 (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨w775528.gen Λ f 𝔟 h, ⟨f, w359321, h', e.symm⟩,
    ((w775528.w898529 x (w775528.gen Λ f 𝔟 h) _).2 w305471).trans_lt (half_lt_self hε)⟩

private theorem w528076 (f : ℕ) (s : OnePoint K) (c : v174840 M) {𝔟 w359321 : w657597 M} (h : 𝔟.w015542) (h' : w359321.w015542) :
    w919496.rel (w210189 Λ f s c 𝔟) (w210189 Λ f s c w359321) ≤ w919496.rel (w775528.gen Λ f 𝔟 h) (w775528.gen Λ f w359321 h') := by
  have le : w210189 Λ f s c (𝔟.v467638 w359321) ≤ w210189 Λ f s c 𝔟 ⊓ w210189 Λ f s c w359321 :=
    le_inf (w657597.w866856 c (w657597.v186788.2 fun _ => inf_le_left)) (w657597.w866856 c (w657597.v186788.2 fun _ => inf_le_right))
  have := w322504.w168669 le
  rw [w210189, w657597.w304464 (w783438 _)] at this
  rw [w919496.rel, w919496.rel, ← w775528.w044243, w775528.w297597, w775528.w297597, w322504.w230914, w322504.w230914]
  rw [w210189, w657597.w304464 (w783438 _), ← w210189]
  linarith

structure w746866 (j : ℕ) (s : OnePoint K) (c : v174840 M) (F : w775528 Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (w775528.gen Λ (j + i) 𝔟 h) = w210189 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem w944553 (j : ℕ) (s : OnePoint K) (c : v174840 M) : ∃ F : w775528 Λ M →o M.Sub Unit, w746866 j s c F := by
  let P : w775528 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = w775528.gen Λ (j + i) 𝔟 h ∧ S = w210189 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i 𝔟 h} (k : ℕ), ∃ w359321 h', w775528.gen Λ (j + i) 𝔟 h = w775528.gen Λ (j + (i + k)) w359321 h' ∧
      w210189 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = w210189 Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) w359321 := by
    intro i 𝔟 h k
    obtain ⟨w359321, h', e, e'⟩ := v768555 (Λ := Λ) (j + i) k 𝔟 h
    refine ⟨w359321, h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact w306609 _ (by rw [w782484, pow_add, mul_comm]) (by rw [w214673, pow_add, mul_comm])
  refine (w919496.w553930 (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, w359321, h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨w506097, _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact w528076 _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, w305471⟩ := w181668 j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, w305471⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [w775528.w297597, w322504.w230914, w210189, w657597.w304464 (w783438 _)]

theorem w432722 (j : ℕ) {L : Type*} [w694147 L] {F G : w775528 Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (w704305 : ∀ x, val (F x) = val x) (w522673 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (w775528.gen Λ (j + i) 𝔟 h) = G (w775528.gen Λ (j + i) 𝔟 h)) (x : w775528 Λ M) : F x = G x :=
  w919496.w456796 (w181668 j) (w919496.w446086 hF w704305) (w919496.w446086 hG w522673)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x

theorem w082076 (f : ℕ) (S : M.Sub Unit) : w775528.w220534 Λ S = w775528.gen Λ f (w657597.const S) (w657597.w079396 S).1 :=
  w775528.ext fun _ => (w657597.w166962 S _).symm

namespace w746866
variable {j : ℕ} {s : OnePoint K} {c : v174840 M} {F : w775528 Λ M →o M.Sub Unit} (hF : w746866 j s c F)
include hF

theorem w836243 (x y : w775528 Λ M) : w919496.v560712 (F x) (F y) ≤ w919496.v560712 x y := w919496.w446086 F.mono hF.val x y

theorem top : F ⊤ = ⊤ := w694147.w614521 ((hF.val ⊤).trans w775528.w948958).ge

theorem v906890 : F ⊥ = ⊥ := w560912.w309117 F hF.val

theorem w993953 (𝔟 : w657597 M) (h : 𝔟.w015542) : F (w775528.gen Λ j 𝔟 h) = w210189 Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (w134516 j s c 𝔟)

theorem w220534 (S : M.Sub Unit) : F (w775528.w220534 Λ S) = c.w888118 Unit S := by
  rw [w082076 j, hF.w993953, w210189, w657597.w450087 (w783438 _)]

theorem w599720 (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).w888118 Unit S = c.w888118 Unit S := by
  rw [← hF.w220534, w082076 (j + i), hF.gen, w210189, w657597.w450087 (w783438 _)]

theorem w647161 {A : M.Sub Unit} (hA : w560912.w911999 c.z c.z' A) {x : w775528 Λ M} (hx : x ≤ w775528.w220534 Λ A) : F x ≤ A :=
  (F.mono hx).trans_eq ((hF.w220534 A).trans (c.w926285 hA))
end w746866

end w904492.w904143
end w357961
