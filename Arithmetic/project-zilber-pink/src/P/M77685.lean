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
  rw [w972463, w972463, w972463, smul_smul, Nat.cast_mul]
theorem w214673 (c : v174840 M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [w221066, w221066, w221066, smul_smul, Nat.cast_mul]

def w210189 (Λ : w143928 K) (f : ℕ) (s : OnePoint K) (c : v174840 M) (𝔟 : w657597 M) : M.Sub Unit :=
  𝔟.w467236 (w004295 (Λ.v485831 f s)) c

theorem w306609 {f : ℕ} {s : OnePoint K} {c c' : v174840 M} (𝔟 : w657597 M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    w210189 Λ f s c' 𝔟 = w210189 Λ f s c 𝔟 := w514251 (w783438 _) 𝔟 hz hz'

theorem w134516 (f : ℕ) (s : OnePoint K) (c : v174840 M) (𝔟 : w657597 M) :
    w210189 Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = w210189 Λ f s c 𝔟 := w306609 𝔟 (by simp [w972463]) (by simp [w221066])

theorem w483443 (f : ℕ) (s : OnePoint K) (c : v174840 M) (𝔟 : w657597 M) :
    w210189 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = w210189 Λ f s c 𝔟 := by
  unfold w210189
  rw [w657597.w586146, w143928.w887152]

private theorem w401563 (f : ℕ) (s : OnePoint K) (c : v174840 M) (𝔟 : w657597 M) : val (w210189 Λ f s c 𝔟) = 𝔟.v857391 :=
  (w322504.w230914 _).trans (w657597.w304464 (w783438 _) 𝔟 c)

variable [Infinite K]

private theorem w528076 (f : ℕ) (s : OnePoint K) (c : v174840 M) {𝔟 w359321 : w657597 M} (h : 𝔟.w015542) (h' : w359321.w015542) :
    w919496.rel (w210189 Λ f s c 𝔟) (w210189 Λ f s c w359321) ≤ w919496.rel (w775528.gen Λ f 𝔟 h) (w775528.gen Λ f w359321 h') := by
  have w573381 := w919496.w472769 (le_inf (w657597.w866856 c (w657597.v186788.2 fun _ => inf_le_left))
    (w657597.w866856 c (w657597.v186788.2 fun _ => inf_le_right)) :
    w210189 Λ f s c (𝔟.v467638 w359321) ≤ w210189 Λ f s c 𝔟 ⊓ w210189 Λ f s c w359321)
  rw [w401563] at w573381
  rw [w919496.rel, w919496.rel, ← w775528.w044243, w775528.w297597, w775528.w297597, w401563]
  linarith

theorem v768555 (f k : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) : ∃ w359321 h', w775528.gen Λ (f + k) w359321 h' = w775528.gen Λ f 𝔟 h ∧
    ∀ s c, w210189 Λ (f + k) s (c.smul (Λ.q ^ k)) w359321 = w210189 Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => w134516 f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨w359321, h', hg, ht⟩ := ih
    refine ⟨w359321.pull Λ, (w359321.w101167 Λ).2.1.2 h', (w775528.w927745 (f + k) h').trans hg, fun s c => ?_⟩
    refine ((w306609 _ ?_ ?_).trans (w483443 (f + k) s (c.smul (Λ.q ^ k)) w359321)).trans (ht s c) <;>
      simp only [w782484, w214673, pow_succ']

private theorem w074332 (j : ℕ) (s : OnePoint K) (c : v174840 M) {i m : ℕ} (hm : i ≤ m) (𝔟 : w657597 M) (h : 𝔟.w015542) :
    ∃ 𝔞 ha, w775528.gen Λ (j + m) 𝔞 ha = w775528.gen Λ (j + i) 𝔟 h ∧
      w210189 Λ (j + m) s (c.smul (Λ.q ^ m)) 𝔞 = w210189 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨𝔞, ha, hg, ht⟩ := v768555 (Λ := Λ) (j + i) k 𝔟 h
  refine ⟨𝔞, ha, by rw [← Nat.add_assoc]; exact hg, ?_⟩
  rw [← ht s (c.smul (Λ.q ^ i)), ← Nat.add_assoc]
  exact w306609 _ (by rw [w782484, ← pow_add, Nat.add_comm k i])
    (by rw [w214673, ← pow_add, Nat.add_comm k i])

def v834982 (Λ : w143928 K) (M : w322504.{0} K) (j : ℕ) : Set (w775528 Λ M) := {x | ∃ i 𝔟 h, x = w775528.gen Λ (j + i) 𝔟 h}

theorem w181668 (j : ℕ) (x : w775528 Λ M) : x ∈ w919496.v510590 (v834982 Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, hn⟩ := x.2 (ε / 2) (half_pos hε)
  obtain ⟨w359321, h', he, -⟩ := v768555 (Λ := Λ) f j 𝔟 h
  have w305471 : w919496.v560712 x (w775528.gen Λ f 𝔟 h) ≤ ε / 2 := (w775528.w898529 _ _ _).2 hn
  refine ⟨_, ⟨f, w359321, h', rfl⟩, ?_⟩
  rw [Nat.add_comm, he]
  linarith

structure w746866 (j : ℕ) (s : OnePoint K) (c : v174840 M) (F : w775528 Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (w775528.gen Λ (j + i) 𝔟 h) = w210189 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem w944553 (j : ℕ) (s : OnePoint K) (c : v174840 M) : ∃ F : w775528 Λ M →o M.Sub Unit, w746866 j s c F := by
  let P : w775528 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = w775528.gen Λ (j + i) 𝔟 h ∧ S = w210189 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have short : ∀ {a a' b b'}, P a a' → P b b' → w919496.rel a' b' ≤ w919496.rel a b := by
    rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨i', w359321, h', rfl, rfl⟩
    obtain ⟨𝔞, ha, ga, ta⟩ := w074332 (Λ := Λ) j s c (le_max_left i i') 𝔟 h
    obtain ⟨w367181, ha', w362906, w204830⟩ := w074332 (Λ := Λ) j s c (le_max_right i i') w359321 h'
    rw [← ga, ← w362906, ← ta, ← w204830]
    exact w528076 _ _ _ ha ha'
  have dense : ∀ a, a ∈ w919496.v510590 {b | ∃ b', P b b'} := fun a ε hε => by
    obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := w181668 j a ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hb⟩
  have val_eq : ∀ {a a'}, P a a' → val a' = val a := by
    rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [w401563, w775528.w297597]
  obtain ⟨F, hP, w573381⟩ := w919496.w553930 short dense val_eq
  exact ⟨F, ⟨w573381, fun i 𝔟 h => hP _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩⟩

theorem w432722 (j : ℕ) {L : Type*} [w694147 L] {F G : w775528 Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (w704305 : ∀ x, val (F x) = val x) (w522673 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (w775528.gen Λ (j + i) 𝔟 h) = G (w775528.gen Λ (j + i) 𝔟 h)) (x : w775528 Λ M) : F x = G x := by
  refine w919496.w456796 (w181668 j) (f := F) (g := G)
    (w919496.w773081 hF fun a b _ => by rw [w704305, w704305])
    (w919496.w773081 hG fun a b _ => by rw [w522673, w522673]) ?_ x
  rintro _ ⟨i, 𝔟, h', rfl⟩
  exact h i 𝔟 h'

theorem w082076 (f : ℕ) (S : M.Sub Unit) : w775528.w220534 Λ S = w775528.gen Λ f (w657597.const S) (w657597.w079396 S).1 :=
  w775528.ext fun _ => (w657597.w166962 S _).symm

namespace w746866
variable {j : ℕ} {s : OnePoint K} {c : v174840 M} {F : w775528 Λ M →o M.Sub Unit} (hF : w746866 j s c F)
include hF

theorem w836243 (x y : w775528 Λ M) : w919496.v560712 (F x) (F y) ≤ w919496.v560712 x y :=
  w919496.w773081 F.monotone (fun a b _ => by rw [hF.val, hF.val]) x y

theorem top : F ⊤ = ⊤ := w694147.w614521 (by rw [hF.val, w322504.w948958, ← w775528.w948958 (Λ := Λ)]; rfl)
theorem v906890 : F ⊥ = ⊥ := w694147.w974805 ((hF.val ⊥).trans_le (w694147.val_bot (L := w775528 Λ M)).le)

theorem w993953 (𝔟 : w657597 M) (h : 𝔟.w015542) : F (w775528.gen Λ j 𝔟 h) = w210189 Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (w134516 j s c 𝔟)

theorem w220534 (S : M.Sub Unit) : F (w775528.w220534 Λ S) = c.w888118 Unit S := by
  rw [w082076 j S, hF.w993953]
  exact w657597.w450087 (w783438 _) c S

theorem w599720 (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).w888118 Unit S = c.w888118 Unit S := by
  have e := hF.gen i (w657597.const S) (w657597.w079396 S).1
  rw [← w082076, hF.w220534] at e
  exact (w657597.w450087 (w783438 _) _ S).symm.trans e.symm

theorem w647161 {A : M.Sub Unit} (hA : w560912.w911999 c.z c.z' A) {x : w775528 Λ M} (hx : x ≤ w775528.w220534 Λ A) : F x ≤ A :=
  (F.monotone hx).trans (by rw [hF.w220534, c.w926285 hA])
end w746866

end w904492.w904143
end w357961
