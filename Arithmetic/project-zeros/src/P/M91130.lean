module
public import P.M52628
public import P.M04396
public import P.M10520
public import P.M06661

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.Filter w920300.v193216

def w964453 (h : ℝ) : ℝ≥0 := (2 / 5 * h).toNNReal

open Classical in
def w891380 (η : ℝ) (m i : ℕ) : w189047 := fun j k => if v599355.w864605 η k then v599355.v407895 m i j k else 0

def w240087 (η : ℝ) (m i : ℕ) : w189047 := fun j k => w891380 η m i j k / 5

structure w437033 (ce C c : ℕ) (B x : ℝ) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) : Prop where
  w370779 : w665743.w864537 ce c B x sc h
  hh : 0 < h
  hη : 0 < η
  w018422 : η ≤ 1 / 50
  wide : w386538 c sc (w539914 h η hh hη w018422 kl w202795) sc.T
  w720465 : ((w539914 h η hh hη w018422 kl w202795).β * sc.T) ^ c ≤ sc.G
  w350050 : w648824.w841544 sc
  w437426 : (w539914 h η hh hη w018422 kl w202795).β⁻¹ ≤ sc.τ
  w069231 : 2 ≤ sc.n
  ε_pos : 0 < ε
  w421817 : ε ≤ 1 / 10
  w219194 : κ = ⌈ε⁻¹ ^ 2⌉₊
  m_pos : 1 ≤ m
  w206267 : m ≤ sc.n
  w937904 : (m : ℝ) ≤ Θ
  w592938 : (κ : ℝ) ≤ Θ
  w973488 : ε⁻¹ ≤ Θ
  w713143 : Real.log sc.Y ≤ Θ
  w076532 : 100 ≤ Θ
  w817031 : Θ ^ c ≤ sc.T
  w589959 : (C : ℝ) ≤ Θ
  w551161 : sc.n * Real.log sc.Y ≤ Θ
  w198321 : Real.log (h * sc.T) ≤ Θ
  w047749 : η⁻¹ ≤ Θ
  w510850 : w202795 = ⌈Real.log 2 / η⌉₊
  w875444 : kl = ⌈Real.log ε⁻¹ / η⌉₊
  w265841 : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N
  w880545 : Real.log N ≤ Θ
  w492416 : (w964453 h : ℝ) * Θ ^ C ≤ R

def w437033.w623496 {ce C c : ℕ} {B x : ℝ} {sc : w816080} {h η ε Θ : ℝ} {m κ kl w202795 N R : ℕ}
    (hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R) : w566519 :=
  w539914 h η hS.hh hS.hη hS.w018422 kl w202795

def w604850 (C : ℕ) {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) : Prop :=
  𝓔.Nonempty ∧ Function.Injective (w877402 𝓔 N) ∧
    ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C

def w870006 {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N Q : ℕ) (a : w536022 κ m → ZMod Q) (x : w799124 𝓔 N) :
    w536022 κ m → ZMod Q :=
  fun α => a α + ((w877402 𝓔 N x α : ℤ) : ZMod Q)

abbrev w122754 (κ N n : ℕ) : Type := (Fin κ × Fin N) × Fin (n + 1)

open Classical in
def w102161 {κ N : ℕ} (η : ℝ) (n : ℕ) (α : w122754 κ N n) : w189047 := fun j k =>
  if v599355.w864605 η k then v599355.v407895 n α.2 j k else 0

end w920300.Base
