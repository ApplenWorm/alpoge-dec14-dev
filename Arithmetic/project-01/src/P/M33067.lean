module

public import P.M76830
public import P.M44256
public import P.M04558
public import P.M19861

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure w016332 where
  (a e K n₀ cp : ℕ)
structure w142268 where
  (e' x C C₂ C₃ n₀ β K : ℕ)

structure v037641 where
  (T' l H π b q w392597 w816339 w342685 k₀ W₀ T₂ l₂ y : ℕ)
  (I₁ Co w767558 no γ₁ w393528 σ₁ q₁ I₂ w076845 w636708 w706241 γ₂ w791396 σ₂ σ₃ : ℕ)
  (D₁ D s Δ h h₀ w741821 w592014 w943024 w756417 Λ w103826 x₂ d w219224 W₃ : ℕ)
  (v₀ v lam z kt C₀ C₀' n w972207 c₁ c c₂ g m₁ m₃ w128421 w w763186 : ℕ)
  w975546 : 0 < D

namespace v037641
variable (k : w016332) (w824431 : w142268) (P : v037641)
abbrev T := P.T' + (P.l + 1)
abbrev w464435 := Fin P.W₀ × v188849 (P.T₂ + P.l₂)
abbrev w208006 := w014574 (k.a * P.I₁ + 1) (k.a * P.I₁ + 1) P.γ₁ P.w393528 (P.l + 1) (0 + k.a + 1)
abbrev w935681 := w250880 (k.a * P.I₁ + 1) (k.a * P.I₁ + 1)
abbrev w261443 := P.w208006 k ⊕ P.w935681 k × v188849 (P.l + 1)
abbrev α := 0 + k.K * P.no
abbrev w633492 := w014574 (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) P.γ₂ P.w791396 P.l₂ (P.α k + k.a + 1) ⊕
  w250880 (k.a * P.I₂ + 1) (k.a * P.I₂ + 1) × v188849 P.l₂
abbrev w170518 (ε : v188849 P.T' × v188849 (P.l + 1) ≃+ v188849 P.T)
    (ψ : (v188849 P.T × Fin (P.H + 1) × Fin P.π → Fin P.b → F) → v188849 P.T × Fin (P.H + 1) × Fin P.π →
      v188849 P.T × (Fin (P.H + 1) × Fin P.π ⊕ Fin P.w392597))
    (cn : Fin (P.H + 1) × Fin P.π ⊕ Fin P.w816339 × Bool ⊕ Fin P.w342685 ↪ v188849 P.T) : w412838 :=
  ⟨P.T', P.l, P.T, P.H, P.π, P.b, P.w392597, P.w816339, P.w342685, P.k₀, ε, P.w464435, P.w208006 k, P.w935681 k, ψ, cn⟩
def i₁ := 1 + k.e * P.I₁
def k₁ := k.e * P.I₂ + 1
def w951392 := P.i₁ k + (P.H + 1) * P.k₁ k
def w196953 : Frame := ⟨fun j => if j = 0 then P.h else if j < P.i₁ k then P.w741821 else if j < P.w951392 k then P.w592014 else P.h,
  P.D, P.s, P.Δ, P.w975546⟩
def n₁ := (0 + 3) ^ 2 * P.y * 2 ^ P.T'
def y₂ := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ * (k.K * 2 ^ (P.l + 1) * w553964 (2 ^ (P.l + 1)) * P.q₁ ^ 50)
def w229864 := (k.a * P.I₁ + 2) * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ *
  ((0 + k.a + 1) * 2 ^ (P.l + 1) + 2 * (k.K * 2 ^ (P.l + 1) * w553964 (2 ^ (P.l + 1))))
def n₂ := (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ P.T₂
def w949636 := 2 ^ (k.a * P.I₂) * P.n₂ k
def w320406 := (k.a * P.I₂ + 2) * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ *
  ((P.α k + k.a + 1) * 2 ^ P.l₂ + 2 * (k.K * 2 ^ P.l₂ * w553964 (2 ^ P.l₂)))
def q₂ := 10 ^ 5 + 4 * 2 ^ (k.a * P.I₂ + 1) * P.γ₂ + P.w791396 + (P.α k + k.a + 1) * (P.l₂ + (k.a * P.I₂ + 1))
def w730013 (b : Bool) := cond b P.w756417 P.w943024
def w482496 := 2 ^ (P.T₂ + P.l₂) * card (P.w261443 k)
def v115716 (b : Bool) := 2 * P.w730013 b * 2 ^ (k.a * P.I₂ + 1) * (P.q₂ k + 3 * P.Λ) ^ 1020 + P.w949636 k +
  10 ^ 6 * (P.w730013 b * card (P.w633492 k) + P.w482496 k + 1) * (P.Λ + P.l₂ + 1) ^ 3
def w072758 := P.W₀ * P.w943024 + P.w103826 * P.w756417
def w743629 := card P.w464435 * card (P.w935681 k) * 2 ^ (P.l + 1)
def p₁ : w926654 := ⟨0, 0, P.w743629 k, 0, P.w743629 k⟩
def p₂ : w926654 := ⟨k.e * P.I₂, 0, 10 ^ 6 * (P.W₀ * (P.v115716 k false + P.w943024 * card (P.w633492 k) + P.w949636 k + (k.e * P.I₂ + 1) * P.T) +
    P.w103826 * (P.v115716 k true + P.w756417 * card (P.w633492 k) + P.w949636 k + P.w482496 k) + (k.e * P.I₂ + 1) * P.T ^ 2) + 2 * P.x₂ * P.T ^ 4,
  P.x₂ * P.T ^ 2, P.W₀ * (P.w949636 k + P.w943024 * card (P.w633492 k) + 3 * P.T) +
    P.w103826 * (P.w949636 k + P.w482496 k + P.w756417 * card (P.w633492 k) + 3 * P.T)⟩
def p₃ : w926654 := ⟨1, P.w072758 * P.w219224, 10 * (P.w072758 * P.w219224 + 1), 0, P.w072758 * P.w219224 + 1⟩
def pre : w926654 := P.p₁ k + (P.p₂ k + P.p₃)
def v080436 := Nat.log 2 P.T + 1
def w698452 (u : ℕ) : w926654 := w789624 w824431.C₂ w824431.K P.v080436 P.v u + ⟨0, 0, 0, P.v / u * (P.T + P.T + P.T) ^ 11, 0⟩
def w188269 := P.w949636 k + P.w482496 k
def w246440 : w926654 := ⟨P.lam, P.z ^ 2 * P.lam * w824431.K * P.v, P.z ^ 2 * P.lam * w824431.K * P.v * (P.kt + 1) ^ 2, 0,
  P.z ^ 2 * P.lam * P.v⟩
def w279451 : w926654 := P.w698452 w824431 (2 ^ (P.l + 1)) + (P.w698452 w824431 (P.w188269 k) + P.w246440 w824431)
def p : w926654 := P.w279451 k w824431 + ⟨0, (P.pre k).S + (P.pre k).cm, (P.pre k).s + (P.pre k).S, (P.pre k).α, 0⟩
def r := P.w951392 k + 1 + (P.H + 1) * (P.p k w824431).f670928
abbrev w117315 (φ : (Fin (8 * P.n + 8) → F) → SignType × ℤ) : Val :=
  (Val.w743424 (P.w951392 k + 1) ((P.H + 1) * (P.p k w824431).f670928) φ).v078602 (Val.w743424 0 (P.w951392 k + 1) (w045634 P.d))
end v037641

structure w478944 (k : w016332) (w824431 : w142268) (P : v037641) : Prop where
  w802905 : 1 ≤ P.I₁
  w538570 : 0 + 3 ≤ 2 ^ P.I₁
  w179563 : 1 ≤ P.Co
  w413218 : k.K * P.Co ≤ P.w767558
  w225275 : k.n₀ * (P.Co + P.w767558) ^ 3 ≤ P.no
  w939991 : P.no ∣ 2 ^ (P.l + 1)
  w520180 : k.K * P.no ≤ 2 ^ (P.l + 1)
  w648305 : k.K * (P.Co + P.w767558) * P.no ≤ P.D₁
  w792949 : 1 ≤ P.γ₁
  w344252 : P.γ₁ ≤ 2 ^ P.I₁
  w973144 : 6561 + k.a * P.I₁ < 2 ^ P.w393528
  w843415 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1)
  w955852 : 6561 + k.a * P.I₁ + P.w393528 ≤ P.q₁
  w430817 : 0 + k.a + 1000 ≤ P.q₁
  w116124 : P.l + 1 ≤ P.q₁
  w986534 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.w342685) ≤ P.y
  w982174 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T'
  w780341 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁
  w111038 : P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * w553964 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.w741821
  w833510 : (w866349 k.K P.Co P.w767558 (P.l + 1)).w077896 P.w741821 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁
  w743707 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.w342685) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.w464435) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁)
  w223984 : 1 ≤ P.y
  w109557 : 0 < P.D₁
  D1 : P.D₁ ≤ P.D
  hH : P.h ≤ P.w741821
  HH : P.w741821 ≤ P.w592014
  l1 : 0 < P.q
  w079641 : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π
  w166225 : (P.H + 1) * P.π + P.w816339 * 2 + P.w342685 ≤ 2 ^ P.T
  w285968 : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.w392597
  w924829 : P.w392597 ≤ (P.H + 1) * P.π
  w568345 : P.H + 1 ≤ 2 ^ P.b
  w180261 : P.b ≤ P.T
  w744651 : 10 ^ 8 ≤ P.T
  w747348 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T
  w583709 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.w816339 * 2 ^ P.T)
  w462446 : card (P.w935681 k) ≤ 2 ^ P.T
  w810668 : (P.k₀ + k.e * P.I₁ + P.w816339 + P.w342685 + (P.H + 1) * (P.π + card P.w464435 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.w208006 k) + card (P.w935681 k)) + 1)) * (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.w393528 +
      (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.w972207
  w623347 : P.w972207 ≤ 2 ^ P.T
  w674330 : 1 ≤ P.I₂
  w399631 : P.α k + 3 ≤ 2 ^ P.I₂
  w514551 : 1 ≤ P.w076845
  w532452 : k.K * P.w076845 ≤ P.w636708
  w760360 : k.n₀ * (P.w076845 + P.w636708) ^ 3 ≤ P.w706241
  w852352 : P.w706241 ∣ 2 ^ P.l₂
  w771264 : k.K * P.w706241 ≤ 2 ^ P.l₂
  w743392 : k.K * (P.w076845 + P.w636708) * P.w706241 ≤ P.D₁
  w314678 : 1 ≤ P.γ₂
  w891766 : P.γ₂ ≤ 2 ^ P.I₂
  w189132 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.w791396
  w756327 : 1 ≤ P.y₂ k
  w486045 : card (P.w261443 k) ≤ P.y₂ k
  w360849 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂
  w047207 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k
  w915526 : P.c₂ + P.W₀ * 2 ^ P.T * P.w949636 k * (4 * (k.K * 2 ^ P.l₂ * w553964 (2 ^ P.l₂)) + 3) + P.s ≤ P.w592014
  w165716 : (w866349 k.K P.w076845 P.w636708 P.l₂).w077896 P.w592014 (P.W₀ * 2 ^ P.T * P.w949636 k) P.σ₂
  w025995 : 2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.w261443 k) * 2 ^ P.T₂)) ≤ P.w943024 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂)
  w710334 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.w756417 * 2 ^ (k.a * P.I₂ + 1)
  w774412 : ∀ b, 2 * (P.w730013 b * (2 ^ (k.a * P.I₂ + 1) + card (P.w633492 k)) + P.w482496 k + 1) ≤ 2 ^ P.Λ
  w883414 : P.w949636 k < 2 ^ P.Λ
  w300175 : P.q₂ k ≤ 2 ^ P.Λ
  w398654 : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.w103826 * 2 ^ P.T)
  w668428 : (P.W₀ + P.w103826 + 1) * P.T ^ 5 ≤ P.x₂
  w071046 : P.x₂ ≤ 2 ^ P.T
  w934026 : P.W₀ * P.w949636 k ≤ 2 ^ P.T
  w586567 : P.c + P.w743629 k * 2 ^ P.T ≤ P.c₂
  d1 : P.D₁ * P.w320406 k + P.w320406 k < 2 ^ P.d
  d2 : 2 ^ P.d ≤ P.D
  d3 : card (P.w633492 k) + (P.w951392 k + 1) * (P.d + 1) + 3 ≤ P.w219224
  w485701 : 2 * P.w072758 ≤ P.W₃ * 2 ^ (2 * P.w219224)
  w531433 : P.c + (P.w743629 k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.w072758 * P.w219224 + 1) * 2 ^ P.T + P.s ≤ P.w592014
  x1 : 1 ≤ P.C₀
  w838305 : 32 * (w824431.x + 1 + 1) * (P.C₀ + w824431.β) ≤ P.C₀'
  w862646 : w824431.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n
  w023185 : P.Δ ≤ P.v₀ * 2 ^ P.T
  w330657 : 0 < P.n
  w291764 : P.n ≤ P.T
  w252284 : 256 * w824431.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T
  w736149 : 512 * w824431.C ^ 2 ≤ P.C₀
  w023526 : 256 * w824431.C ^ 2 * (w824431.x + 2) * (P.C₀ + w824431.β) ≤ P.C₀'
  w605161 : (P.C₀ + P.C₀' + w824431.β) * P.n ≤ P.D
  w083317 : (P.T + P.T + P.T) ^ w824431.C₂ ≤ 2 ^ (P.l + 1)
  w529538 : (card P.w464435 * card (P.w935681 k) + (P.π + (P.w392597 + (P.w816339 * 2 + P.w342685)))) * 2 ^ (P.l + 1) ≤ P.v
  w566908 : 2 ^ (3 * P.T / 4 + w824431.C₂) * 2 ^ (P.l + 1) ≤ P.v
  w324637 : w824431.C₂ * P.v₀ ≤ P.v
  w320195 : w824431.C₂ * P.v ≤ 2 ^ P.T
  w606293 : (P.T + P.T + P.T) ^ w824431.C₂ ≤ P.w188269 k
  w638747 : (P.W₀ + P.w103826) * P.w188269 k ≤ P.v
  w489281 : 2 ^ (3 * P.T / 4 + w824431.C₂) * P.w188269 k ≤ P.v
  w865680 : P.w219224 ≤ P.T
  w196100 : P.w219224 ^ 2 ≤ P.z ^ w824431.e'
  w401455 : w824431.C₃ ≤ P.z
  w688768 : (Nat.log 2 P.T + 2) ^ w824431.C₃ ≤ P.lam
  w461860 : w824431.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt
  w372952 : P.W₃ * 2 ^ (2 * P.w219224) * (P.w219224 + 1) ≤ P.v
  w071323 : 2 ^ (P.T / 2 + 2 * P.w219224 + P.kt) * P.T ^ w824431.C₃ ≤ P.v
  w283371 : w824431.C₃ * P.v₀ ≤ P.v
  w069990 : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T
  w930564 : 2 ≤ P.w219224
  fin : ∀ ε ψ cn φ, (∀ v, |(φ v).2| ≤ (P.D : ℤ)) → w655722 (P.w170518 k ε ψ cn) (P.w117315 k w824431 φ) (P.w196953 k) (P.p k w824431) P.y (k.e * P.I₁)
    (P.k₁ k) (P.r k w824431) P.h P.h₀ P.w972207 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.w229864 k) P.g P.m₁ P.m₃
    P.w128421 P.w P.w763186

end
end w357961.v810778
