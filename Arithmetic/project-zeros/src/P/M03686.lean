module

public import P.M33881
public import P.M81092
public import P.M80458
public import P.M97387
public import P.M86723
public import P.M09036

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure w177254 (β₀ A a : ℝ) (c : ℕ) (B : ℝ) where
  x : ℝ
  η : ℝ
  K : ℕ
  w : w883580.Field.v690086.w178017 L
  sc : w816080
  h : ℝ
  q : ℕ
  w107780 : NeZero q
  N : ℕ
  I : ℕ
  w683382 : Fin N → Fin I
  start : Fin N → ℕ
  num : Fin N → ℕ
  ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  D : ℝ
  J : ∀ ν : Fin N, w.w464112 sc ((fun _ => q) ν) fun τ' =>
    w189047.w321324 (w189047.w225257 (w556788 K (start ν) (ψ ν τ'))) h η
  w835297 : x ^ (-a) ≤ η
  w551512 : η ≤ 1 / 50
  w749008 : (K : ℝ) * η = Real.log x
  w370779 : w108486 w c B x sc h
  w455381 : x ^ 2 ≤ Real.log q
  w141350 : Real.log q ≤ 2 * x ^ 2
  w880545 : (N : ℝ) ≤ x ^ a
  w420302 : (I : ℝ) ≤ x ^ a
  w335799 : ∀ b, ((Finset.univ.filter fun ν => w683382 ν = b).card : ℝ) ≤ x
  w267505 : ∀ ν τ j, ψ ν τ j ≤ num ν
  num_le : ∀ ν, (num ν : ℝ) ≤ x
  ψ_zero : ∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0
  w944765 : ∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x
  w560302 : ∀ ν ν', ν ≠ ν' → w683382 ν = w683382 ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
    (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η
  w978209 : @w089674 L _ _ _ w (Fin N) _ _ sc (fun _ => q) (fun _ => w107780) _ J (x ^ a) D (x ^ (-A))


def w016397 (c₁ c : ℕ) : Prop :=
  ∀ (w : w883580.Field.v690086.w178017 L) (β : L ≃ₐ[ℚ] L) (sc : w816080) (g : w566519), w.w819806 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n a → g.w616240 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.w223076 sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def w987030 (w : w883580.Field.v690086.w178017 L) (c₁ c : ℕ) : Prop :=
  ∀ (β : L ≃ₐ[ℚ] L) (sc : w816080) (g : w566519), w.w819806 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n a → g.w616240 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.w223076 sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

theorem w483298 (hH : w883580.Field.v690086.w416668 L) (c₁ : ℕ) : ∃ c, w016397 L c₁ c := hH c₁

variable {L}

structure w129336 (w : w883580.Field.v690086.w178017 L) (sc : w816080) (B : ℝ) (w229224 : ℕ) (ℛ : v476373 w sc w229224 B) (Z : ℝ)
    (cp : v916385 w.toExt) (p : v921748 L) (S : w379801 w.tov166225 cp p) where
  w982104 : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  w196953 : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (w196953 • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : w566519
  w654594 : w.w451918 w229224 sc g
  w989337 : g.β * sc.T ≤ B
  w755441 : (g.K : ℝ) ≤ Z
  w419725 : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  w646443 : ℕ
  w477225 : 2 ≤ N₁
  w132638 : 1 ≤ m₁
  w940696 : m₁ ≤ w646443
  w530073 : (N₁ : ℝ) * g.η ≤ 1 / 50
  w484530 : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  w749008 : g.K = N₁ * w646443
  υ : ℕ
  w512968 : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  w059964 : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  γ : ℝ
  w104467 : 0 < γ
  indep : Indep S (w156205 ℛ g) (g.β * Z).toNNReal sc.T γ

def w129336.w659842 {w : w883580.Field.v690086.w178017 L} {sc : w816080} {B : ℝ} {w229224 : ℕ} {ℛ : v476373 w sc w229224 B} {Z : ℝ}
    (w472339 : 100 ≤ Z) (w490487 : w.w809109 ^ 10 ≤ Z) (w941426 : Z ≤ sc.n) (w717163 : Real.log sc.lo ≤ Real.sqrt Z)
    (w003863 : Real.log sc.Y ≤ Real.sqrt Z) {cp : v916385 w.toExt} {p : v921748 L} {S : w379801 w.tov166225 cp p}
    (E : w129336 w sc B w229224 ℛ Z cp p S) : w541013 L where
  w := w
  sc := sc
  B := B
  w229224 := w229224
  ℛ := ℛ
  Z := Z
  w472339 := w472339
  w490487 := w490487
  w941426 := w941426
  w717163 := w717163
  w003863 := w003863
  p := p
  w982104 := E.w982104
  pow_le := E.pow_le
  w196953 := E.w196953
  frob := E.frob
  g := E.g
  w654594 := E.w654594
  w989337 := E.w989337
  w755441 := E.w755441
  w419725 := E.w419725
  N₁ := E.N₁
  m₁ := E.m₁
  w646443 := E.w646443
  w477225 := E.w477225
  w132638 := E.w132638
  w940696 := E.w940696
  w530073 := E.w530073
  w484530 := E.w484530
  w749008 := E.w749008
  υ := E.υ
  w512968 := E.w512968
  w059964 := E.w059964
  cp := cp
  S := S
  γ := E.γ
  w104467 := E.w104467
  indep := E.indep


structure w497097 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (w231743 : w177254 L β₀ A a c B) (K₀ Q cH w908345 w402844 w066321 : ℕ) where
  I_pos : 1 ≤ w231743.I
  w904357 : 12 ≤ A
  w128842 : 0 ≤ a
  w225735 : 0 < β₀
  w002751 : β₀ ≤ 1 / 10
  w423972 : Q ≤ K₀
  w155178 : |NumberField.discr L| ≤ K₀
  w984533 : ¬ (Q : ℤ) ∣ NumberField.discr L
  w059889 : w987030 L w231743.w 20 cH
  w146648 : 1 ≤ cH
  w931760 : cH ≤ c
  w867972 : (w231743.x ^ (a + 12)) ^ (cH + 1) ≤ w231743.sc.T
  w325845 : Q.Prime
  w201351 : 5 ≤ Q
  M₀ : ℕ
  w309291 : 0 < M₀
  w732756 : w231743.η * w231743.x ^ (-7 : ℝ) ≤ w231743.η / M₀
  w020665 : w231743.η / M₀ ≤ w231743.η * w231743.x ^ (-6 : ℝ)
  q₀ : ℕ
  w639599 : q₀.Prime
  w116731 : w761053 L 1 q₀ = 1
  w313123 : w231743.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ q₀
  w993878 : (q₀ : ℝ) ≤ 2 * w231743.x ^ ((a + 12) * cH + 10 * (a + 8))
  Z : ℝ
  w357577 : (q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) ≤ Z
  w319990 : Z ≤ w231743.x ^ (40 * Fintype.card (L ≃ₐ[ℚ] L) * ((a + 12) * cH + 11 * (a + 31)))
  w472339 : 100 ≤ Z
  sc' : w816080
  B' : ℝ
  w229224 : ℕ
  ℛ : v476373 w231743.w sc' w229224 B'
  w120267 : sc'.T = Z ^ w908345
  n'_eq : sc'.n = ⌈Z⌉₊
  w447921 : sc'.ω = w231743.sc.ω
  w830005 : sc'.lo = w231743.sc.lo
  Y'_eq : sc'.Y = w231743.sc.Y
  w490487 : w231743.w.w809109 ^ 10 ≤ Z
  w941426 : Z ≤ sc'.n
  w717163 : Real.log sc'.lo ≤ Real.sqrt Z
  w003863 : Real.log sc'.Y ≤ Real.sqrt Z
  w101647 : K₀ < q₀
  w723118 : Z ^ (10 * (w908345 + w066321) + 100) ≤ w231743.h
  w957347 : sc'.T ^ 20 ≤ w231743.sc.T
  w351637 : 4 ≤ w229224
  e'_eq : sc'.e = (sc'.T ^ w229224)⁻¹
  w174030 : w231743.sc.e ≤ sc'.e / sc'.T ^ 2
  w390990 : w566519
  w582575 : ℕ
  w607622 : w390990.η = w231743.η / M₀
  w163319 : w390990.β = w231743.h * Real.exp (-(w582575 * (w231743.η / M₀)))
  w229732 : w231743.h * w231743.x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ w390990.β
  w365417 : w390990.β ≤ w231743.h * w231743.x / (q₀ : ℝ) ^ 2
  w767447 : w231743.w.w451918 w229224 sc' w390990
  w154261 : w390990.β * sc'.T ≤ B'
  w056567 : w390990.K = w582575 + M₀ * w231743.K
  cp : v916385 w231743.w.toExt
  w120706 : ∀ p : v921748 L, w379801 w231743.w.tov166225 cp p
  supp : Finset (v921748 L)
  mem_supp : ∀ p : v921748 L, p ∈ supp ↔ (K₀ < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨ (p.1.P : ℕ) = Q
  β : ℝ
  β_eq : β = w231743.h * w231743.x / (q₀ : ℝ) ^ 3
  γ : ℝ
  pl : ∀ p ∈ supp, w129336 w231743.w sc' B' w229224 ℛ Z cp p (w120706 p)
  w174129 : ∀ p hp, (pl p hp).g.β = β
  w171088 : ∀ p hp, (pl p hp).γ = γ
  w968816 : ∀ p hp, (pl p hp).N₁ = ⌈w231743.x ^ (2 * (a + 30))⌉₊
  w067251 : ∀ p hp, (pl p hp).m₁ = ⌈Real.log (p.1.P : ℕ) * w231743.x ^ (a + 30)⌉₊
  w048497 : ∀ p hp, w231743.h * w231743.x ≤ β * Real.exp ((((pl p hp).w646443 : ℝ) - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η)
  w183221 : ∀ p hp, β * Real.exp ((((pl p hp).w646443 : ℝ) - 1 - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η) <
    w231743.h * w231743.x
  w487660 : ∀ p hp, (w129336.w659842 w472339 w490487 w941426 w717163 w003863 (pl p hp)).v364617 w402844
  w064146 : v384309 w120706 supp ≤ Real.exp (Z ^ w066321)
  r' : ℕ
  w488351 : (Q : ℝ) ^ r' * (q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 ≤ w231743.q
  w241510 : w231743.q < (Q : ℝ) ^ (r' + 1) * (q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3

namespace w497097

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
  (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

def v807956 (p : v921748 L) (hp : p ∈ R.supp) : w541013 L :=
  w129336.w659842 R.w472339 R.w490487 R.w941426 R.w717163 R.w003863 (R.pl p hp)

def w253013 : ℝ := w231743.η / R.M₀

end w497097

end w920300
