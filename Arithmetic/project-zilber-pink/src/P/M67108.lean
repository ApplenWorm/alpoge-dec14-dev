import P.M09223
import P.M35199
import P.M64596

namespace w439130.w873140
def w879222 (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def w885786 (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * w879222 (c * n) ^ 2) *
  (128 * n ^ 3 * w879222 (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def w693083 (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * w885786 c n E ^ 2)
def w673512 (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def w262951 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (w673512 s k) (w564828.w783123 a s n k) + 1) * w564828.w783123 a s n k
def w761092 (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := w564828.w935577 (w262951 (w693083 L))
end w439130.w873140

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w075803 E
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)
open w357961.w560388.w846893 (v129527 w722469 w240864 w084218 w502878 w664217 ev)
open w357961.w080701 (w702044)

section w731238
variable {ι V : Type}
def w213154 (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : w689164 (w667447 ι V) :=
  .v350108 (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def w300223 (e : ℝ) : w667447 ι V → w667447 ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
def w714560 (x : ℝ) : w667447 ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
def v466245 (w441847 : V → ℝ) (r : v922959 ι V) : w689164 (w667447 ι V) := .atom (.t r.z r.T (w441847 r.z))

structure w877795 [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : w689164 (w667447 ι V) → w689164 (w667447 ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ w240864 p dep (w702044 p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ w084218 dep (w702044 p) (w664217 p (w702044 p) (y v)) (w502878 T) ((c - a - 2 * e) * N)) →
      ev (w702044 p) dep (w664217 p (w702044 p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (w213154 w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : w689164 (w667447 ι V)) (F : v129527 (w702044 p) dep), T.Nonempty → 3 * e ≤ a →
    K.v783589 (w667447.v364617 k) → w756867 K ≤ k → ev (w702044 p) dep (w664217 p (w702044 p) (y z)) F ≠ 0 →
    (∀ G ∈ w240864 p dep (w702044 p) 1 (3 * e * N), ∃ h : F * G ∈ w722469 p dep (w702044 p) N,
      (⟨F * G, h⟩ : w722469 p dep (w702044 p) N) ∈ w949381.w465421 p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end w731238

def w779380 (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : w816080, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (σ : ℝ)
      (X : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      w560388.v307400 ζ (σ ^ 2) → w080701.w369767 (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      w877795 p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        w919496.rel (G.w634623 s ζ X σ y (x.map (w300223 (1 / E)))) (G.w634623 s ζ X σ y (x'.map (w300223 (1 / E))))

section w976848
variable (T : w673368) (w441847 : T.V → ℝ)
def w903476 (len : w689164 (w667447 T.ι T.V) → w689164 (w667447 T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (v466245 w441847 r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (v466245 w441847 r) f.P + len (v466245 w441847 r) (.atom (.t r.z {f.ϖ} r.θ)))).sum + η
def w285098 (s : w816080) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → v023688 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w077423 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : w080701.w630197 p) (ζ : w745122 W T.n)
      (σ : ℝ) (X : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ w560388.v307400 ζ (σ ^ 2) ∧
      w080701.w369767 (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        w903476 T w441847 (fun x x' => w919496.rel (G.w634623 s ζ X σ y' x) (G.w634623 s ζ X σ y' x'))
          (fun v l => v023688 (y v l) / J) 0 (1 / m)
def w123803 (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → v023688 M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, w077423 T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, w093809 q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        w877795 p T.dep N e T.k y' len ∧ w903476 T w441847 len (fun v l => v023688 (y v l) / J) (2 * e) (1 / T.k)
def w522312 (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ w441847 r.z ∧ w441847 r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).v783589 (w714560 (2 * e))
end w976848

def w904974 (L : ℕ → ℕ → ℕ) : Prop := ∀ (T : w673368) (w441847 : T.V → ℝ) (s : w816080) (m : ℕ) (J : ℝ),
  w541061.v724991 T s m → (∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k) → L T.n m ≤ J → w285098 T w441847 s m (L T.n m) J
def w731778 (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : w673368) (w441847 : T.V → ℝ) (c E : ℕ), T.v855993 →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → w522312 T w441847 (1 / E) →
  w123803 T w441847 (1 / E) (F c T.n E T.k) (F c T.n E T.k)

def w871864 : Prop := v599322.w406620 → w904974 v599322.w384688
def w861263 : Prop := w779380 w885786 → ∀ L, w904974 L → w731778 (w693083 L)
def w035431 : Prop :=
  w846084.w158538 w846084.w892680 → ∀ F, w731778 F → w564828.w877623 w157367 (w262951 F)
def w304645 : Prop := w564828.w771819 → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (w564828.depth j + 1) ^ 2 ≤ m → L (w564828.depth j + 1) m ≤ m ^ K) →
  w564828.w710886 (w761092 L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (w564828.depth j + 1) ^ 2 * K)

end w439130.w873140
