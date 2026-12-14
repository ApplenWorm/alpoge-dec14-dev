import P.M83752
import P.M74154

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)
open w439130.E.w816080 (w660530)
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

def w815743 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ),
  (∀ z (s t : w036615 dep → ℝ≥0) b, w021609 (w411932 K z s t b)) ∧
  ∀ {α : Type} (U : α → w077784 K dep) (x : w689164 α), (∀ i, w021609 (U i)) → w021609 (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
def w505454 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ (N : ℕ) (s t : w036615 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.w765278 a.F (K.w581994 (w536022 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.w485201 50) 10 (K.Q ^ 10) →
  N * (K.v818239 a.w975828 (G.wt dep s t) - 3 * K.w485201 9 * K.lam * K.J) ≤ A.D y
def w600893 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ (w : w536022 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.w765278 a.F (K.w581994 (w536022 dep)) w x (K.w485201 60) 100 1 →
  w225675 x.w219048 ≤ K.Q * K.lam → A.w781854 a.q a.Λ x ≤ 2 * K.w485201 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.w485201 4 ∧ -(K.w485201 4 * K.J) ≤ A.w389865 a.q a.Λ (x.step l)
def w195148 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.Std → v088177 K dep τ → Nonempty a.w516549

def w973191 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : w036615 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  w660530 s t → K.w765278 a.F (w346892 K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.w485201 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.w059462 (y.step l) (w411932 K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def w899548 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : w077784 K dep) (ϱ w457498 : ℝ) (c c' : ℕ), a.w059462 T U ϱ c →
  (ϱ ≤ w457498 → c ≤ c' → a.w059462 T U w457498 c') ∧ (a.w059462 T' U' w457498 c' → c + c' ≤ K.Q ^ 9 →
    a.w059462 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.w059462 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def w977764 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → w077784 K dep) (ϱ : ℝ) (c : ℕ) (x : w689164 α),
    x.v783589 (fun i => a.w059462 (f i) (U i) ϱ c) → w756867 x * (c + 1) ≤ K.Q ^ 9 →
    a.w059462 (x.eval f) (fun P E => x.eval fun i => U i P E) (w756867 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (w756867 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : w077784 K dep) (ϱ w457498 : ℝ) (c c' : ℕ), a.w059462 T U ϱ c → a.w059462 T' U w457498 c' → c + c' ≤ K.Q ^ 9 →
    w919496.v560712 T T' ≤ 2 * (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60)
def w610055 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, (∀ (g : w354531) z s t (l : ℤ), w660530 s t → w932892 (w060389 g a.F) (v987712 (w093002 K dep z) a.F) K.π →
    a.w059462 (A.w362792 g ((V.x s t).step l)) (w411932 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.w059462 (A.w362792 g ((V.x s t).step l)) (w411932 K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.v364617 x → a.w059462 (V.val x) (V.w253013 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.w059462 (V.val x) (w411932 K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def w609265 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, ∀ x : w689164 (G.v995607 dep (ι → K.C → ℤ)), x.v783589 a.v364617 → w756867 x ≤ K.Q →
  A.v968609 (x.eval V.val) ∧ -A.v957260 (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.w836350 a.F ((N : ℝ≥0) • w560912.v777704 (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def w332726 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : w689164 (G.v995607 dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.v132842 a.q).w907786 p = 0 → w257245 K a.q a.Λ a.F ω p → x.v783589 a.v364617 → w756867 x ≤ K.Q →
  A.w389865 a.q p (x.eval V.val) ≤ K.J * w530770 (w560912.v777704 (x.eval V.val)).w219048 (V.x 0 fun β => ω (G.w036615.v153197 β)).w219048 + K.w485201 3 * K.J
def v363350 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, ∀ t : w036615 dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.w485201 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : v235887 K dep τ} (V : a.w516549)
def w689839 : Prop := ∀ z (x : w689164 (G.v995607 dep (ι → K.C → ℤ))), a.w668408 z → x.v783589 a.v364617 → w756867 x ≤ K.Q → a.v494687 z (x.eval V.val) ≤ K.w485201 2 * K.J
def w875061 : Prop := ∀ z (x : G.v995607 dep (ι → K.C → ℤ)), a.w668408 z → a.v364617 x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ w885145 K a.q a.w892880 x.y) → -(K.w485201 2 * K.J) ≤ a.v494687 z (V.val x)
def w379737 : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.v129527) (G : ℕ) (g b : ℝ) (s : w036615 dep → ℝ≥0), a.w668408 z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → w370835 (u ^ G) = G * w370835 u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if w439130.G.w036615.v153197 β = l then 1 else 0) →
  A.B.w955899 a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.w485201 2 * K.J
def w607541 : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : w689164 (G.v995607 dep (ι → K.C → ℤ))), a.w668408 z → a.w769482 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.v783589 a.v364617 → x'.v783589 a.v364617 → w756867 x + w756867 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.w036615.v153197 β), γ⟩ ≤ x'.eval V.val →
  A.B.w628717 a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * w919496.rel (x.eval V.val) (x'.eval V.val) -
    a.v494687 z (x.eval V.val) - a.v494687 0 (x'.eval V.val) + K.w485201 2 * K.J
def w784696 : Prop := ∀ (𝒲 : List (w689164 (G.v995607 dep (ι → K.C → ℤ)))) (M : A.v129527), (∀ x ∈ 𝒲, x.v783589 a.v364617) → (𝒲.map w756867).sum ≤ K.Q → M ≠ 0 →
  w370835 M ≤ K.Q * K.J → ∀ M' : A.v129527, M' ≠ 0 → w168457 M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : w648824 A n P (w536022 dep × K.C), w369767 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |w919496.val (x.eval V.val) -
      w919496.val (x.eval fun i => w411932 K i.y i.s i.t (i.β * K.sig) P E)| ≤ w756867 x * (6 / (K.Q : ℝ) ^ 4)
end

def w188647 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, w689839 V
def w862060 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, w875061 V
def v567216 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, w379737 V
def Liouville : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, w607541 V
def v760493 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, w784696 V

def w650215 : Prop := ∀ {A : v166225} (T : w673368) (K : v479324 A T.n) (s : w560388.w816080) (m : ℕ),
  E.w541061.v724991 T s m → K.Q = 100 * m ^ 3 → v088177 K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ w197654 : List T.V, w197654.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ w197654) ∧
      ∀ x ∈ E.w541061.w395860 T s, x.v783589 fun i => i.y.1 ∈ w197654
structure w895842 {A : v166225} {T : w673368} {K : v479324 A T.n} (a : v235887 K T.dep T.τ) (w197654 : List T.V) (y : T.V → T.ι → A.v129527)
    (e : T.V → T.ι → ℕ) (m₀ : A.v129527) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ w168457 m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.w892880 l
  adm : ∀ v, a.w668408 (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, w885145 K a.q a.w892880 (c v)
  val : ∀ v ∈ w197654, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.v129527) ^ (a.w892880 l - e v l) * y v l
def w110496 : Prop := ∀ {A : v166225} (T : w673368) {K : v479324 A T.n} (a : v235887 K T.dep T.τ) (Q' : ℕ) (M : A.v129527)
  (w197654 : List T.V) (y : T.V → T.ι → A.v129527) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → w197654.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → w639301 T Q' K.J a.q M y e → ∃ m₀ c, w895842 a w197654 y e m₀ c
def w470420 : Prop := ∀ {A : v166225} (T : w673368) {K : v479324 A T.n} (a : v235887 K T.dep T.τ) (V : a.w516549)
  (s : w560388.w816080) (m Q' : ℕ) (M m₀ : A.v129527) (w197654 : List T.V) (y : T.V → T.ι → A.v129527) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.w306008 → E.w541061.v724991 T s m → w184612 T → K.Q = 100 * m ^ 3 → M ≠ 0 → w808259 K a.q M →
  w639301 T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ w197654 ∧ a.w769482 r.ω) → w895842 a w197654 y e m₀ c → w689839 V → w875061 V →
  w379737 V → w607541 V → ∃ L : E.w541061.w182208 T s m (fun v l => w370835 (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : w689164 (E.w541061.w588642 T), w919496.val (x.eval L.val) =
      w919496.val ((x.map (G.v995607.map fun v : E.w541061.w300491 T => c v.1)).eval V.val)
def w167966 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (P : A.w682678)
  (E : w648824 A n P (w536022 dep × K.C)) (u : ι → v608917 P.1), P ∈ K.S.W → w369767 (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : w536022 dep → w536022 dep × K.C → v608917 P.1, w012146 (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → v608917 P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → w130487 (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = w411932 K z s t (b * K.sig) P E
def w369582 : Prop := ∀ {A : v166225} (T : w673368) (K : v479324 A T.n) (s : w560388.w816080) (m Q' : ℕ), K.Std →
  E.w541061.v724991 T s m → w184612 T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → w561528 A.F T s m Q' K.J

end w439130.w906888.w682013.v992012
