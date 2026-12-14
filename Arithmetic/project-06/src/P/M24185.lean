import P.M08375
import P.M64596

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

def w399013 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : w143928 d n) {dep : ι → ℕ}
  (F : w536022 dep → v936915) (z : ι → ℤ) (g : w354531) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → w932892 (w060389 g F) (G.v099498 dep z F) p' →
  v234420.w836350 S F y e (p + p') m → v234420.w836350 S F (g⁻¹ • y) e p m
def w167966 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (w892880 : ι → ℕ) (z : ι → ℤ)
  (E : w536022 dep → w131897 → ZMod N), IsUnit (q : ZMod N) →
  (w369767 (fun ω α => E α ω) → w369767 fun ω α => w565990 q w892880 z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ w892880 l * y l = z l) → G.v099498 dep y (w565990 q w892880 0 E) = w565990 q w892880 z E
def w815743 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), (∀ z s t b, a.w021609 (a.w411932 z s t b)) ∧
  ∀ {α : Type} (U : α → w077784 A n (w536022 dep)) (x : w689164 α), (∀ i, a.w021609 (U i)) → a.w021609 fun P E => x.eval fun i => U i P E
def w505454 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ (N : ℕ) (s t : w036615 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.w765278 a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.w485201 50) 10 (K.Q ^ 10) →
  N * (K.v818239 a.w975828 (G.wt dep s t) - 3 * K.w485201 9 * K.lam * K.J) ≤ d.D y
def w600893 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ (w : w536022 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.w765278 a.F w x (K.w485201 60) 100 1 →
  w225675 x.w219048 ≤ K.Q * K.lam → w781854 d a.q a.Λ x ≤ 2 * K.w485201 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.w485201 4 ∧ -(K.w485201 4 * K.J) ≤ w389865 d a.q a.Λ (x.step l)
def w195148 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.Std → v088177 K dep τ → Nonempty a.w516549

def w973191 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  w660530 s t → K.w765278 (G.v099498 dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.w485201 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.w059462 (y.step l) (a.w411932 z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def w899548 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : w077784 A n (w536022 dep)) (ϱ w457498 : ℝ) (c c' : ℕ), a.w059462 T U ϱ c →
  (ϱ ≤ w457498 → c ≤ c' → a.w059462 T U w457498 c') ∧ (a.w059462 T' U' w457498 c' → c + c' ≤ K.Q ^ 9 →
    a.w059462 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.w059462 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def w977764 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → w077784 A n (w536022 dep)) (ϱ : ℝ) (c : ℕ) (x : w689164 α),
    x.v783589 (fun i => a.w059462 (f i) (U i) ϱ c) → w756867 x * (c + 1) ≤ K.Q ^ 9 →
    a.w059462 (x.eval f) (fun P E => x.eval fun i => U i P E) (w756867 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (w756867 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : w077784 A n (w536022 dep)) (ϱ w457498 : ℝ) (c c' : ℕ), a.w059462 T U ϱ c → a.w059462 T' U w457498 c' → c + c' ≤ K.Q ^ 9 →
    w919496.v560712 T T' ≤ 2 * (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60)
def w610055 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, (∀ (g : w354531) z s t (l : ℤ), w660530 s t → w932892 (w060389 g a.F) (G.v099498 dep z a.F) K.π →
    a.w059462 (w362792 A g ((V.x s t).step l)) (a.w411932 z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.w059462 (w362792 A g ((V.x s t).step l)) (a.w411932 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.v364617 x → a.w059462 (V.val x) (V.w253013 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.w059462 (V.val x) (a.w411932 x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def w609265 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, ∀ x : w689164 (G.v995607 dep (ι → ℤ)), x.v783589 a.v364617 → w756867 x ≤ K.Q →
  A.v968609 (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    v234420.w836350 K.S a.F ((N : ℝ≥0) • w560912.v777704 (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def w332726 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : w689164 (G.v995607 dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).w907786 p = 0 → w257245 K a.q a.Λ a.F ω p → x.v783589 a.v364617 → w756867 x ≤ K.Q →
  w389865 d a.q p (x.eval V.val) ≤ K.J * w530770 (w560912.v777704 (x.eval V.val)).w219048 (V.x 0 fun β => ω (G.w036615.v153197 β)).w219048 + K.w485201 3 * K.J
def v363350 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, ∀ t : w036615 dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.w485201 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : v235887 K dep τ} (V : a.w516549)
def w689839 : Prop := ∀ z (x : w689164 (G.v995607 dep (ι → ℤ))), a.w668408 z → x.v783589 a.v364617 → w756867 x ≤ K.Q → a.v494687 z (x.eval V.val) ≤ K.w485201 2 * K.J
def w875061 : Prop := ∀ z (x : G.v995607 dep (ι → ℤ)), a.w668408 z → a.v364617 x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ w885145 K a.q a.w892880 x.y) → -(K.w485201 2 * K.J) ≤ a.v494687 z (V.val x)
def w379737 : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : w036615 dep → ℝ≥0), a.w668408 z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.w036615.v153197 β = l then 1 else 0) →
  w175802.w862484 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.w485201 2 * K.J
def w607541 : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : w689164 (G.v995607 dep (ι → ℤ))), a.w668408 z → a.w769482 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.v783589 a.v364617 → x'.v783589 a.v364617 → w756867 x + w756867 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.w036615.v153197 β), γ⟩ ≤ x'.eval V.val →
  w628717 A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * w919496.rel (x.eval V.val) (x'.eval V.val) -
    a.v494687 z (x.eval V.val) - a.v494687 0 (x'.eval V.val) + K.w485201 2 * K.J
def w784696 : Prop := ∀ (𝒲 : List (w689164 (G.v995607 dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.v783589 a.v364617) → (𝒲.map w756867).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : w536022 dep → w131897 → ZMod ((P : ℕ) ^ n), w369767 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |w919496.val (x.eval V.val) -
      w919496.val (x.eval fun i => a.w411932 i.y i.s i.t (i.β * K.sig) P E)| ≤ w756867 x * (6 / (K.Q : ℝ) ^ 4)
end

def w188647 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, w689839 V
def w862060 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, w875061 V
def v567216 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.Std → v088177 K dep τ → ∀ V : a.w516549, w379737 V
def Liouville : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, w607541 V
def v760493 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : v235887 K dep τ), K.w306008 → v088177 K dep τ → ∀ V : a.w516549, w784696 V

def w136368 {ι V : Type} (q : ℕ) (w892880 : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (w892880 l - e v l)
def w650215 : Prop := ∀ {A : v746865} {d : v622112 A} (T : w673368) (K : v479324 d T.n) (s : w560388.w816080) (m : ℕ),
  w541061.v724991 T s m → K.Q = 100 * m ^ 3 → v088177 K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def w110496 : Prop := ∀ {A : v746865} {d : v622112 A} (T : w673368) {K : v479324 d T.n} (a : v235887 K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.w306008 → K.Q ^ 12 ≤ Q' → w077423 T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.w892880 l) ∧ (∀ v, a.w668408 (w136368 a.q a.w892880 y e v)) ∧ w136368 a.q a.w892880 y e T.o = 0 ∧
    ∀ v ∈ T.small, w885145 K a.q a.w892880 (w136368 a.q a.w892880 y e v)
def w470420 : Prop := ∀ {A : v746865} {d : v622112 A} (T : w673368) {K : v479324 d T.n} (a : v235887 K T.dep T.τ) (V : a.w516549)
  (s : w560388.w816080) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.w306008 → w541061.v724991 T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → w077423 T Q' K.J a.q y e → (∀ r ∈ T.rules, a.w769482 r.ω) → w689839 V → w875061 V → w379737 V → w607541 V →
  ∃ L : w541061.w182208 T s m (fun v l => v023688 (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : w689164 (w541061.w588642 T), w919496.val (x.eval L.val) =
      w919496.val ((x.map (G.v995607.map fun v : w541061.w300491 T => w136368 a.q a.w892880 y e v.1)).eval V.val)
def w369582 : Prop := ∀ {A : v746865} {d : v622112 A} (T : w673368) (K : v479324 d T.n) (s : w560388.w816080) (m Q' : ℕ), K.Std →
  w541061.v724991 T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → w541061.w436298 T s m Q' K.J

end w439130.E.w816080
