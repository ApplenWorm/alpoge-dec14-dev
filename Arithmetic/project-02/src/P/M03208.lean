import P.M87657
import P.M16871
import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w494574
open Order v256363 w823593 Complex

variable {k d n : ℕ}

def w802733 (D : ℕ) (u : w490443 k d n) (i : Fin D) : ℂ := (v730958 u.1.2 * ∏ i, (X - C (u.2 i).1)).coeff i

abbrev w514595 (k d n : ℕ) : Type := {u : w490443 k d n // u.w767388}

def w514595.w482450 (u : w514595 k d n) : w823593.w767388 k d := ⟨u.1.1, u.2.1⟩

def w176398 (S : Frame k d) (u : w209440 k d) (z : ℂ × ℂ) (v : Fin k) : Prop :=
  Tendsto (fun b => S.Y v (u, b, z.1.im)) (𝓝[>] z.1.re) (𝓝 z.2)

def w237409 : Prop := ∀ k d n D : ℕ, 0 < k → D = d + n → AnalyticOnNhd ℂ (w802733 D : w490443 k d n → _) univ ∧
  ∀ u : w490443 k d n, v730958 (w802733 D u) = v730958 u.1.2 * ∏ i, (X - C (u.2 i).1) ∧ (u.w767388 → (v730958 (w802733 D u)).Separable) ∧
    ∀ (κ : ℂ) (y : Fin D → ℂ), v730958 (w802733 D u) = ∏ i, (X - C (y i)) →
      v730958 (w802733 D (u.v563462 κ)) = ∏ i, (X - C (κ ^ k * y i))

def w313086 : Prop := ∀ k d n : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × w490443 k d n => w.2.v563462 w.1) univ ∧
  ∀ (u : w490443 k d n) (κ : ℂ), u.v563462 1 = u ∧ (∀ κ', u.v563462 (κ' * κ) = (u.v563462 κ).v563462 κ') ∧
    (κ ≠ 0 → ((u.v563462 κ).v645707 ↔ u.v645707) ∧ ((u.v563462 κ).w767388 ↔ u.w767388) ∧ ((u.v563462 κ).w206673 ↔ u.w206673)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → w490443 k d n, w490443.w519440 (fun s => (v s).v563462 κ) → w490443.w519440 v)

def w437155 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : w209440 k d), 0 < k → ∀ z ∈ u.w482450 univ,
  (∃! v, w176398 S u z v) ∧ ∀ v, w176398 S u z v → ∀ᶠ b in 𝓝[>] z.1.re, ∀ᶠ w in 𝓝 (u, z), w.2 ∈ w.1.w482450 univ →
    ∀ v', w176398 S w.1 w.2 v' → ∀ᶠ b' in 𝓝[>] w.2.1.re, w668408 w.1 b' b w.2.1.im ∧ S.M w.1 b' b w.2.1.im v' = v

structure w653334 (k d n : ℕ) extends w032377 k (d + 2) where
  R' : v352400 (d + n + 2)
  all : w514595 k (d + 2) n → v114827 (d + n + 2)
  all_eq : ∀ u, (all u).1 = w802733 _ u.1
  j : w514595 k (d + 2) n → Fin (d + 2) ↪o Fin (d + n + 2)
  m : w514595 k (d + 2) n → Fin n → Fin (d + n + 2)
  ε' : w514595 k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k)
  branch : ∀ u i, R'.y (all u) (j u i) = R.y u.w482450.v717013 i
  point : ∀ u i, R'.y (all u) (m u i) = (u.1.2 i).1 ∧ ∃ v, w176398 S u.1.1 (u.1.2 i) v ∧ ε' u (m u i) = s(v, v)
  cover : ∀ u p, p ∉ range (j u) ↔ p ∈ range (m u)
  extend : ∀ u, w024565 (j u) (ε u.w482450) (ε' u)

def w840743 : Prop := ∀ k d n : ℕ, 0 < k → k ≤ d + 2 → Nonempty (w653334 k d n)

open Classical in
def w924574 : Prop := ∀ (k d n : ℕ) (Q : w653334 k d n), Continuous Q.all ∧ ∀ u, w447035 (Q.ε' u) ∧
  (∀ v, ¬v556251 (Q.ε u.w482450) .univ v ∧ ¬v556251 (Q.ε' u) .univ v) ∧ ∀ a b h v, w668408 u.1.1 a b h → Q.S.M u.1.1 a b h v =
    v380217 (Q.ε' u) v (v394181 {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})

def w292662 : Prop := ∀ (k d n : ℕ) (Q : w653334 k d n),
  (∀ u, ∀ᶠ u' in 𝓝 u, w891620 (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u')) ∧ ∀ (x : ℝ → w514595 k (d + 2) n) φ,
    Continuous x → w750543 Q.R'.K (Q.all ∘ x) φ → w891620 φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi)))

def w653334.w163708 (Q : w653334 k d n) (A : v298554 (w514595 k (d + 2) n)) (Ω : Set (w514595 k (d + 2) n)) (v : Fin k) : Prop :=
  IsClopen Ω ∧ ∀ (x : ℝ → w514595 k (d + 2) n) φ g, Continuous x → x 0 ∈ Ω → w750543 Q.R'.K (Q.all ∘ x) φ → v296056 A x g →
    (g = 1 ↔ w847327 φ (Q.ε' (x 0))) ∧ ∀ w (l : ℤ), w932892 (Q.ε' (x 0)) .univ v w →
      φ w = (v394181 .univ ^ (k * l))⁻¹ * w * v394181 .univ ^ (k * l) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - l

def w686272 : Prop := ∀ (k d n : ℕ) (Q : w653334 k d n) u v, ∃ A Ω, u ∈ Ω ∧ Q.w163708 A Ω v

def w164579 (u : w490443 k d n) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := v916798 u.1 L a β ∧ ∀ i, ∃ t < L, (u.2 i).1 = β t

def w334087 : Prop := ∀ (k d n : ℕ) (u : w490443 k d n), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  w164579 (u.v563462 (exp (η * I))) L a β

def w828779 (y : Fin d → ℂ) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (y i).re ∈ Ioo (a (col i)) (a (col i + 1))

def w916042 : Prop := ∀ (d : ℕ) (R : v352400 d) (x : ℝ → v114827 d) L (a : ℕ → ℝ) col φ, StrictMono a → Continuous x →
  (∀ θ, ∃ col', w828779 (R.y (x θ)) L a col') → w828779 (R.y (x 0)) L a col → w750543 R.K x φ → ∀ t,
    φ (v394181 {i | col i ≤ t}) = v394181 {i | col i ≤ t} ∧ φ (v394181 {i | col i = t}) = v394181 {i | col i = t}

def w623087 (P : ∀ {k d n : ℕ}, w653334 k d n → w490443 k (d + 2) n → ℕ → (ℕ → ℝ) → (ℕ → ℂ) → w514595 k (d + 2) n → Prop) :
    Prop := ∀ (k d n : ℕ) (Q : w653334 k d n) u₀ L a β, w164579 u₀ L a β → ∃ O ∈ 𝓝 u₀, ∀ u, u.1 ∈ O → P Q u₀ L a β u

def w020273 : Prop := w623087 fun Q u₀ L a β u => (∃ col, w828779 (Q.R'.y (Q.all u)) L a col) ∧
  ∀ col, w828779 (Q.R'.y (Q.all u)) L a col → w291932 Q.R u.w482450 L a (col ∘ Q.j u) ∧
    (∀ i, β (col (Q.m u i)) = (u₀.2 i).1) ∧
    ∀ t < L, (u₀.1.w192684 (β t) ↔ ∀ v, v556251 (Q.ε u.w482450) {i | col (Q.j u i) = t} v)

def w655106 : Prop := w623087 fun Q u₀ L a _ u => ∀ col t i i', w828779 (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t →
  col (Q.m u i') = t → ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ v121055 {p | col p = t}, v380217 (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
    u₀.2 i = u₀.2 i'

def w699217 : Prop := w623087 fun Q u₀ _ _ _ u => ∀ i i', (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
  Q.ε' u (Q.m u i) = Q.ε' u (Q.m u i')

def w610639 : Prop := w623087 fun Q u₀ L a _ u => ∀ col, w828779 (Q.R'.y (Q.all u)) L a col →
  (u₀.v645707 → ∀ p v, v556251 (Q.ε' u) (v108763 col p) v) ∧ (u₀.w206673 → (∀ p v, v556251 (Q.ε' u) (v108763 col p) v) → u₀.v645707)

def w709636 : Prop := ∀ (k d n : ℕ) (Q : w653334 k d n) (u : ℂ → w490443 k (d + 2) n) L a β v, ContinuousAt u 0 →
  w164579 (u 0) L a β → ¬w490443.w519440 u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ w col, w.1 = u s → w828779 (Q.R'.y (Q.all w)) L a col →
    ∃ l t : ℕ, w932892 (Q.ε' w) .univ v (v394181 .univ ^ l * v394181 {p | col p ≤ t})

def w516629 (P : ∀ {k d n : ℕ}, v298554 (w514595 k d n) → Set (w514595 k d n) → Prop) : Prop :=
  ∀ (k d n : ℕ) (Q : w653334 k d n) A Ω v, Q.w163708 A Ω v → P A Ω

def w440146 : Prop := w516629 fun {k d n} A Ω => ∀ u₀ : w490443 k d n, u₀.v645707 → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → v296056 A x g → g = 1

def w041997 : Prop := w516629 fun {k d n} A Ω => ∀ (H : ℝ × ℂ → w490443 k d n) x x' g, Continuous H →
  (∀ w, (H w).v645707) → (∀ l, H (2 * Real.pi, l) = H (0, l)) →
  (∀ θ, {l | ¬(H (θ, l)).w767388}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) → x 0 ∈ Ω → v296056 A x g →
    x' 0 ∈ Ω ∧ v296056 A x' g

def w031255 : Prop := w516629 fun {k d n} A Ω => ∀ (u : ℂ → w490443 k d n) (e : ℤ), AnalyticAt ℂ u 0 →
  ¬w490443.w519440 u → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = (u (circleMap 0 r θ)).v563462 (circleMap 0 r θ ^ e)) → v296056 A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def w216650 : Prop := w516629 fun {k d n} A Ω => ∀ u : ℂ → w490443 k d n, AnalyticAt ℂ u 0 → (u 0).w206673 →
  ¬(u 0).v645707 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).w767388) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = u (circleMap 0 r θ)) → v296056 A x g → g ≠ 1

def w126741 : Prop := w516629 fun {k d n} A Ω => ∀ (y : ℂ → w514595 k d n) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → w490443.w887255 (fun s => (y s).1) N e u →
    A.v858877 y (A.w648708 (-(e / N))) ∧ A.v858877 y fun g => g = 1 ↔ e = 0 ∧ (u 0).v645707

end w439130.w705092.w494574
