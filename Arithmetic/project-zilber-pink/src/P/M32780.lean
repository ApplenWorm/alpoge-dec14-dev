import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

namespace w470420

theorem w290756 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem w848154 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem w081550 {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem w968766 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem w342120 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem w861358 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem w480385 {l lm g r σ J : ℝ} (hσ : 0 < σ) (w513829 : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ w513829)]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem w992383 {Γ X io Ψ₁ w280407 e σ J ε : ℝ} (hσ : 0 < σ) (w513829 : 0 < J) (w152338 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - w280407 + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - w280407 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ w513829
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have w316332 : σ * J * (0 - Ψ₁ / (σ * J) - w280407 / (σ * J) + ε) = -Ψ₁ - w280407 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, w316332]
  linarith

theorem w295531 {w937499 g σ J w265480 w794754 w741447 len io X Γ Ψ₁ w280407 e e' ε : ℝ} (hσ : 0 < σ) (w513829 : 0 < J)
    (w966046 : 0 ≤ X) (hX1 : X ≤ 1) (w161208 : 0 ≤ w937499) (hG : 0 ≤ w265480) (w464893 : 0 ≤ w794754) (hx : g * σ ≤ w265480 + 1)
    (w800729 : w265480 * (w937499 - w794754) ≤ w741447) (hix : w741447 * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - w280407 + e)
    (w351366 : w265480 * w794754 + w937499 ≤ e') (w032394 : e + e' ≤ ε * (σ * J)) :
    (w937499 / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - w280407 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ w513829
  have h1 : w937499 * (g * σ) * X ≤ w937499 * (w265480 + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx w161208) w966046
  have h2 : w265480 * (w937499 - w794754) * X ≤ w741447 * X := mul_le_mul_of_nonneg_right w800729 w966046
  have h3 : (w265480 * w794754 + w937499) * X ≤ w265480 * w794754 + w937499 :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG w464893) w161208) hX1
  have e1 : w937499 * (w265480 + 1) * X = w265480 * (w937499 - w794754) * X + (w265480 * w794754 + w937499) * X := by ring
  have key : w937499 * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - w280407 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((w937499 / J * g - Γ) * X) = w937499 * (g * σ) * X - Γ * σ * J * X := by field_simp
  have w316332 : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - w280407 / (σ * J) + ε) =
      len - Ψ₁ - w280407 + ε * (σ * J) := by field_simp
  rw [eL, w316332]
  exact key

section w626514
variable {A : v166225} {n : ℕ} {K : v479324 A n}

theorem w318790 (h : K.w306008) : K.w485201 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.w861241.1
  have hl := h.w885716
  have hQ := h.w654653 2
  have e : K.w485201 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [v479324.w306008.w759747]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.w815583 hQ, e]
  linarith

theorem w931204 (h : K.w306008) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.w861241.1
  have hl := h.w582702
  have hQ := h.w654653 2
  have w513829 : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.w189020 (by norm_num : 2 < 60)).trans h.w144903
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have w382417 : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.w705503.le
  rw [div_le_div_iff₀ (mul_pos h.w815583 h.w705503) hQ]
  linarith

theorem w439480 {m : ℕ} (h : K.w306008) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.w118401
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have w669174 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have w911673 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [w669174, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem w447798 {m : ℕ} (h : K.w306008) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.w485201 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := w318790 h
  have a2 := w931204 h
  have a3 := w439480 h hQ
  have hσ := h.w815583
  have w513829 := h.w705503
  have hc : 0 < K.sig * K.J := mul_pos hσ w513829
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have w747348 : K.w485201 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have w583709 : K.w485201 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right w747348 w513829.le
    have w462446 : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have w747348 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have w583709 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

theorem w393897 (h : K.w306008) : K.Q * K.sig * K.S.w794754 + K.J / 2 ≤ 2 * (K.w485201 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.w861241.2, h.w885716]
  have w464893 := h.w846178.2.1
  have w574043 : K.S.w794754 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.w846178.1, h.w846178.2.2.1]
  have hQ := h.w955518
  have a1 : K.Q * K.sig * K.S.w794754 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) w574043 w464893 (mul_nonneg hQ.le h.w885716.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.w485201 60 * K.J := by
    rw [v479324.w306008.w759747]
    ring
  have a2 : K.Q * K.w485201 60 = K.w485201 59 := h.w825735 59
  have a3 : K.w485201 59 ≤ K.w485201 2 := h.w841343 (by norm_num)
  have w560602 : 1 ≤ K.w485201 2 := h.w829988 (by norm_num)
  have w513829 := h.w705503
  have w531508 : K.w485201 59 * K.J ≤ K.w485201 2 * K.J := mul_le_mul_of_nonneg_right a3 w513829.le
  have w142267 : K.J ≤ K.w485201 2 * K.J := le_mul_of_one_le_left w513829.le w560602
  rw [e, a2] at a1
  linarith

end w626514

section w731238
variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : v235887 K dep τ}

theorem w833640 (V : a.w516549) (x : G.v995607 dep (ι → K.C → ℤ)) : A.v968609 (V.val x) :=
  v166225.w450670 _ ((V.fin _ _).2 _)

theorem w151701 {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.v968609 (f i)) (x : w689164 α) :
    A.v968609 (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact v166225.w842092 ih ih'
  | inf x y ih ih' => exact v166225.w067405 ih ih'

theorem w095179 (S S' : A.M.Sub Unit) : 0 ≤ w919496.rel S S' ∧ w919496.rel S S' ≤ 1 := by
  have h1 : w919496.val (S ⊓ S') ≤ w919496.val S := w919496.strict.monotone inf_le_left
  have h2 : w919496.val S ≤ w919496.val (⊤ : A.M.Sub Unit) := w919496.strict.monotone le_top
  have h3 : w919496.val (⊥ : A.M.Sub Unit) ≤ w919496.val (S ⊓ S') := w919496.strict.monotone bot_le
  have h4 : w919496.val (⊥ : A.M.Sub Unit) = 0 := w694147.val_bot
  have h5 : w919496.val (⊤ : A.M.Sub Unit) = 1 := A.v296260
  unfold w919496.rel
  constructor <;> linarith

end w731238

section w673368
variable {A : v166225} {T : w673368} {K : v479324 A T.n} {a : v235887 K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)

def w987851 (x : E.w541061.w588642 T) : G.v995607 T.dep (T.ι → K.C → ℤ) :=
  G.v995607.map (fun v : E.w541061.w300491 T => c v.1) x

def w171846 (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c

variable {c}

theorem w020996 (V : a.w516549) (x : w689164 (E.w541061.w588642 T)) :
    A.v968609 (x.eval fun b => V.val (w987851 c b)) :=
  w151701 (fun _ => w833640 V _) x

theorem w832378 (hz : c T.o = 0) (s t : w036615 T.dep → ℝ≥0) (β : ℝ) :
    w987851 c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.v995607 T.dep (T.ι → K.C → ℤ))) hz

theorem w843457 (hz : c T.o = 0) (s : w560388.w816080) (ϖ : T.ι) (g θ : ℝ) :
    w987851 c (G.w816080.w305471 T.dep s (0 : E.w541061.w300491 T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.w036615.v153197 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.o097893 T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.w036615.v153197 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.o097893 T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.v995607 T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem w165635 (hadm : ∀ v, a.w668408 (c v)) : ∀ o, a.w668408 (w171846 c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem w104796 {m : ℕ} (hadm : ∀ v, a.w668408 (c v)) {b : E.w541061.w588642 T}
    (hb : E.w541061.w588642.v364617 T m b) : a.v364617 (w987851 c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem w239358 {m : ℕ} (hadm : ∀ v, a.w668408 (c v)) {x : w689164 (E.w541061.w588642 T)}
    (hx : x.v783589 (E.w541061.w588642.v364617 T m)) : (x.map (w987851 c)).v783589 a.v364617 :=
  w689164.v783589.v011456 (q' := a.v364617) (g := fun b => w689164.atom (w987851 c b))
    (fun _ hb => w104796 hadm hb) hx

theorem w841686 {m : ℕ} (hz : c T.o = 0) (w740289 : ∀ v ∈ T.small, w885145 K a.q a.w892880 (c v)) :
    ∀ (o : Option T.V) (b : E.w541061.w588642 T), E.w541061.w588642.v364617 T m b → E.w541061.w588642.v561655 T o b →
      (w987851 c b).y = w171846 c o ∨ ((w987851 c b).y = 0 ∧ (w987851 c b).s ≤ (w987851 c b).t) ∨
        (w171846 c o = 0 ∧ w885145 K a.q a.w892880 (w987851 c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, w740289 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.w541061.w588642.v414455 T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz

theorem w044853 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : w689164 (E.w541061.w588642 T)}
    (hw : w756867 x ≤ 35 * m ^ 3) :
    w756867 (x.map (w987851 c)) ≤ K.Q := by
  rw [w560388.w779380.w935253, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem w561268 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : w689164 (E.w541061.w588642 T)}
    (hw : w756867 x + w756867 x' ≤ 35 * m ^ 3) :
    w756867 (x.map (w987851 c)) + w756867 (x'.map (w987851 c)) ≤ K.Q := by
  rw [w560388.w779380.w935253, w560388.w779380.w935253, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

end w673368


section w262670
variable {A : v166225} {T : w673368} {K : v479324 A T.n} {a : v235887 K T.dep T.τ} {Q' : ℕ} {M : A.v129527}
  {y : T.V → T.ι → A.v129527} {e : T.V → T.ι → ℕ}

def w835626 (s : w560388.w816080) (K : v479324 A T.n) (f : w439130.w793557 T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊

def w469831 (y : T.V → T.ι → A.v129527) (s : w560388.w816080) (K : v479324 A T.n) (r : w439130.v922959 T.ι T.V)
    (f : w439130.w793557 T.ι T.V) : A.v129527 :=
  y r.z f.ϖ ^ w835626 s K f

theorem w464181 (w573381 : w639301 T Q' K.J a.q M y e) {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules)
    {f : w439130.w793557 T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((w573381.w031609 r hr) f hf).1

theorem w662624 (hM : M ≠ 0) (w573381 : w639301 T Q' K.J a.q M y e) {r : w439130.v922959 T.ι T.V}
    (hr : r ∈ T.rules) {f : w439130.w793557 T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ w464181 w573381 hr hf))

theorem w494741 {s : w560388.w816080} (hM : M ≠ 0) (w573381 : w639301 T Q' K.J a.q M y e)
    {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) {f : w439130.w793557 T.ι T.V} (hf : f ∈ r.pl) :
    w469831 y s K r f ≠ 0 :=
  pow_ne_zero _ (w662624 hM w573381 hr hf)

theorem w112575 {s : w560388.w816080} {m : ℕ} (hK : K.w306008) (hT : E.w541061.v724991 T s m)
    (w573381 : w639301 T Q' K.J a.q M y e) {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules)
    {f : w439130.w793557 T.ι T.V} (hf : f ∈ r.pl) : w370835 (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((w573381.w031609 r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have w513829 := hK.w705503
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left w513829.le (by linarith)
  linarith

theorem w487685 (s : w560388.w816080) (K : v479324 A T.n) (f : w439130.w793557 T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (w835626 s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ w835626 s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩

variable {m₀ : A.v129527} {w197654 : List T.V} {c : T.V → T.ι → K.C → ℤ}

theorem w235626 (w573381 : w639301 T Q' K.J a.q M y e) (hc : w895842 a w197654 y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun w573381.zero l)

theorem w585357 (w573381 : w639301 T Q' K.J a.q M y e) (hc : w895842 a w197654 y e m₀ c)
    {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases w573381.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0

theorem w268171 (hM : M ≠ 0) (w573381 : w639301 T Q' K.J a.q M y e) (hc : w895842 a w197654 y e m₀ c)
    {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ w197654) {f : w439130.w793557 T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (w662624 hM w573381 hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero

end w262670

section Laws
variable {A : v166225} {T : w673368} {K : v479324 A T.n} {a : v235887 K T.dep T.τ} {Q' : ℕ} {M m₀ : A.v129527}
  {w197654 : List T.V} {y : T.V → T.ι → A.v129527} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}

theorem w292732 (V : a.w516549) (s : w560388.w816080) (m : ℕ) (hK : K.w306008)
    (hT : E.w541061.v724991 T s m) (w313712 : w184612 T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (w800729 : w808259 K a.q M)
    (w573381 : w639301 T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ w197654 ∧ a.w769482 r.ω)
    (hc : w895842 a w197654 y e m₀ c) (w753540 : w607541 V) (w463900 : ∀ x : A.v129527, 0 ≤ w370835 x)
    (w374840 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) (x x' : w689164 (E.w541061.w588642 T))
    (hx : x.v783589 (E.w541061.w588642.v364617 T m)) (hx' : x'.v783589 (E.w541061.w588642.v364617 T m))
    (hw : w756867 x + w756867 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (w987851 c b)) ≤
      V.val (w987851 c ⟨0, 0, Pi.single β 1, 0⟩))
    (w469651 : ((x.eval fun b => V.val (w987851 c b)) ⊔ (x'.eval fun b => V.val (w987851 c b))) ⊓
      V.val (w987851 c (G.w816080.v036057 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (w987851 c b))) :
    ((r.pl.map fun f => w370835 (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        w919496.rel (x.eval fun b => V.val (w987851 c b)) (x'.eval fun b => V.val (w987851 c b)) ≤
      (r.pl.map fun f => A.B.w955899 a.q (w469831 y s K r f) (x.eval fun b => V.val (w987851 c b))
          (x'.eval fun b => V.val (w987851 c b)) / (K.sig * K.J)).sum -
        a.v494687 (c r.z) (x.eval fun b => V.val (w987851 c b)) / (K.sig * K.J) -
        a.v494687 0 (x'.eval fun b => V.val (w987851 c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := w235626 w573381 hc
  have hβ' : ∀ β, (x.map (w987851 c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [w689164.v803917, ← w832378 hz]
    exact hβ β
  have w889936 : ((x.map (w987851 c)).eval V.val ⊔ (x'.map (w987851 c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.w036615.v153197 β), r.γ * s.N⟩ ≤ (x'.map (w987851 c)).eval V.val := by
    rw [w689164.v803917, w689164.v803917, ← w832378 hz]
    exact w469651
  have hL := w753540 (c r.z) r.ω (r.γ * s.N) (x.map (w987851 c)) (x'.map (w987851 c)) (hc.adm r.z)
    (hS r hr).2 (w374840 r hr).1 (w585357 w573381 hc hr) (w239358 hc.adm hx)
    (w239358 hc.adm hx') (w561268 hQ hw) hβ' w889936
  rw [w689164.v803917, w689164.v803917] at hL
  have hW := w020996 (c := c) V x
  have hW' := w020996 (c := c) V x'
  have w152338 := (K.S.w727006.twist.w853319 a.q a.Λ _ _ hW hW').1
  have w032394 := (w447798 hK hQ).1
  have w270717 := mul_nonneg (hK.w317451 2).le hK.w705503.le
  have hlen := w313712 r hr
  rcases w618899 : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact w992383 hK.w815583 hK.w705503 w152338 hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [w618899]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, w298011⟩ := (w374840 r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.w815583.le
    obtain ⟨w417284, w688451⟩ := w487685 s K f hx0
    have w736210 : (0 : ℝ) ≤ w835626 s K f := Nat.cast_nonneg _
    have w464893 := hK.w846178.2.1
    have w831995 := (w800729 _ (w835626 s K f) (w464181 w573381 hr hf)).2
    have hix := (K.S.w727006.len.index a.q (w469831 y s K r f) _ _ ⊥
      (w494741 hM w573381 hr hf) hW hW').2.2
    have w161208 := w112575 hK hT w573381 hr hf
    have w202065 : (w835626 s K f : ℝ) * K.S.w794754 ≤ K.Q * K.sig * K.S.w794754 :=
      mul_le_mul_of_nonneg_right (w417284.trans (mul_le_mul_of_nonneg_right w298011 hK.w815583.le)) w464893
    have w351366 := w393897 hK
    obtain ⟨w966046, hX1⟩ := w095179 (x.eval fun b => V.val (w987851 c b))
      (x'.eval fun b => V.val (w987851 c b))
    exact w295531 hK.w815583 hK.w705503 w966046 hX1 (w463900 _) w736210 w464893 w688451 w831995 hix hL
      (e' := 2 * (K.w485201 2 * K.J)) (by linarith) (by linarith)
  · rw [w618899] at hlen
    simp at hlen

def w481338 (V : a.w516549) (s : w560388.w816080) (m : ℕ) (hK : K.w306008)
    (hT : E.w541061.v724991 T s m) (w313712 : w184612 T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (w800729 : w808259 K a.q M)
    (w573381 : w639301 T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ w197654 ∧ a.w769482 r.ω)
    (hc : w895842 a w197654 y e m₀ c) (htop : w689839 V) (w985800 : w875061 V) (hcon : w379737 V)
    (w753540 : w607541 V) (w463900 : ∀ x : A.v129527, 0 ≤ w370835 x)
    (w374840 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.w541061.w182208 T s m (fun v l => w370835 (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (w987851 c b)
  Ψ o S := a.v494687 (w171846 c o) S / (K.sig * K.J)
  io S S' := A.B.w628717 a.q S S' / (K.sig * K.J)
  w899098 r f S S' := A.B.w955899 a.q (w469831 y s K r f) S S' / (K.sig * K.J)
  w599941 x x' := div_nonneg (K.S.w727006.twist.w853319 a.q a.Λ _ _ (w020996 V x)
      (w020996 V x')).1 (mul_pos hK.w815583 hK.w705503).le
  w101339 r hr f hf S S' := by
    have hle := (K.S.w727006.len.le a.q (w469831 y s K r f) S S' (w494741 hM w573381 hr hf)).2
    rw [w469831, (w800729 _ _ (w464181 w573381 hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((w374840 r hr).2 f hf).2.1 hK.w815583.le
    refine w480385 hK.w815583 hK.w705503
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (w095179 S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (w487685 s K f hx0).1 (w463900 _)
  w699220 r hr f hf S S' S'' := w968766 (mul_pos hK.w815583 hK.w705503)
      (K.S.w727006.len.w881442 a.q _ S S' S'' (w494741 hM w573381 hr hf))
  w315026 r hr f hf x x' S := w342120 (mul_pos hK.w815583 hK.w705503)
      (K.S.w727006.len.index a.q _ _ _ S (w494741 hM w573381 hr hf) (w020996 V x)
        (w020996 V x')).1
  w144267 r hr f hf x x' S := w342120 (mul_pos hK.w815583 hK.w705503)
      (K.S.w727006.len.index a.q _ _ _ S (w494741 hM w573381 hr hf) (w020996 V x)
        (w020996 V x')).2.1
  top o x hx hw := by
    have h := htop (w171846 c o) (x.map (w987851 c)) (w165635 hc.adm o)
      (w239358 hc.adm hx) (w044853 hQ hw)
    rw [w689164.v803917] at h
    exact w290756 (mul_pos hK.w815583 hK.w705503)
      (mul_nonneg (hK.w317451 2).le hK.w705503.le) h (w447798 hK hQ).1
  w853319 o x x' := w861358 (mul_pos hK.w815583 hK.w705503)
      (K.S.w727006.twist.w853319 a.q (a.mv (w171846 c o) • a.Λ) _ _ (w020996 V x)
        (w020996 V x')).2 (w447798 hK hQ).2
  w983705 o b hb hf := w848154 (mul_pos hK.w815583 hK.w705503)
      (mul_nonneg (hK.w317451 2).le hK.w705503.le)
      (w985800 (w171846 c o) (w987851 c b) (w165635 hc.adm o) (w104796 hc.adm hb)
        (w841686 (w235626 w573381 hc) hc.small o b hb hf)) (w447798 hK hQ).1
  con r hr f hf := by
    obtain ⟨-, w618899⟩ := w374840 r hr
    obtain ⟨w578199, hg0, w298011⟩ := w618899 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.w815583.le
    obtain ⟨w713276, hdvd⟩ := w268171 hM w573381 hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (w835626 s K f) (f.g * s.N)
      (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) w578199 w713276 hdvd (w800729 _ _ (w464181 w573381 hr hf)).1 w298011 (w487685 s K f hx0).1
      (w487685 s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← w843457 (w235626 w573381 hc) s f.ϖ f.g r.θ] at h
    exact w081550 (mul_pos hK.w815583 hK.w705503) h (w447798 hK hQ).1
  w060706 r hr x x' hx hx' _ _ hw hβ w469651 :=
    w292732 V s m hK hT w313712 hQ hM w800729 w573381 hS hc w753540 w463900 w374840 hr x x' hx hx' hw hβ w469651

end Laws

end w470420

open w470420 in
theorem w152318 : w159367 := by
  intro w115161 w353262 A T K a V s m Q' M m₀ w197654 y e c hK hT w313712 hQ hM w800729 w573381 hS hc htop w985800 hcon
    w753540
  obtain ⟨-, -, -, w374840, -⟩ := w353262 T K s m hT hQ
  exact ⟨w481338 V s m hK hT w313712 hQ hM w800729 w573381 hS hc htop w985800 hcon w753540
      (fun x => (w115161 x x).1) w374840,
    fun x => congrArg w919496.val (w689164.v803917 V.val (w987851 c) x).symm⟩

end w439130.w906888.w682013.v992012
