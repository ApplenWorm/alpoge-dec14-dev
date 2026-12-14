import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

theorem w727703 (x : ℤ) : w439130.v023688 x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w439130.v023688]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [w439130.v023688, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

theorem w053726 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← w053726 F l]
    simp

theorem w290756 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b) (hε : 3 * b ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem w848154 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a) (hε : 3 * b ≤ ε * c) :
    -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem w081550 {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J) (hε : 3 * (b * J) ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem w968766 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') : a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem w342120 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem w861358 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4) (hε : 4 ≤ ε * c) :
    p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem w749727 {l lm lp g r σ J : ℝ} (hσ : 0 < σ) (w513829 : 0 < J) (h : l ≤ lm * (g * σ) * r) (e : lp = lm) :
    l / (σ * J) ≤ lp / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ w513829), e]
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff w513829.ne']
  ring

theorem w446799 {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ w280407 E ε : ℝ} (hσ : 0 < σ) (w513829 : 0 < J)
    (w911673 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I) (hL : I ≤ γ * σ * J * R - Ψ₁ - w280407 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤ ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - w280407 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ w513829
  have eA : ∑ i, lm i * (g i * σ) * R = (σ * J) * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff w513829.ne']
    ring
  have eB : ∑ i, ln i = (σ * J) * ∑ i, ln i / (σ * J) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (ln i) hc.ne').symm
  have h := w911673.trans hL
  rw [Finset.sum_sub_distrib, eA, eB] at h
  refine le_of_mul_le_mul_left ?_ hc
  have e₁ : σ * J * (Ψ₁ / (σ * J)) = Ψ₁ := mul_div_cancel₀ _ hc.ne'
  have e₀ : σ * J * (w280407 / (σ * J)) = w280407 := mul_div_cancel₀ _ hc.ne'
  have w316332 : σ * J * (∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - w280407 / (σ * J) + ε) =
      σ * J * ∑ i, ln i / (σ * J) - σ * J * (Ψ₁ / (σ * J)) - σ * J * (w280407 / (σ * J)) + σ * J * ε := by ring
  have eL : σ * J * (((∑ i, lm i / J * g i) - γ) * R) = σ * J * ((∑ i, lm i / J * g i) * R) - γ * σ * J * R := by
    ring
  rw [w316332, e₁, e₀, eL]
  linarith

theorem w520133 {α : Type} (l : List α) (lm ln g : α → ℝ) {σ J γ R I Ψ₁ w280407 E ε : ℝ} (hσ : 0 < σ)
    (w513829 : 0 < J) (w911673 : ∑ i : Fin l.length, (lm l[i] * (g l[i] * σ) * R - ln l[i]) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - w280407 + E) (hE : E ≤ ε * (σ * J)) :
    ((l.map fun f => lm f / J * g f).sum - γ) * R ≤
      (l.map fun f => ln f / (σ * J)).sum - Ψ₁ / (σ * J) - w280407 / (σ * J) + ε := by
  rw [← w053726, ← w053726]
  exact w446799 (fun i => lm l[i]) (fun i => ln l[i]) (fun i => g l[i]) hσ w513829 w911673 hL hE

section w626514
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : v479324 d n}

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
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by ring
    linarith
  · have w747348 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have w583709 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

end w626514

section w731238
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 d n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : v235887 K dep τ}

theorem v235887.w516549.w833640 (V : a.w516549) (x : G.v995607 dep (ι → ℤ)) : A.v968609 (V.val x) :=
  v746865.w450670 _ ((V.fin _ _).2 _)

theorem w151701 {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.v968609 (f i)) (x : w689164 α) : A.v968609 (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact v746865.w842092 ih ih'
  | inf x y ih ih' => exact v746865.w067405 ih ih'

end w731238

section w673368
variable {A : v746865} {d : v622112 A} (T : w673368) {K : v479324 d T.n} (a : v235887 K T.dep T.τ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)

def w152401 (x : w541061.w588642 T) : G.v995607 T.dep (T.ι → ℤ) :=
  G.v995607.map (fun v : w541061.w300491 T => w136368 a.q a.w892880 y e v.1) x

def w171846 (o : Option T.V) : T.ι → ℤ := o.elim 0 (w136368 a.q a.w892880 y e)

variable {T a y e}

theorem w685812 (V : a.w516549) (x : w689164 (w541061.w588642 T)) :
    A.v968609 (x.eval fun b => V.val (w152401 T a y e b)) :=
  w151701 (fun _ => V.w833640 _) x

theorem w108506 (hz : w136368 a.q a.w892880 y e T.o = 0) (s t : w036615 T.dep → ℝ≥0) (β : ℝ) :
    w152401 T a y e ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.v995607 T.dep (T.ι → ℤ))) hz

theorem w843457 (hz : w136368 a.q a.w892880 y e T.o = 0) (s : w560388.w816080) (ϖ : T.ι) (g θ : ℝ) :
    w152401 T a y e (G.w816080.w305471 T.dep s (0 : w541061.w300491 T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.w036615.v153197 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0, G.o097893 T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  show (⟨w136368 a.q a.w892880 y e T.o, fun β => if G.w036615.v153197 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.o097893 T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.v995607 T.dep (T.ι → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem w165635 (hadm : ∀ v, a.w668408 (w136368 a.q a.w892880 y e v)) : ∀ o, a.w668408 (w171846 T a y e o)
  | none => fun l => by
    show |(((0 : T.ι → ℤ) l : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem w786692 {m : ℕ} (hadm : ∀ v, a.w668408 (w136368 a.q a.w892880 y e v)) {b : w541061.w588642 T}
    (hb : w541061.w588642.v364617 T m b) : a.v364617 (w152401 T a y e b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem w111391 {m : ℕ} (hadm : ∀ v, a.w668408 (w136368 a.q a.w892880 y e v)) {x : w689164 (w541061.w588642 T)}
    (hx : x.v783589 (w541061.w588642.v364617 T m)) : (x.map (w152401 T a y e)).v783589 a.v364617 :=
  w689164.v783589.v011456 (q' := a.v364617) (g := fun b => w689164.atom (w152401 T a y e b)) (fun _ hb => w786692 hadm hb) hx

theorem w841686 {m : ℕ} (hz : w136368 a.q a.w892880 y e T.o = 0)
    (w740289 : ∀ v ∈ T.small, w885145 K a.q a.w892880 (w136368 a.q a.w892880 y e v)) :
    ∀ (o : Option T.V) (b : w541061.w588642 T), w541061.w588642.v364617 T m b → w541061.w588642.v561655 T o b →
      (w152401 T a y e b).y = w171846 T a y e o ∨
        ((w152401 T a y e b).y = 0 ∧ (w152401 T a y e b).s ≤ (w152401 T a y e b).t) ∨
        (w171846 T a y e o = 0 ∧ w885145 K a.q a.w892880 (w152401 T a y e b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, w740289 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ w541061.w588642.v414455 T b) with h | ⟨h0, hst⟩
    · left
      show w136368 a.q a.w892880 y e b.y.1 = w136368 a.q a.w892880 y e v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      show w136368 a.q a.w892880 y e b.y.1 = 0
      rw [h0]
      exact hz

theorem w044853 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : w689164 (w541061.w588642 T)} (hw : w756867 x ≤ 35 * m ^ 3) :
    w756867 (x.map (w152401 T a y e)) ≤ K.Q := by
  rw [w560388.w779380.w935253, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem w561268 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : w689164 (w541061.w588642 T)}
    (hw : w756867 x + w756867 x' ≤ 35 * m ^ 3) : w756867 (x.map (w152401 T a y e)) + w756867 (x'.map (w152401 T a y e)) ≤ K.Q := by
  rw [w560388.w779380.w935253, w560388.w779380.w935253, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem w084866 {v : T.V} {l : T.ι} (h : 0 < y v l) : 0 < w136368 a.q a.w892880 y e v l :=
  mul_pos h (pow_pos (by exact_mod_cast a.q.2.pos) _)

theorem w639573 (v : T.V) (l : T.ι) : ((y v l).natAbs : ℤ) ∣ w136368 a.q a.w892880 y e v l :=
  dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _

end w673368

section w262670
variable {A : v746865} {d : v622112 A} {T : w673368} {K : v479324 d T.n} {a : v235887 K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem w100494 {s : w560388.w816080} {m : ℕ} (hT : w541061.v724991 T s m) (hK : K.w306008)
    {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) {f : w439130.w793557 T.ι T.V} (hf : f ∈ r.pl) : 0 ≤ f.g * s.N * K.sig :=
  mul_nonneg (mul_nonneg ((hT.wf.rule r hr).2.2 f hf).2 s.w161285.le) hK.w815583.le

theorem w837824 (w573381 : w077423 T Q' K.J a.q y e) {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules)
    {f : w439130.w793557 T.ι T.V} (hf : f ∈ r.pl) : ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
  fun h => ((w573381.w031609 r hr).1 f hf).2.1 (Int.natCast_dvd.2 h)

theorem w450527 (w573381 : w077423 T Q' K.J a.q y e) {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) :
    Pairwise fun i j : Fin r.pl.length => Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
  intro i j hij
  have w683248 := (w573381.w031609 r hr).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 w683248 i j i.2 j.2 h)
  · exact Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 w683248 j i j.2 i.2 h))

theorem w585357 (w573381 : w077423 T Q' K.J a.q y e) {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) :
    ∀ l, r.ω l ≠ T.τ l → w136368 a.q a.w892880 y e r.z l = 0 := by
  intro l hl
  rcases w573381.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · simp only [w136368, h0, zero_mul]

end w262670

section Laws
variable {A : v746865} {d : v622112 A} {T : w673368} {K : v479324 d T.n} {a : v235887 K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem w273582 (V : a.w516549) (s : w560388.w816080) (m : ℕ) (hQ : K.Q = 100 * m ^ 3) (w573381 : w077423 T Q' K.J a.q y e)
    (hS : ∀ r ∈ T.rules, a.w769482 r.ω) (w753540 : w607541 V) (hadm : ∀ v, a.w668408 (w136368 a.q a.w892880 y e v))
    (hz : w136368 a.q a.w892880 y e T.o = 0) {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1)
    (x x' : w689164 (w541061.w588642 T)) (hx : x.v783589 (w541061.w588642.v364617 T m)) (hx' : x'.v783589 (w541061.w588642.v364617 T m))
    (hw : w756867 x + w756867 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (w152401 T a y e b)) ≤
      V.val (w152401 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (w469651 : ((x.eval fun b => V.val (w152401 T a y e b)) ⊔ (x'.eval fun b => V.val (w152401 T a y e b))) ⊓
      V.val (w152401 T a y e (G.w816080.v036057 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (w152401 T a y e b))) :
    w628717 A a.q (x.eval fun b => V.val (w152401 T a y e b)) (x'.eval fun b => V.val (w152401 T a y e b)) ≤
      r.γ * s.N * K.sig * K.J * w919496.rel (x.eval fun b => V.val (w152401 T a y e b)) (x'.eval fun b => V.val (w152401 T a y e b)) -
        a.v494687 (w136368 a.q a.w892880 y e r.z) (x.eval fun b => V.val (w152401 T a y e b)) - a.v494687 0 (x'.eval fun b => V.val (w152401 T a y e b)) + K.w485201 2 * K.J := by
  have hβ' : ∀ β, (x.map (w152401 T a y e)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [w689164.v803917, ← w108506 hz]
    exact hβ β
  have w889936 : ((x.map (w152401 T a y e)).eval V.val ⊔ (x'.map (w152401 T a y e)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.w036615.v153197 β), r.γ * s.N⟩ ≤ (x'.map (w152401 T a y e)).eval V.val := by
    rw [w689164.v803917, w689164.v803917, ← w108506 hz]
    exact w469651
  have hL := w753540 (w136368 a.q a.w892880 y e r.z) r.ω (r.γ * s.N) (x.map (w152401 T a y e))
    (x'.map (w152401 T a y e)) (hadm r.z) (hS r hr) hω (w585357 w573381 hr) (w111391 hadm hx)
    (w111391 hadm hx') (w561268 hQ hw) hβ' w889936
  rw [w689164.v803917, w689164.v803917] at hL
  exact hL

theorem w094611 (V : a.w516549) (s : w560388.w816080) (m : ℕ) (w763812 : w682959) (hK : K.w306008) (hT : w541061.v724991 T s m)
    (w573381 : w077423 T Q' K.J a.q y e) {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) (x x' : w689164 (w541061.w588642 T)) :
    ∑ i : Fin r.pl.length, (w439130.v023688 (y r.z r.pl[i].ϖ) * (r.pl[i].g * s.N * K.sig) *
        w919496.rel (x.eval fun b => V.val (w152401 T a y e b)) (x'.eval fun b => V.val (w152401 T a y e b)) -
      w175802.w862484 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sig) (x.eval fun b => V.val (w152401 T a y e b))
        (x'.eval fun b => V.val (w152401 T a y e b))) ≤
      w628717 A a.q (x.eval fun b => V.val (w152401 T a y e b)) (x'.eval fun b => V.val (w152401 T a y e b)) := by
  have h := (w763812.exact.w673434 A d a.q _ _ (w685812 (y := y) (e := e) V x)
    (w685812 (y := y) (e := e) V x')).2.2 (Fin r.pl.length)
    (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sig)
    (fun i => w100494 hT hK hr (List.getElem_mem i.2)) (fun i => w837824 w573381 hr (List.getElem_mem i.2))
    (w450527 w573381 hr)
  simp only [← w727703] at h
  exact h

theorem w292732 (V : a.w516549) (s : w560388.w816080) (m : ℕ) (w763812 : w682959) (hK : K.w306008) (hT : w541061.v724991 T s m)
    (hQ : K.Q = 100 * m ^ 3) (w573381 : w077423 T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.w769482 r.ω) (w753540 : w607541 V)
    (hadm : ∀ v, a.w668408 (w136368 a.q a.w892880 y e v)) (hz : w136368 a.q a.w892880 y e T.o = 0)
    {r : w439130.v922959 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1) (x x' : w689164 (w541061.w588642 T))
    (hx : x.v783589 (w541061.w588642.v364617 T m)) (hx' : x'.v783589 (w541061.w588642.v364617 T m)) (hw : w756867 x + w756867 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (w152401 T a y e b)) ≤
      V.val (w152401 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (w469651 : ((x.eval fun b => V.val (w152401 T a y e b)) ⊔ (x'.eval fun b => V.val (w152401 T a y e b))) ⊓
      V.val (w152401 T a y e (G.w816080.v036057 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (w152401 T a y e b))) :
    ((r.pl.map fun f => w439130.v023688 (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        w919496.rel (x.eval fun b => V.val (w152401 T a y e b)) (x'.eval fun b => V.val (w152401 T a y e b)) ≤
      (r.pl.map fun f => w175802.w862484 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (w152401 T a y e b))
        (x'.eval fun b => V.val (w152401 T a y e b)) / (K.sig * K.J)).sum -
        a.v494687 (w136368 a.q a.w892880 y e r.z) (x.eval fun b => V.val (w152401 T a y e b)) / (K.sig * K.J) -
        a.v494687 0 (x'.eval fun b => V.val (w152401 T a y e b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hL := w273582 V s m hQ w573381 hS w753540 hadm hz hr hω x x' hx hx' hw hβ w469651
  have w911673 := w094611 V s m w763812 hK hT w573381 hr x x'
  have w032394 : K.w485201 2 * K.J ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
    have h3 := (w447798 hK hQ).1
    have h0 : 0 ≤ K.w485201 2 * K.J := mul_nonneg (hK.w317451 2).le hK.w705503.le
    linarith
  exact w520133 r.pl (fun f => w439130.v023688 (y r.z f.ϖ))
    (fun f => w175802.w862484 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (w152401 T a y e b))
      (x'.eval fun b => V.val (w152401 T a y e b)))
    (fun f => f.g * s.N) hK.w815583 hK.w705503 w911673 hL w032394

def w481338 (V : a.w516549) (s : w560388.w816080) (m : ℕ) (w763812 : w682959) (hK : K.w306008) (hT : w541061.v724991 T s m)
    (hQ : K.Q = 100 * m ^ 3) (w573381 : w077423 T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.w769482 r.ω) (htop : w689839 V)
    (w985800 : w875061 V) (hcon : w379737 V) (w753540 : w607541 V) (hadm : ∀ v, a.w668408 (w136368 a.q a.w892880 y e v))
    (hz : w136368 a.q a.w892880 y e T.o = 0) (w740289 : ∀ v ∈ T.small, w885145 K a.q a.w892880 (w136368 a.q a.w892880 y e v))
    (w353262 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    w541061.w182208 T s m (fun v l => w439130.v023688 (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (w152401 T a y e b)
  Ψ o S := a.v494687 (w171846 T a y e o) S / (K.sig * K.J)
  io S S' := w628717 A a.q S S' / (K.sig * K.J)
  w899098 r f S S' := w175802.w862484 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) S S' / (K.sig * K.J)
  w599941 x x' := div_nonneg (w763812.exact.w748634 A d a.q a.Λ _ _ (w685812 (y := y) (e := e) V x)
      (w685812 (y := y) (e := e) V x')).1 (mul_pos hK.w815583 hK.w705503).le
  w101339 r hr f hf S S' := w749727 hK.w815583 hK.w705503
      (w763812.steps.1 A (y r.z f.ϖ).natAbs _ S S' (w100494 hT hK hr hf)).2 (w727703 _)
  w699220 r hr f hf S S' S'' := w968766 (mul_pos hK.w815583 hK.w705503)
      (w763812.steps.2.1 A (y r.z f.ϖ).natAbs _ S S' S'' (w100494 hT hK hr hf))
  w315026 r hr f hf x x' S := w342120 (mul_pos hK.w815583 hK.w705503)
      ((w763812.exact.w673434 A d a.q _ _ (w685812 (y := y) (e := e) V x) (w685812 (y := y) (e := e) V x')).2.1
        _ _ S (w100494 hT hK hr hf) (w837824 w573381 hr hf)).1
  w144267 r hr f hf x x' S := w342120 (mul_pos hK.w815583 hK.w705503)
      ((w763812.exact.w673434 A d a.q _ _ (w685812 (y := y) (e := e) V x) (w685812 (y := y) (e := e) V x')).2.1
        _ _ S (w100494 hT hK hr hf) (w837824 w573381 hr hf)).2
  top o x hx hw := by
    have h := htop (w171846 T a y e o) (x.map (w152401 T a y e)) (w165635 hadm o) (w111391 hadm hx)
      (w044853 hQ hw)
    rw [w689164.v803917] at h
    exact w290756 (mul_pos hK.w815583 hK.w705503) (mul_nonneg (hK.w317451 2).le hK.w705503.le) h
      (w447798 hK hQ).1
  w853319 o x x' := w861358 (mul_pos hK.w815583 hK.w705503)
      (w763812.exact.w748634 A d a.q (a.mv (w171846 T a y e o) • a.Λ) _ _ (w685812 (y := y) (e := e) V x)
        (w685812 (y := y) (e := e) V x')).2 (w447798 hK hQ).2
  w983705 o b hb hf := w848154 (mul_pos hK.w815583 hK.w705503)
      (mul_nonneg (hK.w317451 2).le hK.w705503.le)
      (w985800 (w171846 T a y e o) (w152401 T a y e b) (w165635 hadm o) (w786692 hadm hb)
        (w841686 hz w740289 o b hb hf)) (w447798 hK hQ).1
  con r hr f hf := by
    obtain ⟨-, w618899⟩ := w353262 r hr
    obtain ⟨w578199, hg0, w298011⟩ := w618899 f hf
    have h := hcon (w136368 a.q a.w892880 y e r.z) f.ϖ (y r.z f.ϖ).natAbs (f.g * s.N)
      (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N) (fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hadm r.z) w578199 (w084866 ((w573381.w031609 r hr).1 f hf).1) (w639573 r.z f.ϖ) hg0 w298011
      (fun β => by simp only [Finset.mem_singleton])
    rw [← w843457 hz s f.ϖ f.g r.θ] at h
    exact w081550 (mul_pos hK.w815583 hK.w705503) h (w447798 hK hQ).1
  w060706 r hr x x' hx hx' _ _ hw hβ w469651 :=
    w292732 V s m w763812 hK hT hQ w573381 hS w753540 hadm hz hr (w353262 r hr).1 x x' hx hx' hw hβ w469651

end Laws

theorem w152318 : w159367 := by
  intro w763812 w353262 hnum A d T K a V s m Q' y e hK hT hQ hQ' w573381 hS htop w985800 hcon w753540
  obtain ⟨-, hadm, hz, w740289⟩ := hnum T a Q' y e hK hQ' w573381
  obtain ⟨-, -, w374840⟩ := w353262 T K s m hT hQ
  exact ⟨w481338 V s m w763812 hK hT hQ w573381 hS htop w985800 hcon w753540 hadm hz w740289 w374840,
    fun x => congrArg w919496.val (w689164.v803917 V.val (w152401 T a y e) x).symm⟩

end w439130.E.w816080
