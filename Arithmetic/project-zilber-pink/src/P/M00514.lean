module

public import P.M91245
public import P.M09124
public import P.M14974

namespace w357961.w534253.w357961.w080701.w849039
export _root_.w357961.w080701.w849039 (w631239 w867783 w478103 w283960 w749974 w696137)
export _root_.w357961.w080701.w849039 (w005887 w348128 w979112 w342624 w823887 w207485)
export _root_.w357961.w080701.w849039 (w639424 w999899)
end w357961.w534253.w357961.w080701.w849039
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w025576 w140289 w610286 w250583 w538842 w264918)
export _root_.w357961.w080701 (w918049 w962033 w542026 w680648)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w369767
export _root_.w357961.w080701.w369767 (H)
end w357961.w534253.w357961.w080701.w369767
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560 w181844

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ Δ : Type}

namespace w849039
open _root_.w357961.w080701.w849039
section w850933
variable {m : ℕ} [NeZero m] {E₁ E₂ : w131897 → ZMod m}

omit [NeZero m] in
theorem w373903 {Z : w131897 → Δ} (h₁ : w704569 E₁ Z) (h₂ : w704569 E₂ Z) (s : ℤ) :
    w704569 (v642264 E₁ E₂ s) Z := by
  intro ω ω' h
  simp only [v642264, h₁ ω ω' h, h₂ ω ω' h]

theorem w926828 (h : w369767 (v908891 E₁ E₂)) (s : ℤ) : w369767 (v908891 (v642264 E₁ E₂ s) E₂) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
    { toFun := fun a => (a.1 + (s : ZMod m) * a.2, a.2)
      invFun := fun a => (a.1 - (s : ZMod m) * a.2, a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact w063112.w523873 h e

omit [NeZero m] in
theorem w147689 {Z : w131897 → Δ} (h : Indep (v908891 E₁ E₂) Z) (s : ℤ) :
    Indep (v908891 (v642264 E₁ E₂ s) E₂) Z :=
  h.mono (w810160 (w373903 (w918754 _ _) (w240671 _ _) s) (w240671 _ _)) (w656511 Z)

omit [NeZero m] in
theorem w043069 (V₁ V₂ : w131897 → ZMod m) (s : ℤ) : v642264 (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => v642264 E₁ E₂ s ω + v642264 V₁ V₂ s ω := by
  funext ω
  simp only [v642264]
  ring

omit [NeZero m] in
theorem w705439 (g : w328301) (s : ℤ) : w205776 g (v642264 E₁ E₂ s) = v642264 (w205776 g E₁) (w205776 g E₂) s := rfl

end w850933

abbrev w136360 (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := v036057 W θ (w512847 p (fun v => (w074350 v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem w604824 {Z : w131897 → Γ} (w512847 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v)) (θ : ℝ≥0) :
    v050344 Z (w136360 θ y) :=
  w250583 w512847 (w118409 (w085346 hp) hy 6) θ

theorem w619275 {Z : w131897 → Γ} (w512847 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v))
    (θ : ℝ≥0) (g : w328301) : g • w136360 θ y = w136360 θ fun v => g • y v := by
  rw [w136360, w918049 g ((w118409 (w085346 hp) hy 6).w982659 w512847), w832994 (w085346 hp)]

theorem w911168 {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, v050344 Z (y v)) (hy' : ∀ v, v050344 Z' (y' v)) (θ : ℝ≥0) :
    dist (w136360 θ y) (w136360 θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (w538842 ((w118409 (w085346 hp) hy 6).w982659 w512847) ((w118409 (w085346 hp) hy' 6).w982659 hZ')
    θ).trans (w511303 p (w085346 hp) y y' 6)

theorem w357080 {Z : w131897 → Γ} (w512847 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v))
    (θ : ℝ≥0) (g : w328301) : dist (g • w136360 θ y) (w136360 θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [w619275 hp w512847 hy]
  exact w911168 hp (w512847.w205776 g) w512847 (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem w950575 [NeZero p] {n : ℕ} {lam η : ℝ} {T : v298554 W n lam η} {j : ℕ} (hj : j < n)
    {r : (w131897 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    w762319 r ∧ Le r (w851296 W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.w628497 j hj, T.w079639 j hj⟩, ⟨T.w907751 (j + 1) hj, T.w515524 (j + 1) hj⟩]

end w849039
open w849039

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : v298554 W n lam η}
theorem w751525 (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (w131897 → ZMod (p ^ n)) → W.M.F}
    (hr : r = T.f j ∨ r = T.G (j + 1)) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    {Z : w131897 → Δ} (hi : Indep (v908891 E₁ E₂) Z) {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v)) (σ : w328301)
    {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (v642264 E₁ E₂ (w074350 v)) ⊞₂ lam.toNNReal • T.G j E₂
    let w660904 := v036057 W (w938979 η lam) (w512847 p (fun v => (w074350 v : ℤ)) y 6)
    let Φ := T.q j (v642264 E₁ E₂ 6) ⊞₂ w999028 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ w660904)) (Φ ⊞₂ w660904) ≤
      δ + 2 * √(2 * (∑ v, w225675 (x v) + w938979 η lam * √(H (v908891 E₁ E₂))) * w225675 (w962033 w660904)) := by
  intro x w660904 Φ hδ
  obtain ⟨hN, w469651, hsplit⟩ := T.w968432 j hj r hr E₁ E₂ hE
  have hinj := w085346 hp
  have hG := T.w907751 j hj.le
  have fx : ∀ v, v050344 (v908891 E₁ E₂) (x v) := fun v =>
    w005887 (w979112 (((w950575 hj hr).1.eqv.v062926 (w250976.1 (w926828 hE _)).1).mono
      (w373903 (w918754 _ _) (w240671 _ _) _)) _)
      (w979112 ((hG.eqv.v062926 (w250976.1 hE).2.1).mono (w240671 _ _)) _)
  have w338389 := w118409 hinj fx 6
  have w971534 := w118409 hinj hy 6
  set w := w512847 p (fun v => (w074350 v : ℤ)) x 6 ⊞₂ w512847 p (fun v => (w074350 v : ℤ)) y 6 with hw
  have w665339 : v050344 (v908891 (v908891 E₁ E₂) Z) w :=
    w005887 (w338389.mono (w918754 _ _)) (w971534.mono (w240671 _ _))
  have hloc := hi.1.v908891 hi.2.1
  obtain ⟨w287050, w780697, w852352⟩ := w250976.1 (w926828 hE 6)
  have hΦ : w521195 Φ := (w025576 w852352 ((T.w146884 j hj).w252960 _ w287050) ((T.w146884 j hj).eqv.v062926 w287050)
    (w979112 (hG.eqv.v062926 w780697) _)).2 ((hG.w252960 _ w780697).smul _)
  have hcb := w610286 hE hi w338389 w971534 (w938979 η lam) hN (w469651 ▸ hΦ)
  rw [w469651] at hcb
  have hε := (le_abs_self _).trans (Real.abs_le_sqrt (hcb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (w100240 p hinj x 6) le_rfl) zero_le_two)
    (w603083 _))))
  set w364621 := v036057 W (w938979 η lam) w with w351557
  have hσ : dist (σ • w364621) w364621 ≤ δ := by
    rw [w351557, w918049 σ (w665339.w982659 hloc)]
    refine (w538842 ((w665339.smul σ).w982659 (hloc.w205776 σ)) (w665339.w982659 hloc) _).trans ?_
    rw [hw, ← hsplit Z y hi hy, w832994 hinj]
    exact (w511303 p hinj _ _ 6).trans hδ
  have h4 := dist_triangle4 (σ • (Φ ⊞₂ w660904)) (σ • w364621) w364621 (Φ ⊞₂ w660904)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ w660904)] at h4
  linarith

namespace w849039
open _root_.w357961.w080701.w849039
structure v364617 (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  w121969 : 0 ≤ lam
  w444801 : 0 ≤ η
  w536597 : η ≤ 1
  w176568 : w631239 (ZMod m) τ κ
  w282760 : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace v364617
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : v364617 m lam η τ κ ℓ)
include h
theorem w754503 : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.w121969

theorem w314219 : (w938979 η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.w121969 (by linarith [h.w536597]))

theorem w246628 : (w999028 η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.w121969 (by linarith [h.w444801]))

theorem w664739 : 0 ≤ κ := le_trans (by positivity) h.w176568.2

theorem w518708 : (w999028 η lam : ℝ) ≤ 2 * lam := by
  rw [h.w246628]; nlinarith [h.w121969, h.w536597]

theorem w437745 : (w938979 η lam : ℝ) ≤ 2 * lam := by
  rw [h.w314219]; nlinarith [h.w121969, h.w444801]

theorem w935582 : w938979 η lam + w999028 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.w314219, h.w246628, h.w754503]; ring)

end v364617

variable {τ κ ℓ : ℝ} (ok : v364617 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem w783349 {r : (w131897 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : w131897 → ZMod (p ^ n)} (hA : w369767 (v908891 A₁ A₂)) {Z : w131897 → Δ}
    (hi : Indep (v908891 A₁ A₂) Z) (hD : w369767 D) (w733793 : w704569 D Z) {c : Fin 3 → W.M.F}
    (hc : ∀ v, v050344 Z (c v)) (σ : w328301) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (v642264 A₁ A₂ (w074350 v)) ⊞₂ c v))
      (lam.toNNReal • r (v642264 A₁ A₂ (w074350 v)) ⊞₂ c v) ≤ δ)
    {w660904 : W.M.F} (w336925 : w660904 = w136360 (w938979 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : w225675 (w962033 w660904) ≤ π) :
    dist (σ • ((T.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η lam • T.G j A₂) ⊞₂ w660904))
      ((T.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η lam • T.G j A₂) ⊞₂ w660904) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  have hG := T.w907751 j hj.le
  have hrn := w950575 hj hr
  have w900527 := w979112 ((hG.eqv.v062926 hD).mono w733793) lam.toNNReal
  have key := w751525 (δ := 3 * δ) hp hj hr hA hi (fun v => w005887 (hc v) w900527) σ
  dsimp only at key
  subst w336925
  have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.w282760
  have hsum : ∀ a : ℝ, ∑ _v : Fin 3, a = 3 * a := fun a => by simp
  obtain ⟨-, w871664, -⟩ := w250976.1 hA
  refine (key ((Finset.sum_le_sum fun v _ => ?_).trans (hsum δ).le)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two))
  · obtain ⟨w977210, -, w031146⟩ := w250976.1 (w926828 hA (w074350 v))
    rw [w867783 w031146 (w147689 hi _) ((hrn.1.w252960 _ w977210).smul _) (w979112 (hrn.1.eqv.v062926 w977210) _)
      ((hG.w252960 _ w871664).smul _) (w979112 (hG.eqv.v062926 w871664) _) (hc v) w900527, w497732]
    refine (w933315 _ _ _ _).trans ?_
    rw [← w658576, smul_comm σ lam.toNNReal (T.G j A₂ ⊞₂ T.G j D), flat, dist_self, zero_add]
    exact move v
  have hnx : ∀ L E, w369767 L → w369767 E →
      w225675 (lam.toNNReal • r L ⊞₂ lam.toNNReal • T.G j E) ≤ 2 * lam * ℓ := fun L E w977210 w087680 => by
    have a1 := mul_le_mul_of_nonneg_left ((w823887 hrn.1 hrn.2 w977210).trans ok.w282760) ok.w121969
    have a2 := mul_le_mul_of_nonneg_left ((w823887 hG (T.w515524 j hj.le) w087680).trans ok.w282760)
      ok.w121969
    refine (w342624 _ _).trans ?_
    rw [w889675, w889675, ok.w754503]
    linarith
  have hS := (Finset.sum_le_sum fun (v : Fin 3) _ =>
    hnx _ _ (w250976.1 (w926828 hA (w074350 v))).1 w871664).trans (hsum _).le
  have hc0 : (Fintype.card (ZMod (p ^ n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hH : √(H (v908891 A₁ A₂)) ≤ 3 / 2 * ℓ := Real.sqrt_le_iff.2 ⟨by linarith, by
    rw [w369767.H hA, Fintype.card_prod, Nat.cast_mul, Real.log_mul hc0 hc0]
    nlinarith [(Real.sqrt_le_iff.1 ok.w282760).2]⟩
  have hθ := mul_le_mul ok.w437745 hH (Real.sqrt_nonneg _) (by linarith [ok.w121969])
  have w452736 := (w603083 _).trans hπ
  have w004267 := mul_le_mul (add_le_add hS hθ) hπ (w603083 _) (by nlinarith [ok.w121969])
  nlinarith [ok.w121969, mul_nonneg (mul_nonneg ok.w121969 hℓ) w452736]

theorem w121294 {r : (w131897 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : w131897 → ZMod (p ^ n)} {Z : w131897 → Δ} (w512847 : Loc Z) (hD : w369767 D) (w733793 : w704569 D Z)
    (w677867 : w704569 V Z) {c : Fin 3 → W.M.F} (hc : ∀ v, v050344 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, w369767 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + v642264 V D (w074350 v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v)
        ≤ δ)
    {w660904 : W.M.F} (w336925 : w660904 = w136360 (w938979 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : w225675 (w962033 w660904) ≤ π) {C : w131897 → Γ} (hC : w704569 C Z) {f : Γ → ZMod (p ^ n)}
    (hf : v780494 (fun ω => v642264 V D 6 ω ≠ f (C ω)) ≤ τ) :
    w074979 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (w831599 C w660904) := by
  have hG := T.w907751 j hj.le
  have w419551 := T.w146884 j hj
  obtain ⟨A, w020695, w142865⟩ := w264918 (ZMod (p ^ n) × ZMod (p ^ n)) w512847
  set A₁ := fun ω => (A ω).1
  set A₂ := fun ω => (A ω).2
  have hA : w369767 (v908891 A₁ A₂) := w020695
  have hi : Indep (v908891 A₁ A₂) Z := w142865
  obtain ⟨σ, h₁, h₂, w504167⟩ := w696137 hA hi w677867 w733793
  have hL : ∀ s, w205776 σ (v642264 A₁ A₂ s) = fun ω => v642264 A₁ A₂ s ω + v642264 V D s ω := fun s => by
    rw [w705439, h₁, h₂, w043069]
  have w900527 := w979112 ((hG.eqv.v062926 hD).mono w733793) lam.toNNReal
  have w785613 : v050344 Z w660904 := w336925 ▸ w604824 hp w512847 (fun v => w005887 (hc v) w900527) _
  obtain ⟨-, w874199, -⟩ := w250976.1 hA
  have flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D := by
    rw [w497732, hG.eqv σ A₂ w874199, hG.eqv σ D hD, h₂, w999899 w504167 w733793]
    exact T.w375785 j hj.le A₂ D (w250976.2 ⟨w874199, hD, hi.mono (w240671 _ _) w733793⟩)
  have hW := w783349 ok hp hj hr hA hi hD w733793 hc σ flat (fun v => by
    obtain ⟨w977210, -, -⟩ := w250976.1 (w926828 hA (w074350 v))
    rw [w497732, smul_comm σ lam.toNNReal, (w950575 hj hr).1.eqv σ _ w977210, hL, hc v σ w504167]
    exact move v _ w977210 ((w147689 hi _).mono (w918754 _ _) (w656511 Z))) w336925 hπ
  obtain ⟨w287050, w780697, w852352⟩ := w250976.1 (w926828 hA 6)
  have iZ := (w147689 hi 6).mono (w918754 _ _) (w656511 Z)
  have w249025 := w373903 w677867 w733793 6
  set P := v908891 (v642264 A₁ A₂ 6) Z
  have w568150 : w704569 (w205776 σ P) P ∧ w704569 P (w205776 σ P) := by
    change w704569 (v908891 (w205776 σ (v642264 A₁ A₂ 6)) (w205776 σ Z)) P ∧
      w704569 P (v908891 (w205776 σ (v642264 A₁ A₂ 6)) (w205776 σ Z))
    rw [hL, w504167]
    refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> simp only [P, v908891, Prod.mk.injEq] at e ⊢
    · rw [e.1, w249025 ω ω' e.2]; exact ⟨rfl, e.2⟩
    · rw [w249025 ω ω' e.2] at e; exact ⟨add_right_cancel e.1, e.2⟩
  have w751958 := (w283960 w568150.1 w568150.2 _).trans hW
  have w547274 : w831599 Z w660904 = w660904 := w999090 ((w140289 Z).1.w014900 (w140289 Z).2) w785613
  rw [w639424 w852352 (w147689 hi 6) (w656511 Z) (w419551.w252960 _ w287050) (w419551.eqv.v062926 w287050)
    ((hG.w252960 _ w780697).smul _) (w979112 (hG.eqv.v062926 w780697) _) w785613, w547274, w497732,
    w419551.eqv σ _ w287050, hL, w785613 σ w504167] at w751958
  obtain ⟨τ', e₁, e₂⟩ :=
    w749974 (f := fun ω => f (C ω)) w287050 iZ fun ω ω' e => congrArg f (hC ω ω' e)
  have u1 : w369767 fun ω => v642264 A₁ A₂ 6 ω + f (C ω) := e₁ ▸ w287050.w205776 τ'
  have w674330 : Indep (fun ω => v642264 A₁ A₂ 6 ω + f (C ω)) Z := by
    have := iZ.w205776 τ'; rwa [e₁, e₂] at this
  have w472331 := ok.w176568.w734719 w419551.eqv (T.w213170 j hj) (hL 6 ▸ w287050.w205776 σ) u1
    (by simpa only [ne_eq, add_right_inj] using hf)
  refine w423217 w419551.eqv (w348128 C w660904) w287050 (iZ.mono (w656511 _) hC) ?_
  rw [← w680648 w674330 hC (w419551.w252960 _ u1) (w419551.eqv.v062926 u1) w785613,
    ← w680648 iZ hC (w419551.w252960 _ w287050) (w419551.eqv.v062926 w287050) w785613,
    w542026 (Z' := v908891 (v642264 A₁ A₂ 6) C) (fun ω ω' e => by
      simp only [v908891, Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1, e.2], e.2⟩) (fun ω ω' e => by
      simp only [v908891, Prod.mk.injEq] at e ⊢; obtain ⟨e1, e2⟩ := e; rw [e2] at e1
      exact ⟨add_right_cancel e1, e2⟩)]
  refine (w207485 _ _ _).trans ((dist_triangle _ (T.q j (fun ω => v642264 A₁ A₂ 6 ω + v642264 V D 6 ω) ⊞₂ w660904)
    _).trans ?_)
  have := (w478103 _ _ w660904).trans w472331
  rw [dist_comm] at this
  nlinarith [ok.w518708, ok.w664739]

end w849039
end w357961.w534253.w357961.w080701
