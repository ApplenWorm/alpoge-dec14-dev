module

public import P.M45816
public import P.M04225
public import P.M14974

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w181844

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ Δ : Type}

namespace w849039
section w850933
variable {m : ℕ} [NeZero m] {E₁ E₂ : w131897 → ZMod m}
omit [NeZero m] in
theorem w373903 {Z : w131897 → Δ} (h₁ : w704569 E₁ Z) (h₂ : w704569 E₂ Z) (s : ℤ) : w704569 (v642264 E₁ E₂ s) Z :=
  fun ω ω' e => by rw [v642264, v642264, h₁ ω ω' e, h₂ ω ω' e]
theorem w926828 (h : w369767 (v908891 E₁ E₂)) (s : ℤ) : w369767 (v908891 (v642264 E₁ E₂ s) E₂) := by
  obtain ⟨u₁, w188269, i⟩ := w250976.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s : ZMod m) * E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact w291054 u w188269 i'
omit [NeZero m] in
theorem w147689 {Z : w131897 → Δ} (h : Indep (v908891 E₁ E₂) Z) (s : ℤ) : Indep (v908891 (v642264 E₁ E₂ s) E₂) Z :=
  w838602 h (w810160 (w373903 (w918754 _ _) (w240671 _ _) s) (w240671 _ _))
omit [NeZero m] in
theorem w043069 (V₁ V₂ : w131897 → ZMod m) (s : ℤ) : v642264 (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => v642264 E₁ E₂ s ω + v642264 V₁ V₂ s ω := funext fun ω => by simp only [v642264]; ring
omit [NeZero m] in
theorem w705439 (g : w328301) (s : ℤ) : w205776 g (v642264 E₁ E₂ s) = v642264 (w205776 g E₁) (w205776 g E₂) s := rfl
end w850933

abbrev w136360 (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := v036057 W θ (w512847 p (fun v => (w074350 v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem w604824 {Z : w131897 → Γ} (w512847 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v)) (θ : ℝ≥0) :
    v050344 Z (w136360 θ y) := w250583 w512847 (w118409 (w085346 hp) hy 6) θ
theorem w619275 {Z : w131897 → Γ} (w512847 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v)) (θ : ℝ≥0) (g : w328301) :
    g • w136360 θ y = w136360 θ fun v => g • y v := by
  rw [w918049 g ((w118409 (w085346 hp) hy 6).w982659 w512847), w832994 (w085346 hp)]
theorem w911168 {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, v050344 Z (y v)) (hy' : ∀ v, v050344 Z' (y' v)) (θ : ℝ≥0) :
    dist (w136360 θ y) (w136360 θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (w538842 ((w118409 (w085346 hp) hy 6).w982659 w512847) ((w118409 (w085346 hp) hy' 6).w982659 hZ') θ).trans
    (w511303 p (w085346 hp) y y' 6)
theorem w357080 {Z : w131897 → Γ} (w512847 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v)) (θ : ℝ≥0) (g : w328301) :
    dist (g • w136360 θ y) (w136360 θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [w619275 hp w512847 hy]
  exact w911168 hp (w512847.w205776 g) w512847 (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem w950575 [NeZero p] {n : ℕ} {lam η : ℝ} {T : v298554 W n lam η} {j : ℕ} (hj : j < n)
    {r : (w131897 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : w762319 r ∧ Le r (w851296 W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.w628497 j hj, T.w079639 j hj⟩, ⟨T.w907751 _ hj, T.w515524 _ hj⟩]
end w849039
open w849039

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : v298554 W n lam η}
theorem w751525 (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (w131897 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) {Z : w131897 → Δ} (hi : Indep (v908891 E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v)) (σ : w328301) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (v642264 E₁ E₂ (w074350 v)) ⊞₂ lam.toNNReal • T.G j E₂
    let w660904 := v036057 W (w938979 η lam) (w512847 p (fun v => (w074350 v : ℤ)) y 6)
    let Φ := T.q j (v642264 E₁ E₂ 6) ⊞₂ w999028 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ w660904)) (Φ ⊞₂ w660904) ≤
      δ + 2 * √(2 * (∑ v, w225675 (x v) + w938979 η lam * √(H (v908891 E₁ E₂))) * w225675 (w962033 w660904)) := by
  intro x w660904 Φ hδ
  obtain ⟨nu, w548574, add⟩ := T.w968432 j hj r hr E₁ E₂ hE
  have w823843 := (w250976.1 hE).2.1
  have w605166 : v050344 E₂ (T.G j E₂) := (T.w907751 j hj.le).eqv.v062926 w823843
  have fx : ∀ v, v050344 (v908891 E₁ E₂) (x v) := fun v => w005887
    (w979112 (((w950575 hj hr).1.eqv.v062926 (w250976.1 (w926828 hE _)).1).mono
      (w373903 (w918754 _ _) (w240671 _ _) _)) _) (w979112 (w605166.mono (w240671 _ _)) _)
  obtain ⟨w977210, -, iL⟩ := w250976.1 (w926828 hE 6)
  have w524383 : w521195 Φ := (w025576 iL ((T.w146884 j hj).w252960 _ w977210) ((T.w146884 j hj).eqv.v062926 w977210) (w979112 w605166 _)).2
    (((T.w907751 j hj.le).w252960 _ w823843).smul _)
  have move := (w357080 hp (hE.1.v908891 hi.2.1) (y := fun v => x v ⊞₂ y v)
    (fun v => w005887 ((fx v).mono (w918754 _ _)) ((hy v).mono (w240671 _ _))) (w938979 η lam) σ).trans hδ
  have w305471 := w610286 hE hi (w118409 (w085346 hp) fx 6) (w118409 (w085346 hp) hy 6) (w938979 η lam) nu (w548574 ▸ w524383)
  rw [← add Z y hi hy, w548574] at w305471
  set w := w136360 (w938979 η lam) fun v => x v ⊞₂ y v
  have w040689 : dist w (Φ ⊞₂ w660904) ≤ √(2 * (∑ v, w225675 (x v) + w938979 η lam * √(H (v908891 E₁ E₂))) * w225675 (w962033 w660904)) := by
    refine Real.le_sqrt_of_sq_le (w305471.trans ?_)
    gcongr
    exacts [w603083 _, w100240 p (w085346 hp) x 6]
  have w881442 := dist_triangle4 (σ • (Φ ⊞₂ w660904)) (σ • w) w (Φ ⊞₂ w660904)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ w660904) w] at w881442
  linarith

namespace w849039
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
theorem w518708 : (w999028 η lam : ℝ) ≤ 2 * lam := by rw [h.w246628]; nlinarith [h.w121969, h.w536597]
theorem w437745 : (w938979 η lam : ℝ) ≤ 2 * lam := by rw [h.w314219]; nlinarith [h.w121969, h.w444801]
theorem w935582 : w938979 η lam + w999028 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.w314219, h.w246628, h.w754503]; ring)
end v364617

variable {τ κ ℓ : ℝ} (ok : v364617 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem w783349 {r : (w131897 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : w131897 → ZMod (p ^ n)} (hA : w369767 (v908891 A₁ A₂)) {Z : w131897 → Δ} (hi : Indep (v908891 A₁ A₂) Z) (hD : w369767 D)
    (w733793 : w704569 D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, v050344 Z (c v)) (σ : w328301) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (v642264 A₁ A₂ (w074350 v)) ⊞₂ c v))
      (lam.toNNReal • r (v642264 A₁ A₂ (w074350 v)) ⊞₂ c v) ≤ δ)
    {w660904 : W.M.F} (w336925 : w660904 = w136360 (w938979 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : w225675 (w962033 w660904) ≤ π) :
    dist (σ • ((T.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η lam • T.G j A₂) ⊞₂ w660904))
      ((T.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η lam • T.G j A₂) ⊞₂ w660904) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst w336925
  have hG := T.w907751 j hj.le
  obtain ⟨hr₁, hr₂⟩ := w950575 hj hr
  have w874199 := (w250976.1 hA).2.1
  have w900527 : v050344 Z (lam.toNNReal • T.G j D) := w979112 ((hG.eqv.v062926 hD).mono w733793) _
  refine (w751525 hp hj hr hA hi (fun v => w005887 (hc v) w900527) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨w977210, -, iL⟩ := w250976.1 (w926828 hA (w074350 v))
    rw [w867783 iL (w147689 hi _) ((hr₁.w252960 _ w977210).smul _) (w979112 (hr₁.eqv.v062926 w977210) _) ((hG.w252960 _ w874199).smul _)
      (w979112 (hG.eqv.v062926 w874199) _) (hc v) w900527, w497732, ← w658576, smul_comm σ, flat]
    exact (w834225 _ _ _).trans (move v)
  · have h0 := ok.w121969
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.w282760
    have w501155 : ∀ v : Fin 3, w225675 (lam.toNNReal • r (v642264 A₁ A₂ (w074350 v)) ⊞₂ lam.toNNReal • T.G j A₂) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (w823887 hr₁ hr₂ (w250976.1 (w926828 hA (w074350 v))).1).trans ok.w282760
        have h₂ := (w823887 hG (T.w515524 j hj.le) w874199).trans ok.w282760
        refine (w342624 _ _).trans ?_
        rw [w889675, w889675, ok.w754503]
        nlinarith
    have w536605 : √(H (v908891 A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.w282760
      rw [(w250976.1 hA).2.2.H, (w250976.1 hA).1.H, w874199.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => w501155 v
    have w456816 := mul_le_mul ok.w437745 w536605 (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (w603083 _) (by positivity)

theorem w121294 {r : (w131897 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : w131897 → ZMod (p ^ n)} {Z : w131897 → Δ} (w512847 : Loc Z) (hD : w369767 D) (w733793 : w704569 D Z) (w677867 : w704569 V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, v050344 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, w369767 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + v642264 V D (w074350 v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v) ≤ δ)
    {w660904 : W.M.F} (w336925 : w660904 = w136360 (w938979 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : w225675 (w962033 w660904) ≤ π)
    {C : w131897 → Γ} (hC : w704569 C Z) {f : Γ → ZMod (p ^ n)} (hf : v780494 (fun ω => v642264 V D 6 ω ≠ f (C ω)) ≤ τ) :
    w074979 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (w831599 C w660904) := by
  have hG := T.w907751 j hj.le
  have hq := T.w146884 j hj
  obtain ⟨A, hA, hi⟩ := w264918 (ZMod (p ^ n) × ZMod (p ^ n)) w512847
  set A₁ : w131897 → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : w131897 → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : w369767 (v908891 A₁ A₂) := hA
  replace hi : Indep (v908891 A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, w367086⟩ := w696137 hA hi w677867 w733793
  have w874199 := (w250976.1 hA).2.1
  have w977210 : ∀ s, w369767 (v642264 A₁ A₂ s) := fun s => (w250976.1 (w926828 hA s)).1
  have iL : ∀ s, Indep (v642264 A₁ A₂ s) Z := fun s => w838602 (w147689 hi s) (w918754 _ _)
  have w653596 : ∀ s, w205776 σ (v642264 A₁ A₂ s) = fun ω => v642264 A₁ A₂ s ω + v642264 V D s ω := fun s => by rw [w705439, σ₁, σ₂, w043069]
  have w785613 : v050344 Z w660904 := w336925 ▸ w604824 hp w512847 (fun v => w005887 (hc v) (w979112 ((hG.eqv.v062926 hD).mono w733793) _)) _
  have main := w783349 ok hp hj hr hA hi hD w733793 hc σ (δ := δ) ?_ (fun v => ?_) w336925 hπ
  rotate_left
  · rw [w497732, hG.eqv σ _ w874199, hG.eqv σ _ hD, σ₂, w999899 w367086 w733793]
    exact T.w375785 j hj.le _ _ (w291054 w874199 hD (w667195 (w838602 hi (w240671 _ _)) w733793))
  · rw [w497732, smul_comm σ, (w950575 hj hr).1.eqv σ _ (w977210 _), w653596, hc v σ w367086]
    exact move v _ (w977210 _) (iL _)
  rw [w497732, w497732, hq.eqv σ _ (w977210 _), w653596, smul_comm σ, hG.eqv σ _ w874199, σ₂, w785613 σ w367086] at main
  have w464974 : w704569 (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := v908891 (f ∘ C) D) (w926828 hA 6) (w147689 hi 6) (w810160 w464974 w733793)
  replace u' : w369767 (v908891 (fun ω => v642264 A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (v908891 (fun ω => v642264 A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, w188269, i₁₂⟩ := w250976.1 u'
  have w353121 : dist (T.q j fun ω => v642264 A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => v642264 A₁ A₂ 6 ω + v642264 V D 6 ω) ≤
      2 * lam * κ := (ok.w176568.w734719 hq.eqv (T.w213170 j hj) u₁ (w653596 6 ▸ (w977210 6).w205776 σ)
    ((w344807 fun ω h (e : v642264 V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.w518708 ok.w664739)
  refine w423217 hq.eqv (w348128 C w660904) (w977210 6) (w667195 (iL 6) hC) ?_
  rw [← w639424 i₁₂ i' hC (hq.w252960 _ u₁) (hq.eqv.v062926 u₁) ((hG.w252960 _ w188269).smul (w999028 η lam))
      (w979112 (hG.eqv.v062926 w188269) _) w785613,
    ← w639424 (w250976.1 (w926828 hA 6)).2.2 (w147689 hi 6) hC (hq.w252960 _ (w977210 6)) (hq.eqv.v062926 (w977210 6))
      ((hG.w252960 _ w874199).smul (w999028 η lam)) (w979112 (hG.eqv.v062926 w874199) _) w785613,
    w542026 (Z' := v908891 (v642264 A₁ A₂ 6) C) (by w539688) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (w207485 _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((w478103 _ _ _).trans (w478103 _ _ _)).trans w353121) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end w849039
end w357961.w080701
