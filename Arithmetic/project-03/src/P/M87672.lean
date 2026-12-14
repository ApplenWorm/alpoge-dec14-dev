module

public import P.M75951

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w849039
open w903466 w181844

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem w176429 [Fintype Γ] [AddCommGroup Γ] {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) {ϱ : ℝ≥0}
    (h : Le x fun E => ϱ • w851296 W E) {E : w131897 → Γ} (hE : w369767 E) {y : W.M.F} (hy : v050344 E y) {β γ Q : ℝ}
    (low : w074979 β x E id y) (high : w838105 β (w963006 E y) x) (hγ : w225675 (w962033 y) + β ≤ γ) (hQ : w225675 (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := w621449 hE hy
  have w538570 : w225675 (x E) ^ 2 - β * w225675 (x E) ≤ w530770 (x E) y := w504155 hx h hE.1 (f := id) hE hy low
  have w179563 := w647718 eqv hx high hE
  rw [base] at w179563
  obtain ⟨E', w745764, i'⟩ := w264918 Γ hE.1
  have w564077 : 0 ≤ β := dist_nonneg.trans (low E' w745764 i')
  have p0 := w603083 (w962033 y)
  have x0 := w603083 (x E)
  have sq : w225675 y ^ 2 ≤ (w225675 (x E) + γ) ^ 2 := pow_le_pow_left₀ (w603083 y) (by linarith) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [v758105, w044525]
  nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : 0 ≤ γ), mul_le_mul_of_nonneg_right (by linarith : β ≤ γ) x0]

section w199009
variable {lam η τ κ ℓ δ π : ℝ} {T : v298554 W n lam η} (ok : v364617 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (w131897 → ZMod (p ^ n)) → W.M.F} (mid : w698470 T j δ yh) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
  {w660904 : W.M.F} (w336925 : w660904 = w136360 (w938979 η lam) fun v => yh (v642264 E₁ E₂ (w074350 v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : w225675 (w962033 w660904) ≤ π)
include mid hE
omit [W.IsDense] in
theorem w806217 (v : ℤ) : v050344 (v908891 E₁ E₂) (yh (v642264 E₁ E₂ v)) :=
  (mid.eqv.v062926 (w250976.1 (w926828 hE v)).1).mono (w373903 (w918754 _ _) (w240671 _ _) v)
include ok hp hj w336925 hπ
theorem w824340 (hτ : 0 ≤ τ) :
    w074979 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (v642264 E₁ E₂ 6) id (w831599 (v642264 E₁ E₂ 6) w660904) :=
  w121294 ok hp hj (.inr rfl) hE.1 (w250976.1 hE).2.1 (w240671 _ _) (w918754 _ _)
    (fun v => w806217 mid hE (w074350 v)) (fun _ _ hL iL => mid.low _ _ (w291054 hL (w250976.1 (w926828 hE _)).1
      (w667195 iL (w373903 (w918754 _ _) (w240671 _ _) _)))) w336925 hπ
    (w373903 (w918754 _ _) (w240671 _ _) 6) ((w206529 fun _ h => h rfl).trans_le hτ)
theorem w902669 :
    w838105 (3 * δ + 2 * √(20 * lam * ℓ * π)) (w963006 (v642264 E₁ E₂ 6) (w831599 (v642264 E₁ E₂ 6) w660904)) (T.q j) := by
  have hG := T.w907751 j hj.le
  have hq := T.w146884 j hj
  obtain ⟨A, hA, hi⟩ := w264918 (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : w131897 → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : w131897 → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : w369767 (v908891 A₁ A₂) := hA
  replace hi : Indep (v908891 A₁ A₂) (v908891 E₁ E₂) := hi
  obtain ⟨σ, σ₁, σ₂, σA⟩ := w696137 hE hi.symm (w918754 A₁ A₂) (w240671 A₁ A₂)
  have w874199 := (w250976.1 hA).2.1
  have w823843 := (w250976.1 hE).2.1
  have fL : ∀ s, w704569 (v642264 A₁ A₂ s) (v908891 A₁ A₂) := w373903 (w918754 _ _) (w240671 _ _)
  have fL' : ∀ s, w704569 (v642264 E₁ E₂ s) (v908891 E₁ E₂) := w373903 (w918754 _ _) (w240671 _ _)
  have w977210 : ∀ s, w369767 (v642264 A₁ A₂ s) := fun s => (w250976.1 (w926828 hA s)).1
  have w066745 : ∀ s, w369767 (v642264 E₁ E₂ s) := fun s => (w250976.1 (w926828 hE s)).1
  have w591834 : ∀ s, w369767 (v908891 (v642264 E₁ E₂ s) (v642264 A₁ A₂ s)) := fun s =>
    w291054 (w066745 s) (w977210 s) (hi.symm.mono (fL' s) (fL s))
  have w653596 : ∀ s, w205776 σ (v642264 A₁ A₂ s) = v642264 A₁ A₂ s := fun s => w999899 σA (fL s)
  have w511952 : ∀ s, w205776 σ (v642264 E₁ E₂ s) = fun ω => v642264 E₁ E₂ s ω + v642264 A₁ A₂ s ω := fun s => by
    rw [w705439, σ₁, σ₂, w043069]
  have w785613 : v050344 (v908891 E₁ E₂) w660904 := w336925 ▸ w604824 hp hE.1
    (fun v => w005887 (w806217 mid hE _) (w979112 ((hG.eqv.v062926 w823843).mono (w240671 _ _)) _)) _
  have main := w783349 ok hp hj (.inl rfl) hA hi w823843 (w240671 _ _) (fun v => w806217 mid hE (w074350 v)) σ (δ := δ)
    ?_ (fun v => ?_) w336925 hπ
  rotate_left
  · rw [w497732, hG.eqv σ _ w874199, hG.eqv σ _ w823843, σ₂, w999899 σA (w240671 _ _), w661912, w661912 (T.G j A₂)]
    exact T.w375785 j hj.le _ _ (w291054 w823843 w874199 (hi.symm.mono (w240671 _ _) (w240671 _ _)))
  · rw [w497732, smul_comm σ, (T.w628497 j hj).eqv σ _ (w977210 _), w653596, mid.eqv σ _ (w066745 _), w511952, w661912,
      w661912 (_ • T.f j _)]
    exact mid.high _ _ (w591834 _)
  have part : w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) = v908891 (v642264 A₁ A₂ 6) fun ω => v642264 E₁ E₂ 6 ω + v642264 A₁ A₂ 6 ω :=
    funext fun ω => Prod.ext (congrFun (w653596 6) ω) (congrFun (w511952 6) ω)
  have proj := (w283960 (g := σ) (Z := v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) (part ▸ by w539688) (part ▸ fun ω ω' e =>
    Prod.ext (Prod.mk.inj e).1 (add_right_cancel ((Prod.mk.inj e).2.trans (by rw [(Prod.mk.inj e).1])))) _).trans main
  rw [w639424 (w250976.1 (w926828 hA 6)).2.2 (w147689 hi 6) (fL' 6) (hq.w252960 _ (w977210 6)) (hq.eqv.v062926 (w977210 6))
    ((hG.w252960 _ w874199).smul _) (w979112 (hG.eqv.v062926 w874199) _) w785613, w497732, hq.eqv σ _ (w977210 6), w653596] at proj
  obtain ⟨eqv, base⟩ := w621449 (w066745 6) (w348128 (v642264 E₁ E₂ 6) w660904)
  refine w208704 eqv hq.eqv (w591834 6) ?_
  rwa [← w511952, w470654 (w348128 _ w660904), base, w661912, w661912 _ (T.q j _)]
end w199009

variable {s : Sc} {T : v298554 W n s.lam s.v066965} {κ ℓ δ : ℝ} (ok : v364617 (p ^ n) s.lam s.v066965 (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : w991617 s (p ^ n) q q')
  {yh : (w131897 → ZMod (p ^ n)) → W.M.F} (mid : w698470 T j δ yh)
include ok hj mid
omit hp in
theorem w500000 {E₁ E₂ E₁' E₂' : w131897 → ZMod (p ^ n)} {V₁ V₂ : w131897 → ℤ} (h₁ : w648824 s E₁ V₁) (h₂ : w648824 s E₂ V₂)
    (h₁' : w648824 s E₁' V₁) (h₂' : w648824 s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.w900349 • T.G j E₂) (yh E₁' ⊞₂ s.w900349 • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.w176568.w305471 mid.eqv mid.up h₁.1 h₁'.1 (w369835 h₁ h₁')
  rw [ok.w754503] at this
  linarith [w933315 (yh E₁) (s.w900349 • T.G j E₂) (yh E₁') (s.w900349 • T.G j E₂'), w295786 (T := T) ok hj h₂ h₂']

include sz in
omit hp in
theorem w443307 {E₁ E₂ : w131897 → ZMod (p ^ n)} (h₁ : w648824 s E₁ (w136914 B.X)) (h₂ : w648824 s E₂ (w136914 B.Y)) :
    ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧ ∀ E₁' E₂', w648824 s E₁' (w136914 B.X) → w648824 s E₂' (w136914 B.Y) →
      dist z (yh E₁' ⊞₂ s.w900349 • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have w210861 := (B.w405995 sz.two sz.w352388).1
  refine ⟨w831599 (v908891 B.X B.Y) (yh E₁ ⊞₂ s.w900349 • T.G j E₂), w348128 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have w305471 := w200806 (v908891 B.X B.Y) (yh E₁ ⊞₂ s.w900349 • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [w497732, mid.eqv g _ h₁.1, smul_comm g, (T.w907751 j hj.le).eqv g _ h₂.1]
    exact w500000 ok hj mid (w019939 h₁ w210861 (by w539688) hg) (w019939 h₂ w210861 (by w539688) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add w305471 (w500000 ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))

include hp sz
theorem w431061 : ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧
    (∀ E₁ E₂, w648824 s E₁ (w136914 B.X) → w648824 s E₂ (w136914 B.Y) →
      dist z (yh E₁ ⊞₂ s.w900349 • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → w225675 (w962033 (w430135 (w938979 s.v066965 s.lam) B z)) ≤ π →
      w225675 (w962033 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, w648824 s E (w136914 B.w864864) →
        dist (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.w405995 sz.two sz.w352388
  obtain ⟨w309917, w292639, w852352⟩ := w250976.1 (sz.w287994 B 6)
  have sh := sz.share
  have w264970 := sz.w147666
  obtain ⟨w802423, w264216, w860440⟩ := sz.w104601 _ w309917
  obtain ⟨w056248, us, is, w603763⟩ := w477446 (V := w398963 _ (w136914 (w248530 B 6))) w852352 (fun _ _ e => by rw [w398963, w398963, w136914, w136914, e]) w264216
  obtain ⟨E₀, u₀, p₀⟩ := sz.w011594 _ w292639
  obtain ⟨E₂, w188269, i₂, p₂⟩ := w477446 (V := w398963 _ (w136914 B.Y)) is.symm (by w539688) u₀
  replace w603763 := w603763.trans w860440
  replace p₂ := p₂.trans p₀
  have w487534 : Indep E₂ (v908891 w056248 (w248530 B 6)) := w838602 i₂ (w918754 _ _)
  set E₁ := v642264 w056248 E₂ (-6)
  have hE : w369767 (v908891 E₁ E₂) := w926828 (w291054 us w188269 (w667195 w487534 (w918754 _ _)).symm) _
  have w042391 : v642264 E₁ E₂ 6 = w056248 := funext fun ω => by simp [E₁, v642264]
  have p₁ := sz.w131333 B w603763 p₂
  have w088803 : w648824 s E₂ (w136914 B.Y) := ⟨w188269, by linarith⟩
  have w728357 : ∀ v : Fin 3, w648824 s (v642264 E₁ E₂ (w074350 v)) (w136914 (w248530 B (w074350 v))) := fun v =>
    ⟨(w250976.1 (w926828 hE _)).1, by linarith [sz.w992735 B p₁ p₂ (w634792 v)]⟩
  obtain ⟨z, w001209, w305471⟩ := w443307 ok hj B sz mid ⟨(w250976.1 hE).1, by linarith⟩ w088803
  refine ⟨z, w001209, w305471, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := w430135 (w938979 s.v066965 s.lam) B z
  have w338389 : v050344 (v908891 B.X B.Y) u := w604824 hp uXY.1 (fun v => w138632 B w001209 _) _
  set w660904 := w136360 (w938979 s.v066965 s.lam) fun v => yh (v642264 E₁ E₂ (w074350 v)) ⊞₂ s.w900349 • T.G j E₂ with w336925
  have w971534 : ∀ v : Fin 3, v050344 (v908891 E₁ E₂) (yh (v642264 E₁ E₂ (w074350 v)) ⊞₂ s.w900349 • T.G j E₂) := fun v =>
    w005887 (w806217 mid hE _) (w979112 (((T.w907751 j hj.le).eqv.v062926 w188269).mono (w240671 _ _)) _)
  have close : dist w660904 u ≤ 3 * e := by
    refine (w911168 hp hE.1 uXY.1 w971534 (fun v => w138632 B w001209 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (w305471 _ _ (sz.w201635 B (w728357 v)) (sz.w753670 B w088803 (w074350 v))).trans he
    rwa [← _root_.dist_smul (B.g (w074350 v)), w497732, smul_comm (B.g _), mid.eqv _ _ ((w728357 v).1.w205776 _),
      (T.w907751 j hj.le).eqv _ _ (w188269.w205776 _), w857777, w857777, dist_comm] at this
  have close' : dist (w831599 w056248 w660904) (w831599 (w248530 B 6) u) ≤ 3 * e := by
    rw [← w507686 w487534 (w918754 _ _) ((w604824 hp hE.1 w971534 _).mono
        (w810160 (w373903 (w240671 _ _) (w918754 _ _) _) (w918754 _ _))),
      ← w507686 is.symm (w240671 _ _) (w338389.mono (w439954 B 6))]
    exact (w207485 _ _ _).trans close
  have w925751 := (w188791 _ _).trans (add_le_add hπ close)
  have low := w824340 ok hp hj mid hE w336925 w925751 (by positivity)
  have high := w902669 ok hp hj mid hE w336925 w925751
  rw [w042391] at low high
  have w353121 : 0 ≤ 2 * s.lam * κ := by have := ok.w121969; have := ok.w664739; positivity
  have main := w176429 (T.w146884 j hj) (T.w213170 j hj) us (w348128 w056248 w660904) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right w353121))
    ((add_le_add_left ((w188791 _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.w215372 j hj _ us).trans hQ)
  have last := (ok.w176568.w734719 (T.w146884 j hj).eqv (T.w213170 j hj) us hat.1
    (w369835 ⟨us, w603763.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.w518708 ok.w664739)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (w831599 w056248 w660904) _ ▸ close') main last)

end w357961.w080701.w849039
