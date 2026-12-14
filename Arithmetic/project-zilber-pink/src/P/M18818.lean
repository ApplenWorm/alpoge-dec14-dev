module

public import P.M31952

namespace w357961.w534253.w357961.w080701.w849039
export _root_.w357961.w080701.w849039 (w507686)
end w357961.w534253.w357961.w080701.w849039
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w647718 w504155)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w849039
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w849039
open w903466 w181844

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem w176429 [Fintype Γ] [AddCommGroup Γ] {x : (w131897 → Γ) → W.M.F} (hx : w762319 x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • w851296 W E) {E : w131897 → Γ} (hE : w369767 E) {y : W.M.F} (hy : v050344 E y)
    {β γ Q : ℝ} (low : w074979 β x E id y) (high : w838105 β (w963006 E y) x)
    (hγ : w225675 (w962033 y) + β ≤ γ) (hQ : w225675 (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := w621449 hE hy
  have hb := w647718 eqv hx high hE
  rw [base] at hb
  have ha := w504155 hx h hE.1 (f := id) hE hy low
  rw [Function.id_comp, w044525] at ha
  obtain ⟨E', w745764, i'⟩ := w264918 Γ hE.1
  have hβ : 0 ≤ β := dist_nonneg.trans (low E' w745764 i')
  have hd := v758105 y (x E)
  have h₀ := w603083 (x E)
  have h₁ := w603083 (w962033 y)
  have sq := pow_le_pow_left₀ (w603083 y) (hb.trans (by linarith : _ ≤ w225675 (x E) + γ)) 2
  rw [← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ γ)])

section w199009
variable {lam η τ κ ℓ δ π : ℝ} {T : v298554 W n lam η} (ok : v364617 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p)
  {j : ℕ} (hj : j < n) {yh : (w131897 → ZMod (p ^ n)) → W.M.F} (mid : w698470 T j δ yh)
  {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) {w660904 : W.M.F}
  (w336925 : w660904 = w136360 (w938979 η lam) fun v => yh (v642264 E₁ E₂ (w074350 v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : w225675 (w962033 w660904) ≤ π)
include mid hE
omit [W.IsDense] in
theorem w806217 (v : ℤ) : v050344 (v908891 E₁ E₂) (yh (v642264 E₁ E₂ v)) :=
  (mid.eqv.v062926 (w250976.1 (w926828 hE v)).1).mono
    (w373903 (w918754 _ _) (w240671 _ _) v)

include ok hp hj w336925 hπ
theorem w824340 (hτ : 0 ≤ τ) :
    w074979 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (v642264 E₁ E₂ 6) id
      (w831599 (v642264 E₁ E₂ 6) w660904) := by
  refine w121294 ok hp hj (.inr rfl) hE.1 (w250976.1 hE).2.1 (w240671 _ _) (w918754 _ _)
    (c := fun v => yh (v642264 E₁ E₂ (w074350 v))) (fun v => w806217 mid hE _) (fun v L hL iL => ?_) w336925 hπ
    (w373903 (w918754 _ _) (w240671 _ _) 6) ((w206529 fun _ h => h rfl).trans_le hτ)
  have lv := w373903 (w918754 E₁ E₂) (w240671 E₁ E₂) (w074350 v)
  exact mid.low L _ (w291054 hL (w250976.1 (w926828 hE (w074350 v))).1 (w667195 iL lv))

theorem w902669 :
    w838105 (3 * δ + 2 * √(20 * lam * ℓ * π)) (w963006 (v642264 E₁ E₂ 6) (w831599 (v642264 E₁ E₂ 6) w660904))
      (T.q j) := by
  have hG := T.w907751 j hj.le
  have hq := T.w146884 j hj
  obtain ⟨A, hA, hi⟩ := w264918 (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : w131897 → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : w131897 → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : w369767 (v908891 A₁ A₂) := hA
  replace hi : Indep (v908891 E₁ E₂) (v908891 A₁ A₂) := hi.symm
  obtain ⟨σ, σ₁, σ₂, σA⟩ := w696137 hE hi (w918754 A₁ A₂) (w240671 A₁ A₂)
  have lE := w373903 (w918754 E₁ E₂) (w240671 E₁ E₂)
  have w053395 := w373903 (w918754 A₁ A₂) (w240671 A₁ A₂)
  have w087680 := fun s => (w250976.1 (w926828 hE s)).1
  have w871664 := fun s => (w250976.1 (w926828 hA s)).1
  have w238383 := fun s => w291054 (w087680 s) (w871664 s) (w667195 (w838602 hi (lE s)) (w053395 s))
  have w874199 := (w250976.1 hA).2.1
  have w823843 := (w250976.1 hE).2.1
  have w216729 : ∀ s, w205776 σ (v642264 E₁ E₂ s) = fun ω => v642264 E₁ E₂ s ω + v642264 A₁ A₂ s ω := fun s => by
    rw [w705439, σ₁, σ₂, w043069]
  have w653596 : ∀ s, w205776 σ (v642264 A₁ A₂ s) = v642264 A₁ A₂ s := fun s => w999899 σA (w053395 s)
  have main := w783349 ok hp hj (.inl rfl) hA hi.symm w823843 (w240671 _ _)
    (c := fun v => yh (v642264 E₁ E₂ (w074350 v))) (fun v => w806217 mid hE _) σ (δ := δ) ?_ (fun v => ?_)
    w336925 hπ
  rotate_left
  · rw [w497732, hG.eqv σ _ w874199, hG.eqv σ _ w823843, w999899 σA (w240671 _ _), σ₂, w661912,
      T.w375785 j hj.le _ _ (w291054 w823843 w874199 (w667195 (w838602 hi (w240671 _ _))
        (w240671 _ _))), w661912]
  · rw [w497732, smul_comm σ, (T.w628497 j hj).eqv σ _ (w871664 _), w653596, mid.eqv σ _ (w087680 _), w216729]
    simpa only [w661912] using mid.high _ _ (w238383 (w074350 v))
  have w785613 : v050344 (v908891 E₁ E₂) w660904 := w336925 ▸ w604824 hp hE.1
    (fun v => w005887 (w806217 mid hE _) (w979112 ((hG.eqv.v062926 w823843).mono (w240671 _ _)) _)) _
  have w733864 : σ • T.q j (v642264 A₁ A₂ 6) = T.q j (v642264 A₁ A₂ 6) := by rw [hq.eqv σ _ (w871664 6), w653596]
  have part : w205776 σ (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6)) =
      v908891 (v642264 A₁ A₂ 6) (w205776 σ (v642264 E₁ E₂ 6)) := funext fun ω => Prod.ext (congrFun (w653596 6) ω) rfl
  have key : w831599 (v642264 E₁ E₂ 6) w660904 ⊞₂ T.q j (v642264 A₁ A₂ 6) = w831599 (v908891 (v642264 A₁ A₂ 6) (v642264 E₁ E₂ 6))
      ((T.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η lam • T.G j A₂) ⊞₂ w660904) := by
    rw [w661912, w639424 (w250976.1 (w926828 hA 6)).2.2 (w147689 hi.symm 6)
      (lE 6) (hq.w252960 _ (w871664 6)) (hq.eqv.v062926 (w871664 6)) ((hG.w252960 _ w874199).smul _)
      (w979112 (hG.eqv.v062926 w874199) _) w785613]
  obtain ⟨eqv, base⟩ := w621449 (w087680 6) (w348128 (v642264 E₁ E₂ 6) w660904)
  refine w208704 eqv hq.eqv (w238383 6) ?_
  rw [← w216729, w470654 (w348128 _ w660904), base, ← w733864, ← w497732, w733864, key]
  refine (w283960 (part ▸ fun ω ω' e => ?_) (part ▸ fun ω ω' e => ?_) _).trans main
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (by rw [w216729]; simp only [e₁, e₂])
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [w216729] at e₂
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

end w199009

variable {s : Sc} {T : v298554 W n s.lam s.v066965} {κ ℓ δ : ℝ}
  (ok : v364617 (p ^ n) s.lam s.v066965 (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : w991617 s (p ^ n) q q')
  {yh : (w131897 → ZMod (p ^ n)) → W.M.F} (mid : w698470 T j δ yh)
include ok hj mid
omit hp in
theorem w500000 {E₁ E₂ E₁' E₂' : w131897 → ZMod (p ^ n)} {V₁ V₂ : w131897 → ℤ} (h₁ : w648824 s E₁ V₁)
    (h₂ : w648824 s E₂ V₂) (h₁' : w648824 s E₁' V₁) (h₂' : w648824 s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.w900349 • T.G j E₂) (yh E₁' ⊞₂ s.w900349 • T.G j E₂') ≤
      2 * δ + 2 * (s.lam * κ) := by
  have a := ok.w176568.w305471 mid.eqv mid.up h₁.1 h₁'.1 (w369835 h₁ h₁')
  have b := w295786 (T := T) ok hj h₂ h₂'
  rw [ok.w754503] at a
  linarith [w933315 (yh E₁) (s.w900349 • T.G j E₂) (yh E₁') (s.w900349 • T.G j E₂')]

include sz in
omit hp in
theorem w443307 {E₁ E₂ : w131897 → ZMod (p ^ n)} (h₁ : w648824 s E₁ (w136914 B.X))
    (h₂ : w648824 s E₂ (w136914 B.Y)) :
    ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧ ∀ E₁' E₂', w648824 s E₁' (w136914 B.X) → w648824 s E₂' (w136914 B.Y) →
      dist z (yh E₁' ⊞₂ s.w900349 • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have loc : Loc (v908891 B.X B.Y) := (B.w405995 sz.two sz.w352388).1
  set u := yh E₁ ⊞₂ s.w900349 • T.G j E₂
  refine ⟨w831599 (v908891 B.X B.Y) u, w348128 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have w305471 : dist u (w831599 (v908891 B.X B.Y) u) ≤ 2 * δ + 2 * (s.lam * κ) :=
    w200806 _ u fun g hg => by
      rw [w497732, smul_comm g, mid.eqv g _ h₁.1, (T.w907751 j hj.le).eqv g _ h₂.1]
      exact w500000 ok hj mid (w019939 h₁ loc (by w539688) hg) (w019939 h₂ loc (by w539688) hg)
        h₁ h₂
  linarith [w500000 ok hj mid h₁ h₂ h₁' h₂', dist_triangle_left (w831599 (v908891 B.X B.Y) u)
    (yh E₁' ⊞₂ s.w900349 • T.G j E₂') u]

include hp sz
theorem w431061 : ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧
    (∀ E₁ E₂, w648824 s E₁ (w136914 B.X) → w648824 s E₂ (w136914 B.Y) →
      dist z (yh E₁ ⊞₂ s.w900349 • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → w225675 (w962033 (w430135 (w938979 s.v066965 s.lam) B z)) ≤ π →
      w225675 (w962033 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ →
      2 * s.lam * √(n + 1) ≤ Q → ∀ E, w648824 s E (w136914 B.w864864) →
        dist (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z)) (T.q j E) ≤
          3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.w405995 sz.two sz.w352388
  obtain ⟨w287050, w292639, w607195⟩ := w250976.1 (sz.w287994 B 6)
  have J₀ := sz.w147666
  have J₁ := sz.share
  obtain ⟨F₀, w287771, w335757⟩ := sz.w104601 _ w287050
  obtain ⟨F, w532672, w768789, w567507⟩ := w477446 (V := w398963 _ (w136914 (w248530 B 6))) w607195
    (fun ω ω' e => by simp only [w398963, w136914, e]) w287771
  obtain ⟨G₀, w660151, w259744⟩ := sz.w011594 _ w292639
  obtain ⟨E₂, w823843, w487534, w932716⟩ := w477446 (V := w398963 _ (w136914 B.Y)) w768789.symm (by w539688) w660151
  replace w567507 := w567507.trans w335757
  replace w932716 := w932716.trans w259744
  have w253183 : Indep E₂ (v908891 F B.w864864) := w838602 w487534 (w918754 _ _)
  set E₁ := v642264 F E₂ (-6)
  have hE : w369767 (v908891 E₁ E₂) :=
    w926828 (w291054 w532672 w823843 (w667195 w253183 (w918754 _ _)).symm) _
  have L₆ : v642264 E₁ E₂ 6 = F := funext fun ω => by simp only [E₁, v642264]; push_cast; ring
  have p₁ : v780494 (fun ω => E₁ ω ≠ w398963 _ (w136914 B.X) ω) ≤ 5 * s.J⁻¹ ^ 5 :=
    (sz.w131333 B w567507 w932716).trans_eq (by ring)
  have w071976 : w648824 s E₁ (w136914 B.X) := ⟨(w250976.1 hE).1, by linarith⟩
  have w088803 : w648824 s E₂ (w136914 B.Y) := ⟨w823843, by linarith⟩
  have w886505 : ∀ v : Fin 3, w648824 s (v642264 E₁ E₂ (w074350 v)) (w136914 (w248530 B (w074350 v))) := fun v =>
    ⟨(w250976.1 (w926828 hE _)).1, by linarith [sz.w992735 B p₁ w932716 (w634792 v)]⟩
  obtain ⟨z, w001209, w305471⟩ := w443307 ok hj B sz mid w071976 w088803
  refine ⟨z, w001209, w305471, fun π e γ Q he hπ w957662 hγ hQ E hat => ?_⟩
  set u := w430135 (w938979 s.v066965 s.lam) B z
  set w660904 := w136360 (w938979 s.v066965 s.lam) fun v => yh (v642264 E₁ E₂ (w074350 v)) ⊞₂ s.w900349 • T.G j E₂ with w336925
  have fl : ∀ v : Fin 3, v050344 (v908891 E₁ E₂) (yh (v642264 E₁ E₂ (w074350 v)) ⊞₂ s.w900349 • T.G j E₂) := fun v =>
    w005887 (w806217 mid hE _) (w979112 (((T.w907751 j hj.le).eqv.v062926 w823843).mono (w240671 _ _)) _)
  have w038678 : ∀ v : Fin 3, dist (yh (v642264 E₁ E₂ (w074350 v)) ⊞₂ s.w900349 • T.G j E₂) (B.g (w074350 v) • z) ≤ e :=
    fun v => by
      have d := (w305471 _ _ (sz.w201635 B (w886505 v)) (sz.w753670 B w088803 (w074350 v))).trans he
      rw [← _root_.dist_smul (B.g (w074350 v)), w497732, smul_comm (B.g _), mid.eqv _ _ ((w886505 v).1.w205776 _),
        (T.w907751 j hj.le).eqv _ _ (w823843.w205776 _), w857777, w857777, dist_comm] at d
      exact d
  have close : dist w660904 u ≤ 3 * e := (w911168 hp hE.1 uXY.1 fl (fun v => w138632 B w001209 _) _).trans
    ((Finset.sum_le_sum fun v _ => w038678 v).trans_eq (by simp))
  have proj := (w207485 (v908891 F B.w864864) w660904 u).trans close
  rw [w507686 w253183 (w918754 _ _) ((w604824 hp hE.1 fl _).mono
      (w810160 (w373903 (w240671 _ _) (w918754 _ _) _) (w918754 _ _))),
    w507686 (Z := v908891 F B.w864864) (E := B.w864864) (u := u) w768789.symm (w240671 _ _)
      ((w604824 hp uXY.1 (fun v => w138632 B w001209 _) _).mono (w439954 B 6))] at proj
  have w925751 : w225675 (w962033 w660904) ≤ π + 3 * e := (w188791 _ _).trans (add_le_add hπ close)
  have low := w824340 ok hp hj mid hE w336925 w925751 (by positivity)
  have high := w902669 ok hp hj mid hE w336925 w925751
  rw [L₆] at low high
  have w353121 : 0 ≤ 2 * s.lam * κ := mul_nonneg (mul_nonneg zero_le_two ok.w121969) ok.w664739
  have main := w176429 (γ := γ) (Q := Q) (T.w146884 j hj) (T.w213170 j hj) w532672 (w348128 F w660904)
    low (fun X X' h => (high X X' h).trans (le_add_of_nonneg_right w353121))
    (by linarith [w188791 (w831599 F w660904) (w831599 B.w864864 u)]) ((T.w215372 j hj F w532672).trans hQ)
  have last := (ok.w176568.w734719 (T.w146884 j hj).eqv (T.w213170 j hj) w532672 hat.1
    (w369835 ⟨w532672, w567507.trans (by linarith)⟩ hat)).trans
      (mul_le_mul_of_nonneg_right ok.w518708 ok.w664739)
  linarith [dist_triangle4 (w831599 B.w864864 u) (w831599 F w660904) (T.q j F) (T.q j E),
    dist_comm (w831599 F w660904) (w831599 B.w864864 u)]

end w357961.w534253.w357961.w080701.w849039
