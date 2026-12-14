module

public import P.M69268

namespace w357961.w534253.w357961.w080701.w849039
export _root_.w357961.w080701.w849039 (w834225 w469146 w315389 w855205 w426155 w208704)
export _root_.w357961.w080701.w849039 (w622291 w188791 w082672 w857777)
end w357961.w534253.w357961.w080701.w849039
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w408906 w051627 w200806 w401404 w291415 w622988)
export _root_.w357961.w080701 (w621449 w548543 v918804)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 w181844 w849039

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {Γ Δ : Type} {n : ℕ}

theorem w681938.w305471 {lam η : ℝ} {T : v298554 W n lam η} {q : ℕ} [NeZero q] {j δ e}
    {yo w030822 : (w131897 → ZMod q) → W.M.F} (h : w681938 T j δ yo) (h' : Eqv w030822) {X : w131897 → ZMod q}
    (hX : w369767 X) (hd : dist (yo X) (w030822 X) ≤ e) : w681938 T j (δ + 2 * e) w030822 := by
  have d : ∀ X', w369767 X' → dist (yo X') (w030822 X') ≤ e := fun X' hX' =>
    (w469146 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · set a := T.q j fun ω => E ω + ((X' ω).val : ZMod (p ^ n))
    linarith [h.w807418 X' hX' E hE hi, dist_triangle4 (a ⊞₂ w030822 X') (a ⊞₂ yo X') (T.q j E ⊞₂ yo X')
      (T.q j E ⊞₂ w030822 X'), w834225 a (w030822 X') (yo X'),
      w834225 (T.q j E) (yo X') (w030822 X'), d X' hX', dist_comm (yo X') (w030822 X')]
  · set F := w999028 η lam • w851296 W E'
    set y := yo fun ω => E ω + E' ω
    linarith [h.up E E' hE, dist_triangle4 (w030822 (fun ω => E ω + E' ω) ⊞₂ F) (y ⊞₂ F) (yo E ⊞₂ F)
      (w030822 E ⊞₂ F), w478103 (w030822 fun ω => E ω + E' ω) y F, w478103 (yo E) (w030822 E) F,
      d _ (w082672 hE), d E (w250976.1 hE).1, dist_comm y (w030822 fun ω => E ω + E' ω)]

namespace w849039
open _root_.w357961.w080701.w849039
variable [W.IsDense]
private theorem w590779 {q q' m : ℕ} (B : Box q q') (E : w131897 → ZMod m) :
    (∀ v, w704569 (w248530 B v) (v908891 B.X (v908891 E B.Y))) ∧ w704569 E (v908891 B.X (v908891 E B.Y)) :=
  ⟨w705083 B (w918754 _ _) fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2,
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩

omit [NeZero p] in
theorem w926319 [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (w041845 : θ + ϱ = 3 * l)
    {X₀ C : w131897 → Γ} {Z : w131897 → Δ} (h₀ : w369767 X₀) (hi : Indep X₀ Z) (hC : w704569 C Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v)) {g : w328301} (g₀ : w205776 g X₀ = X₀)
    (w153652 : w205776 g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • w851296 W X₀ ⊞₂ y v) = l • w851296 W X₀ ⊞₂ y v) :
    g • w831599 C (w136360 θ y) ⊞₂ ϱ • w851296 W X₀ = w831599 C (w136360 θ y) ⊞₂ ϱ • w851296 W X₀ := by
  have key : g • (ϱ • w851296 W X₀ ⊞₂ w136360 θ y) = ϱ • w851296 W X₀ ⊞₂ w136360 θ y := by
    have split : w136360 θ (fun v => l • w851296 W X₀ ⊞₂ y v) = ϱ • w851296 W X₀ ⊞₂ w136360 θ y := by
      rw [w136360, w896687 (w085346 hp) h₀ hi hy, Nat.cast_ofNat, w051627 h₀ hi (w118409 (w085346 hp) hy 6)
        (by rw [← w041845]; exact le_self_add), ← w041845, add_tsub_cancel_left]
    rw [← split, w619275 hp (h₀.1.v908891 hi.2.1) fun v =>
      w005887 (w979112 ((w866599 h₀.1).mono (w918754 _ _)) _) ((hy v).mono (w240671 _ _))]
    simp only [gy]
  have proj := w680648 hi hC ((w386961 h₀.1).smul ϱ) (w979112 (w866599 h₀.1) ϱ)
    (w604824 hp hi.2.1 hy θ)
  have e := congrArg (g • ·) proj
  rw [w622988, key, show w205776 g (v908891 X₀ C) = v908891 (w205776 g X₀) (w205776 g C) from rfl, g₀, w153652,
    w542026 (Z' := v908891 X₀ C) ?_ ?_, proj, w497732, smul_comm g ϱ, w700113 g h₀.1, g₀] at e
  · rw [w661912, ← e, w661912]
  · w539688
  · intro ω ω' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    simp only [v908891, h₁] at h₂ ⊢
    rw [add_right_cancel h₂]

variable {s : Sc} {T : v298554 W n s.lam s.v066965} {κ ℓ : ℝ}
  (ok : v364617 (p ^ n) s.lam s.v066965 (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : w991617 s (p ^ n) q q')
include ok hj
omit hp in
theorem w295786 {E E' : w131897 → ZMod (p ^ n)} {V : w131897 → ℤ} (h : w648824 s E V) (h' : w648824 s E' V) :
    dist (s.w900349 • T.G j E) (s.w900349 • T.G j E') ≤ s.lam * κ := by
  have := ok.w176568.w734719 (w315389 (T.w907751 j hj.le).eqv s.w900349) ((T.w515524 j hj.le).smul s.w900349) h.1 h'.1
    (w369835 h h')
  rwa [Sc.w900349, ok.w754503] at this

include hp sz
section w199009
variable {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (hi : Indep B.X (v908891 E B.Y)) {w660904 : W.M.F}
  (w336925 : w660904 = w136360 (w938979 s.v066965 s.lam) fun v => s.w900349 • w851296 W (w248530 B (w074350 v)) ⊞₂ s.w900349 • T.G j E)
include hE hi w336925
theorem w823193 (w676859 : v780494 (fun ω => E ω ≠ w398963 _ (w136914 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : w225675 (w962033 w660904) ≤ π) :
    w074979 (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (w248530 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (w831599 (w248530 B 6) w660904) := by
  obtain ⟨w221785, hD⟩ := w590779 B E
  have hV : w704569 (w398963 (p ^ n) (w136914 B.X)) (v908891 B.X (v908891 E B.Y)) := fun _ _ e => by
    simp only [w398963, w136914, (Prod.mk.inj e).1]
  have tau : ∀ v : ℕ, v ≤ 6 →
      v780494 (fun ω => v642264 (w398963 (p ^ n) (w136914 B.X)) E v ω ≠ w398963 (p ^ n) (w136914 (w248530 B v)) ω) ≤ 2 * s.J⁻¹ ^ 4 :=
    fun v w573381 => by
    linarith [sz.w992735 B (E₁ := w398963 (p ^ n) (w136914 B.X)) (a := 0) (by simp [v780494]) w676859 w573381, sz.share,
      sz.w147666]
  refine w121294 ok hp hj (.inl rfl) (hi.1.v908891 hi.2.1) hE hD hV
    (c := fun v => s.w900349 • w851296 W (w248530 B (w074350 v))) (δ := s.lam * κ)
    (fun v => w979112 ((w866599 (w250976.1 (sz.w287994 B _)).1.1).mono (w221785 _)) _)
    (fun v L hL w935669 => ?_) w336925 hπ (w221785 6) ?_
  rotate_left
  · have w968546 := tau 6 le_rfl
    simp only [Nat.cast_ofNat] at w968546
    exact (w344807 fun ω h e => h (by rw [e]; simp [w398963, w136914])).trans w968546
  have hx := w315389 (T.w628497 j hj).eqv s.w900349
  have hl := (T.w079639 j hj).smul s.w900349
  have w582664 := w548543 hx hl hL (w667195 w935669 (w221785 (w074350 v))) fun x => (x.val : ZMod (p ^ n))
  have w176568 := ok.w176568.w734719 hx hl (shift hL w935669 (w373903 hV hD (w074350 v))).1
    (shift (f := fun ω => ((w248530 B (w074350 v) ω).val : ZMod (p ^ n))) hL w935669 fun ω ω' e => by
      simp only [w221785 (w074350 v) ω ω' e]).1
    ((w344807 fun ω h e => h (by rw [e]; simp [w398963, w136914])).trans (tau _ (w634792 v)))
  simp only [Sc.w900349, ok.w754503] at w582664 w176568 ⊢
  rw [← w582664]
  exact (w478103 _ _ _).trans w176568

theorem w415684 : w838105 0 (w963006 (w248530 B 6) (w831599 (w248530 B 6) w660904)) fun X => w999028 s.v066965 s.lam • w851296 W X := by
  obtain ⟨w221785, hD⟩ := w590779 B E
  have hG := T.w907751 j hj.le
  have w606797 : ∀ v, w369767 (w248530 B v) := fun v => (w250976.1 (sz.w287994 B v)).1
  obtain ⟨hx, h₆⟩ := w621449 (w606797 6) (w348128 (w248530 B 6) w660904)
  obtain ⟨X₀, u₀, i₀⟩ := w264918 (ZMod q) (hi.1.v908891 hi.2.1)
  obtain ⟨g, w315688, w180953⟩ := w749974 (w250976.1 (B.w405995 sz.two sz.w352388)).1
    (w426155 hi i₀.symm) (w240671 _ _)
  have w991681 := w182532 B w315688 (funext fun ω => congrArg (·.1.2) (congrFun w180953 ω))
  have g₀ : w205776 g X₀ = X₀ := funext fun ω => congrArg Prod.snd (congrFun w180953 ω)
  have key := w926319 hp (l := s.w900349) ok.w935582 u₀ i₀ (w221785 6)
    (fun v => w005887 (w979112 ((w866599 (w606797 (w074350 v)).1).mono (w221785 _)) s.w900349)
      (w979112 ((hG.eqv.v062926 hE).mono hD) s.w900349)) g₀ (w991681 6) fun v => by
    rw [(w408906 (w667195 i₀ (w810160 (w221785 _) hD)) ((w386961 u₀.1).smul _)
      (w979112 (w866599 u₀.1) _) (w979112 ((w866599 (w606797 _).1).mono (w918754 _ _)) _)
      (w979112 ((hG.eqv.v062926 hE).mono (w240671 _ _)) _)).2, w497732, w497732, smul_comm g _ (w851296 W X₀),
      w700113 g u₀.1, g₀, smul_comm g _ (w851296 W _), w700113 g (w606797 _).1, w991681, smul_comm g _ (T.G j E),
      hG.eqv g E hE, show w205776 g E = E from funext fun ω => congrArg (·.1.1) (congrFun w180953 ω),
      w661912 (_ • w851296 W X₀), ((w291415 (W := W) (Γ := ZMod q)).smul s.w900349) _ X₀
        (w291054 (w606797 _) u₀ (w667195 i₀ (w221785 _)).symm)]
    exact congrArg (· ⊞₂ _) (w661912 _ _)
  rw [← w336925] at key
  refine w208704 hx (w315389 w401404 _) (w291054 (w606797 6) u₀ (w667195 i₀ (w221785 6)).symm) ?_
  rw [← w991681, ← hx g _ (w606797 6), h₆, key, dist_self]

theorem w368692 (w676859 : v780494 (fun ω => E ω ≠ w398963 _ (w136914 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : w225675 (w962033 w660904) ≤ π) :
    w681938 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (w963006 (w248530 B 6) (w831599 (w248530 B 6) w660904)) := by
  have u₆ : w369767 (w248530 B 6) := (w250976.1 (sz.w287994 B 6)).1
  obtain ⟨hx, h₆⟩ := w621449 u₆ (w348128 (w248530 B 6) w660904)
  refine ⟨hx, fun X hX => ?_, fun E₁ E₂ h => (w415684 ok hp hj B sz hE hi w336925 E₁ E₂ h).trans
    (by linarith [mul_nonneg ok.w121969 ok.w664739, Real.sqrt_nonneg (20 * s.lam * ℓ * π)])⟩
  obtain ⟨g, rfl⟩ := w855205 u₆ hX
  have w807418 := w622291 (T.w146884 j hj).eqv (w823193 ok hp hj B sz hE hi w336925 w676859 hπ) g
  rw [← hx g _ u₆, h₆]
  exact fun E' w745764 hi' => (w807418 E' w745764 hi').trans (le_of_eq (by ring))

end w199009

theorem w815388 : ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧
    (∀ E, w648824 s E (w136914 B.Y) → dist z (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, w225675 (w962033 (w430135 (w938979 s.v066965 s.lam) B z)) ≤ π →
      w681938 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (w963006 B.w864864 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z))) := by
  rw [show B.w864864 = w248530 B 6 from rfl]
  have uXY := B.w405995 sz.two sz.w352388
  obtain ⟨w275999, w292639, w239180⟩ := w250976.1 uXY
  have hG := T.w907751 j hj.le
  obtain ⟨E₀, u₀, p₀⟩ := sz.w011594 B.Y w292639
  obtain ⟨E, hE, hi, pE⟩ := w477446 (V := w398963 (p ^ n) (w136914 B.Y)) w239180.symm
    (fun _ _ e => by simp only [w398963, w136914, e]) u₀
  have hat : w648824 s E (w136914 B.Y) := ⟨hE, by linarith [pE.trans p₀, sz.share, sz.w147666]⟩
  set u := s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E
  have w305471 : ∀ E', w648824 s E' (w136914 B.Y) →
      dist (w831599 (v908891 B.X B.Y) u) (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' w745764 => ((dist_triangle_left _ _ u).trans (add_le_add
    (w200806 _ u fun g hg => by
      rw [w497732, smul_comm g, w700113 g w275999.1, w999899 hg (w918754 _ _), smul_comm g,
        hG.eqv g E hE]
      exact (w834225 _ _ _).trans (w295786 ok hj (w019939 hat uXY.1 (by w539688) hg) hat))
    ((w834225 _ _ _).trans (w295786 (T := T) ok hj hat w745764)))).trans_eq (two_mul _).symm
  refine ⟨_, w348128 _ _, w305471, fun π hπ => ?_⟩
  obtain ⟨w221785, hD⟩ := w590779 B E
  set w660904 := w136360 (w938979 s.v066965 s.lam) fun v => s.w900349 • w851296 W (w248530 B (w074350 v)) ⊞₂ s.w900349 • T.G j E with w336925
  have close : dist w660904 (w430135 (w938979 s.v066965 s.lam) B (w831599 (v908891 B.X B.Y) u)) ≤ 6 * (s.lam * κ) :=
    (w911168 hp (hi.2.1.v908891 hi.1) uXY.1 (fun v => w005887
      (w979112 ((w866599 (w250976.1 (sz.w287994 B _)).1.1).mono (w221785 _)) _)
      (w979112 ((hG.eqv.v062926 hE).mono hD) _)) (fun v => w138632 B (w348128 _ _) _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => by
        have := w305471 _ (sz.w753670 B hat (w074350 v))
        rwa [← _root_.dist_smul (B.g (w074350 v)), w497732, smul_comm (B.g _), smul_comm (B.g _),
          w700113 _ w275999.1, hG.eqv _ _ (hE.w205776 _), w857777, dist_comm] at this).trans_eq (by simp; ring))
  have u₆ : w369767 (w248530 B 6) := (w250976.1 (sz.w287994 B 6)).1
  have e₁ := w621449 u₆ (w348128 _ w660904)
  have e₂ := w621449 u₆ (w348128 (w248530 B 6) (w430135 (w938979 s.v066965 s.lam) B (w831599 (v908891 B.X B.Y) u)))
  refine ((w368692 ok hp hj B sz hE hi.symm w336925 (pE.trans p₀) ((w188791 _ _).trans
    (add_le_add hπ close))).w305471 e₂.1 u₆ (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [e₁.2, e₂.2]
  exact (w207485 _ _ _).trans close

end w849039
end w357961.w534253.w357961.w080701
