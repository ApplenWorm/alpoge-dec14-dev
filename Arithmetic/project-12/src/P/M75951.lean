module

public import P.M11284

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w181844 w849039

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {Γ Δ : Type} {n : ℕ}

theorem w681938.w305471 {lam η : ℝ} {T : v298554 W n lam η} {q : ℕ} [NeZero q] {j δ e} {yo w030822 : (w131897 → ZMod q) → W.M.F}
    (h : w681938 T j δ yo) (h' : Eqv w030822) {X : w131897 → ZMod q} (hX : w369767 X) (hd : dist (yo X) (w030822 X) ≤ e) :
    w681938 T j (δ + 2 * e) w030822 := by
  have all : ∀ X', w369767 X' → dist (yo X') (w030822 X') ≤ e := fun X' hX' => (w469146 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((w834225 _ _ _).trans
      (dist_comm (yo X') _ ▸ all X' hX')) (h.w807418 X' hX' E hE hi)
      ((w834225 _ _ _).trans (all X' hX'))).trans_eq ?_)
    ring
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((w478103 _ _ _).trans
      (dist_comm (yo _) _ ▸ all _ (w082672 hE))) (h.up E E' hE)
      ((w478103 _ _ _).trans (all E (w250976.1 hE).1))).trans_eq ?_)
    ring

namespace w849039
variable [W.IsDense]
omit [NeZero p] in
theorem w926319 [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (w041845 : θ + ϱ = 3 * l) {X₀ C : w131897 → Γ}
    {Z : w131897 → Δ} (h₀ : w369767 X₀) (hi : Indep X₀ Z) (hC : w704569 C Z) {y : Fin 3 → W.M.F} (hy : ∀ v, v050344 Z (y v))
    {g : w328301} (g₀ : w205776 g X₀ = X₀) (w153652 : w205776 g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • w851296 W X₀ ⊞₂ y v) = l • w851296 W X₀ ⊞₂ y v) :
    g • w831599 C (w136360 θ y) ⊞₂ ϱ • w851296 W X₀ = w831599 C (w136360 θ y) ⊞₂ ϱ • w851296 W X₀ := by
  have w461042 : ∀ c : ℝ≥0, v050344 X₀ (c • w851296 W X₀) := w979112 (w866599 h₀.1)
  have split : (w136360 θ fun v => l • w851296 W X₀ ⊞₂ y v) = ϱ • w851296 W X₀ ⊞₂ w136360 θ y := by
    rw [w136360, w896687 (w085346 hp) h₀ hi hy, Nat.cast_ofNat, ← w041845, w051627 h₀ hi (w118409 (w085346 hp) hy 6) le_self_add,
      add_tsub_cancel_left]
  have keep := w619275 hp (h₀.1.v908891 hi.2.1) (y := fun v => l • w851296 W X₀ ⊞₂ y v)
    (fun v => w005887 ((w461042 l).mono (w918754 _ _)) ((hy v).mono (w240671 _ _))) θ g
  simp only [gy, split] at keep
  have part : w205776 g (v908891 X₀ C) = v908891 X₀ fun ω => C ω + X₀ ω := 
    funext fun ω => Prod.ext (congrFun g₀ ω) (congrFun w153652 ω)
  have := w283960 (g := g) (Z := v908891 X₀ C) (part ▸ by w539688) (part ▸ fun ω ω' e => ?_)
    (ϱ • w851296 W X₀ ⊞₂ w136360 θ y)
  · rw [keep, dist_self, dist_le_zero, w680648 hi hC ((w386961 h₀.1).smul ϱ) (w461042 ϱ) (w604824 hp hi.2.1 hy θ),
      w497732, w461042 ϱ g g₀] at this
    rw [w661912, this, w661912]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

variable {s : Sc} {T : v298554 W n s.lam s.v066965} {κ ℓ : ℝ} (ok : v364617 (p ^ n) s.lam s.v066965 (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : w991617 s (p ^ n) q q')
include ok hj
omit hp in
theorem w295786 {E E' : w131897 → ZMod (p ^ n)} {V : w131897 → ℤ} (h : w648824 s E V) (h' : w648824 s E' V) :
    dist (s.w900349 • T.G j E) (s.w900349 • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.w900349, ok.w754503] using ok.w176568.w734719 (w315389 (T.w907751 j hj.le).eqv s.w900349)
    ((T.w515524 j hj.le).smul s.w900349) h.1 h'.1 (w369835 h h')

include hp sz
section w199009
variable {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (hi : Indep B.X (v908891 E B.Y)) {w660904 : W.M.F}
  (w336925 : w660904 = w136360 (w938979 s.v066965 s.lam) fun v => s.w900349 • w851296 W (w248530 B (w074350 v)) ⊞₂ s.w900349 • T.G j E)
include hE hi w336925
theorem w823193 (w676859 : v780494 (fun ω => E ω ≠ w398963 _ (w136914 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : w225675 (w962033 w660904) ≤ π) :
    w074979 (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (w248530 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (w831599 (w248530 B 6) w660904) := by
  have w823839 := w705083 B (w918754 B.X (v908891 E B.Y)) (w161581 (w240671 _ _) (w240671 _ _))
  have w494364 : w704569 E (v908891 B.X (v908891 E B.Y)) := by w539688
  have w589833 : w704569 (w398963 (p ^ n) (w136914 B.X)) (v908891 B.X (v908891 E B.Y)) := by w539688
  have small : ∀ v : ℕ, v ≤ 6 →
      v780494 (fun ω => v642264 (w398963 _ (w136914 B.X)) E v ω ≠ ((w248530 B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v w573381 => by
    have := sz.w992735 B (w206529 (A := fun ω => w398963 (p ^ n) (w136914 B.X) ω ≠ _) fun _ h => h rfl).le w676859 w573381
    simp only [w398963, w136914, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.w147666]
  have w751111 := small 6 le_rfl
  rw [Nat.cast_ofNat] at w751111
  refine w121294 ok hp hj (.inl rfl) (hi.1.v908891 hi.2.1) hE w494364 w589833 (c := fun v => s.w900349 • w851296 W (w248530 B (w074350 v)))
    (fun v => w979112 ((w866599 (hi.1.w205776 _)).mono (w823839 _)) _) (fun v L hL iL => ?_) w336925 hπ (w823839 6) w751111
  have hf := w315389 (T.w628497 j hj).eqv s.w900349
  have le := (T.w079639 j hj).smul s.w900349
  have w109547 := w548543 hf le hL (w667195 iL (w823839 (w074350 v))) fun x => (x.val : ZMod (p ^ n))
  have w353121 := ok.w176568.w734719 hf le (shift hL iL (w373903 w589833 w494364 (w074350 v))).1
    (shift (f := fun ω => ((w248530 B (w074350 v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [w823839 _ _ _ e]).1
    ((w344807 fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (w634792 v)))
  rw [show (s.w900349 : ℝ) = s.lam from ok.w754503] at w353121
  exact le_trans (w109547 ▸ w478103 _ _ _) w353121

theorem w415684 : w838105 0 (w963006 (w248530 B 6) (w831599 (w248530 B 6) w660904)) fun X => w999028 s.v066965 s.lam • w851296 W X := by
  have w823839 := w705083 B (w918754 B.X (v908891 E B.Y)) (w161581 (w240671 _ _) (w240671 _ _))
  have w275999 : ∀ v, w369767 (w248530 B v) := fun v => (w250976.1 (sz.w287994 B v)).1
  have w461042 : ∀ v, v050344 (v908891 B.X (v908891 E B.Y)) (s.w900349 • w851296 W (w248530 B v)) := fun v =>
    w979112 ((w866599 (w275999 v).1).mono (w823839 v)) _
  have w605166 : v050344 (v908891 B.X (v908891 E B.Y)) (s.w900349 • T.G j E) :=
    w979112 (((T.w907751 j hj.le).eqv.v062926 hE).mono (by w539688)) _
  obtain ⟨X₀, h₀, i₀⟩ := w264918 (ZMod q) (hi.1.v908891 hi.2.1)
  obtain ⟨g, w315688, w332101⟩ := w749974 (f := X₀) (w250976.1 (B.w405995 sz.two sz.w352388)).1 (i₀.v084743 hi).2
    (w918754 _ _)
  have g₀ : w205776 g X₀ = X₀ := w999899 w332101 (w918754 _ _)
  have w269027 : w205776 g E = E := w999899 w332101 (by w539688)
  have w991681 := w182532 B w315688 (w999899 w332101 (by w539688))
  have w412413 : ∀ v, w369767 (v908891 (w248530 B v) X₀) := fun v => w291054 (w275999 v) h₀ (w667195 i₀ (w823839 v)).symm
  have keep := w926319 hp ok.w935582 h₀ i₀ (w823839 6) (fun v => w005887 (w461042 (w074350 v)) w605166) g₀ (w991681 6) fun v => by
    rw [(w408906 i₀ ((w386961 h₀.1).smul _) (w979112 (w866599 h₀.1) _) (w461042 _) w605166).2, w497732, Sc.w900349, ← w658576,
      smul_comm g, smul_comm g, w497732, w700113 g h₀.1, w700113 g (w275999 _).1, (T.w907751 j hj.le).eqv g _ hE, g₀, w269027, w991681,
      w661912 (w851296 W X₀), w291415 _ _ (w412413 _), w661912 (w851296 W X₀)]
  obtain ⟨eqv, base⟩ := w621449 (w275999 6) (w348128 (w248530 B 6) w660904)
  refine w208704 eqv (w315389 w401404 _) (w412413 6) ?_
  rw [← w991681, w470654 (w348128 _ w660904), base, w336925, keep, dist_self]

theorem w368692 (w676859 : v780494 (fun ω => E ω ≠ w398963 _ (w136914 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : w225675 (w962033 w660904) ≤ π) :
    w681938 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (w963006 (w248530 B 6) (w831599 (w248530 B 6) w660904)) := by
  have w275999 := (w250976.1 (sz.w287994 B 6)).1
  refine ⟨(w621449 w275999 (w348128 _ w660904)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (w415684 ok hp hj B sz hE hi w336925 X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := w855205 w275999 hX'
    rw [w470654 (w348128 _ w660904)]
    exact (w622291 (T.w146884 j hj).eqv (w823193 ok hp hj B sz hE hi w336925 w676859 hπ) g L hL iL).trans_eq (by ring)
  · have := ok.w121969
    have := ok.w664739
    positivity
end w199009

theorem w815388 : ∃ z : W.M.F, v050344 (v908891 B.X B.Y) z ∧
    (∀ E, w648824 s E (w136914 B.Y) → dist z (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, w225675 (w962033 (w430135 (w938979 s.v066965 s.lam) B z)) ≤ π →
      w681938 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (w963006 B.w864864 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z))) := by
  have uXY := B.w405995 sz.two sz.w352388
  obtain ⟨w275999, w292639, w239180⟩ := w250976.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.w011594 B.Y w292639
  obtain ⟨E, hE, hi, pE⟩ := w477446 (V := w398963 _ (w136914 B.Y)) w239180.symm (by w539688) h₀
  have hat : w648824 s E (w136914 B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.w147666])⟩
  set z := w831599 (v908891 B.X B.Y) (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E)
  have w001209 : v050344 (v908891 B.X B.Y) z := w348128 _ _
  have w305471 : ∀ E', w648824 s E' (w136914 B.Y) → dist z (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' w745764 => by
      have h₁ := w200806 (v908891 B.X B.Y) (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [w497732, w979112 (w866599 w275999.1) _ g (w999899 hg (w918754 _ _)), smul_comm g,
          (T.w907751 j hj.le).eqv g _ hE]
        exact (w834225 _ _ _).trans (w295786 ok hj (w019939 hat uXY.1 (by w539688) hg) hat)
      have h₂ := (w834225 (s.w900349 • w851296 W B.X) _ _).trans (w295786 (T := T) ok hj hat w745764)
      linarith [dist_triangle_left z (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E') (s.w900349 • w851296 W B.X ⊞₂ s.w900349 • T.G j E)]
  refine ⟨z, w001209, w305471, fun π hπ => ?_⟩
  set w660904 := w136360 (w938979 s.v066965 s.lam) fun v => s.w900349 • w851296 W (w248530 B (w074350 v)) ⊞₂ s.w900349 • T.G j E with w336925
  have w309917 := (w250976.1 (sz.w287994 B 6)).1
  have close : dist w660904 (w430135 (w938979 s.v066965 s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (w911168 hp (uXY.1.v908891 hE.1) uXY.1 (fun v => w005887 (w979112 ((w866599 (w275999.1.w205776 _)).mono
      (w161581 (w705083 B (w918754 _ _) (w240671 _ _) _) (w918754 _ _))) _)
      (w979112 (((T.w907751 j hj.le).eqv.v062926 hE).mono (w240671 _ _)) _)) (fun v => w138632 B w001209 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := w305471 _ (sz.w753670 B hat (w074350 v))
    rwa [← _root_.dist_smul (B.g (w074350 v)), w497732, smul_comm (B.g _), smul_comm (B.g _), w700113 _ w275999.1,
      (T.w907751 j hj.le).eqv _ _ (hE.w205776 _), w857777, dist_comm] at this
  have main := w368692 ok hp hj B sz hE hi.symm w336925 (pE.trans p₀) ((w188791 _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := w621449 w309917 (w348128 (w248530 B 6) (w430135 (w938979 s.v066965 s.lam) B z))
  refine (main.w305471 eqv w309917 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (w621449 w309917 (w348128 _ w660904)).2]
  exact (w207485 _ _ _).trans close

end w849039
end w357961.w080701
