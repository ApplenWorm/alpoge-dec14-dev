import P.M74285
import P.M49388
import P.M48617
import P.M52542

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w224931
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} {η l : ℝ}

omit [W.IsDense] in
theorem w963061 (L : w057328 D η l) (j : ℕ) : Le (L.G j) (w851296 W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem w050165 (h : w080701.w478944 p η l) (L : w057328 D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    w762319 (v551651 W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (v551651 W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.w439396 h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := w551233.w676691 h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.w228972, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ w247121 η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : v034202 η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.v596775 μ).2.1 e))
    simp [this]

omit [NeZero p] [W.IsDense] in
private theorem w372104 {j : ℕ} (x y : w583508 W (j + 1)) (A₁ A₂ : w131897 → ZMod (p ^ (j + 1))) {s : ℕ}
    (hs : s < p) :
    w501155 x y A₁ A₂ (w502244.v272779 p s) = x (v642264 A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [w501155, w502244.v272779, Int.cast_natCast]
  have hl : v642264 A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by
    simp [v642264]
  simp only [w339665, w734374, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem w115411 {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def w351979 (L : w057328 D η l) (j : ℕ) (A₁ A₂ : w131897 → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • w419586 (L.G j) (v642264 A₁ A₂ (w074350 v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : w080701.w478944 p η l) (L : w057328 D η l) {j n : ℕ} (hp : 7 ≤ p)
    (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (w938979 η l : ℝ) ≤ 2 * l) {Δ : Type}
    (A₁ A₂ : w131897 → ZMod (p ^ (j + 1)))
    (Z : w131897 → Δ) (c : Fin 3 → W.M.F) (hE : w369767 (v908891 A₁ A₂)) (hi : Indep (v908891 A₁ A₂) Z)
    (hc : ∀ v, v050344 Z (c v)) :
    dist (w136360 (w938979 η l) fun v => w351979 L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η l • (L.G j).up (j + 1) A₂) ⊞₂ w136360 (w938979 η l) c) ^ 2 ≤
        20 * l * t * w225675 (w962033 (w136360 (w938979 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.w079641]
  obtain ⟨S, hS, hA, hx⟩ := w551233.w676691 h hG hG' (x := w419586 (L.G j)) (Or.inl rfl)
  obtain ⟨w252960, w866324⟩ := w551233.w726644 h hG hq hS hA hx hE
  set x := w351979 L j A₁ A₂ with w099048
  set X := w501155 (fun E => l.toNNReal • w419586 (L.G j) E)
      (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, w074350 v < p := fun v => by fin_cases v <;> simp [w074350] <;> omega
  have w269368 : ∀ v : Fin 3, X (w502244.v272779 p (w074350 v)) = x v := fun v => by
    exact w372104 (fun E => l.toNNReal • w419586 (L.G j) E)
        (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => w502244.v272779 p (w074350 v)) c fun _ => 0
  have ext : ∀ v, c' (w502244.v272779 p (w074350 v)) = c v :=
    (w502244.w224038 (w502244.w595728 hp)).extend_apply c _
  have w042391 : w502244.v272779 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [w502244.v272779]
  have hx₁ : w512847 p (fun v => (w074350 v : ℤ)) x 6 = v812354 p (w070878 p) X (6 : ZMod p) := by
    rw [w502244.w024930 w269368, w502244.w161903, w042391]
  have hc₁ : w512847 p (fun v => (w074350 v : ℤ)) c 6 = v812354 p (w070878 p) c' (6 : ZMod p) := by
    rw [w502244.w024930 ext, w502244.w161903, w042391]
  have hy : ∀ v ∈ w070878 p, v050344 Z (c' v) := fun v w573381 => by
    rw [← w502244.w161903] at w573381
    obtain ⟨i, rfl⟩ : ∃ i, w502244.v272779 p (w074350 i) = v := by simpa [w502244.v259673] using w573381
    exact (ext i).symm ▸ hc i
  have box := hx.w487303 h hG hE (w070878 p) hi c' hy (6 : ZMod p)
  have hsum : w512847 p (fun v => (w074350 v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      w512847 p (fun v => (w074350 v : ℤ)) x 6 ⊞₂ w512847 p (fun v => (w074350 v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, w502244.w024930 (w := fun s => X s ⊞₂ c' s)
        (fun v => by simp only [w269368, ext]),
      w502244.w161903, w042391]
  set u₁ := w512847 p (fun v => (w074350 v : ℤ)) x 6
  set w188269 := w512847 p (fun v => (w074350 v : ℤ)) c 6
  have w823843 := (w250976.1 hE).2.1
  have w605166 : v050344 A₂ ((L.G j).up (j + 1) A₂) := (O.w823148 h hG).w228972.eqv.v062926 w823843
  have fx : ∀ v, v050344 (v908891 A₁ A₂) (x v) := fun v => w849039.w005887
    (w849039.w979112 (((O.v752160 h hG).w228972.eqv.v062926 (w250976.1 (w926828 hE _)).1).mono
      (w373903 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _)
          (w849039.w979112 (w605166.mono fun _ _ e => congrArg Prod.snd e) _)
  have w705803 : v036057 W (w938979 η l) u₁ = L.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine w866324.trans ?_
    have e := w372104 (L.q j) (fun E => w452652 η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← w042391]
    exact e
  obtain ⟨w977210, -, iL⟩ := w250976.1 (w926828 hE 6)
  have w664063 : w521195 u₁ := by rw [hx₁]; exact w252960
  have w470812 : w521195 (v036057 W (w938979 η l) u₁) := by
    rw [w705803]
    exact (w025576 iL (hq.w228972.w252960 _ w977210) (hq.w228972.eqv.v062926 w977210) (w849039.w979112 w605166 _)).2
      (((O.w823148 h hG).w228972.w252960 _ w823843).smul _)
  have key := w610286 hE hi (w118409 (w085346 hp) fx 6) (w118409 (w085346 hp) hc 6) (w938979 η l) w664063 w470812
  rw [w705803] at key
  have w463900 := w115411 (by omega) hj hn
  have w824006 : ∀ {y : w583508 W (j + 1)}, w762319 y → Le y (w851296 W) → ∀ E, w369767 E → w225675 (y E) ≤ t :=
      fun hy hle E w745764 =>
    (w823887 hy hle w745764).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt w463900).trans (Real.sqrt_sq ht).le)
  have w733626 : ∀ v, w225675 (x v) ≤ 2 * l * t := fun v => by
    refine (w849039.w342624 _ _).trans ?_
    rw [w889675, w889675, Real.coe_toNNReal _ hl]
    have a := w824006 (O.v752160 h hG).w228972 (by simpa using (O.v752160 h hG).le) _
        (w250976.1 (w926828 hE (w074350 v))).1
    have b := w824006 (O.w823148 h hG).w228972 (by simpa using (O.w823148 h hG).le) _ w823843
    nlinarith
  have hu₁ : w225675 u₁ ≤ 6 * l * t := (w100240 p (w085346 hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [w733626 0, w733626 1, w733626 2])
  have hH : √(H (v908891 A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have w461440 : (w938979 η l : ℝ) * √(H (v908891 A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (v036057 W (w938979 η l) (w512847 p (fun v => (w074350 v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (w603083 _))
  nlinarith [mul_nonneg hl ht]

end w224931
theorem w300958 : w224931 := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, w485326⟩ := w224931.w050165 h L j hρ
  rw [hl] at nm w485326
  refine ⟨⟨⟨(O.v752160 h hG).w228972, hG.w228972, hq.w228972⟩,
      ⟨by simpa using (O.v752160 h hG).le, w224931.w963061 L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, w485326⟩
  have e := w224931.split h L hN.w023496 hj hN.w536605.1 (by linarith [hN.w536605.2.1])
      (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [w224931.w351979, hl] using e

end w439130.E.w999802

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w227708

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem w724594 {y : w583508 W (j + 1)} {y' : w583508 W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E E₂)) (v : Fin 3) :
    v050344 (v908891 E E₂) (y (v642264 E E₂ ((w074350 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  w005887 ((hy.v062926 (w250976.1 (w926828 hE _)).1).mono
      (w373903 (w063112.w918754 _ _) (w063112.w240671 _ _) _))
    (((hy'.comp (w884073 (Nat.le_succ j))).v062926 (w250976.1 hE).2.1).mono
      (w063112.w240671 _ _))

theorem w071579 (hp : 7 ≤ p) (θ : ℝ≥0) {y : w583508 W (j + 1)} {y' : w583508 W j} (hy : Eqv y)
    (hy' : Eqv y')
    {E E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E E₂)) (g : w328301) :
    g • w480704 θ y y' E E₂ = w480704 θ y y' (w205776 g E) (w205776 g E₂) := by
  unfold w480704
  rw [w619275 hp hE.1 (w724594 hy hy' hE) θ g]
  congr 1
  funext v
  rw [w497732, hy g _ (w250976.1 (w926828 hE _)).1, w705439,
    (hy'.comp (w884073 (Nat.le_succ j))) g _ (w250976.1 hE).2.1]

end w227708

open w227708 in
theorem w277482 : w227708 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := w264918 (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : w131897 => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : w131897 → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : w131897 → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : w369767 (v908891 A₁ A₂) := hA
  have u₁ := (w250976.1 hA).1
  obtain ⟨eqv, -⟩ := w621449 u₁ (w348128 A₁ (w480704 θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : w205776 g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : w205776 g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, w470654 (w348128 _ _), w622988, w071579 hp θ hy hy' hA, g₂]

end w439130.E.w999802

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w135819

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

theorem w821104 {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : w626514 p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : w131897 → ZMod Q} (hA : w369767 A) (hB : w369767 B)
    (hAB : v780494 (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • w851296 W A) (l • w851296 W B) ≤ 1 := by
  have w513829 : 16 ≤ J := by nlinarith [hN.w536605.2.1, hN.w536605.2.2]
  have w846345 : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w513829 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have w551961 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := w963759 (x := fun E : w131897 → ZMod Q => l • w851296 W E) (w315389 w401404 l)
      (v171196.1 (w291415.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.w176568, mul_le_mul_of_nonneg_left hs hl]

end w135819

open w135819 in
theorem w069233 (w400991 : w544833) : w135819 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V w616812 hV E w087680 hat
  obtain ⟨g, w769639, w769206⟩ := w400991 w616812 w087680.1
  have w143549 : w369767 (w205776 g E) := w087680.w205776 g
  have w740315 : v780494 (fun ω => w205776 g E ω ≠ w398963 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ w398963 (p ^ j) V ω := (w087680.1.v908891 w616812.1).w966344 (by w539688)
    rw [← w769639]
    exact (w428642 g loc).trans_le hat
  have red : dist (w936722 Z x a l V) (Y E) = dist (w936722 Z x a l V) (Y (w205776 g E)) := by
    have w524152 : g • w936722 Z x a l V = w936722 Z x a l V := w348128 V _ g w769639
    rw [← hY.1 g E w087680, ← _root_.dist_smul g, w524152]
  rw [red, hY.2 _ w143549 (w181844.w838602 w769206 (w181844.w918754 _ _))]
  clear red hat
  generalize w205776 g E = E' at w143549 w740315 w769206
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 =
      (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = w398963 _ V ω → S (v908891 E' V ω) = V ω - w136914 E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, w800729⟩, ha⟩ := hP (v908891 E' V) S w769206 fun ω => by
    have hm := hS.size.1
    have w573381 := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = w398963 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [w136914]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - w136914 E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, w181844.w009770, e, w398963, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (v908891 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith
                  [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have w745764 : w205776 h E' = E' := w999899 hT (w181844.w918754 _ _)
  have iX : Indep (x ∘ Z) (v908891 E' V) := w181844.w838602 w769206.symm fun _ _ e => congrArg x e
  obtain ⟨w871664, -⟩ := w181844.w447101 (V := w136914 E') hS.w405995 iX (by w539688)
  obtain ⟨w918499, -⟩ := w181844.w447101 (V := V) hS.w405995 iX (by w539688)
  have w399197 : w205776 h (v156606 (x ∘ Z) (w136914 E')) = v156606 (w205776 h (x ∘ Z)) (w136914 E') := by
    conv_rhs => rw [← w745764]
    rfl
  have w278090 : v780494 (fun ω => v156606 (w205776 h (x ∘ Z)) (w136914 E') ω ≠ v156606 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have w513829 : 1 ≤ J := by nlinarith [hN.w536605.2.1, hN.w536605.2.2]
    have w954857 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ w513829)
        (by norm_num)
    refine (w181844.w268309 w800729 w740315 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [v156606] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E')))) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) V)) ≤
      d + 1 := by
    rw [w497732, smul_comm h l, w401404 h _ w871664, w399197]
    exact (w933315 _ _ _ _).trans (add_le_add ha
      (w821104 hN hS.size.2.2 (w399197 ▸ w871664.w205776 h) w918499 w278090))
  have f₁ : v050344 (v908891 Z E') (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E'))) :=
    w005887 (hS.fix.mono (w181844.w918754 _ _))
        (w979112 ((w401404.v062926 w871664).mono (by w539688)) l)
  have f₂ : v050344 (v908891 Z V) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) V)) :=
    w005887 (hS.fix.mono (w181844.w918754 _ _))
        (w979112 ((w401404.v062926 w918499).mono (by w539688)) l)
  have p₁ := w507686 w769206.symm (w181844.w918754 _ _) f₁
  rw [w542026 (w181844.w894535 E') (by w539688)] at p₁
  have p₂ := w507686 w769206.symm (w181844.w240671 _ _) f₂
  have p₃ := w622988 h (v908891 E' V) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E')))
  rw [hT, w348128 _ _ h hT] at p₃
  unfold w936722
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (w207485 _ _ _).trans hu

end w439130.E.w999802

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w357961.w080701.w181844 w903466

namespace w069902

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {Q : ℕ} [NeZero Q]
  {Δ Γ Θ : Type}

omit [NeZero p] in
theorem w855978 {D : w131897 → Γ} {T : w131897 → Θ} {V : w131897 → Δ} (h : Indep D T) (hV : w704569 V T) {a : W.M.F}
    (ha : w080701.v050344 T a) (l : ℝ≥0) : l • w851296 W D ⊞₂ (a ⊞₂ l • w851296 W V) =
        a ⊞₂ l • w851296 W (v908891 D V) := by
  have w354734 := (w386961 (W := W) h.1).smul l
  have w900527 : w080701.v050344 D (l • w851296 W D) := w979112 (w866599 h.1) l
  have w249025 : w080701.v050344 T (l • w851296 W V) := (w979112 (w866599 (h.2.1.w966344 hV)) l).mono hV
  rw [(w878789 (w667195 h hV)).1, w658576, w661912 a, (w408906 h w354734 w900527 w249025 ha).2]
  exact w661912 _ _

omit [NeZero Q] in
theorem w873614 {j : ℕ} {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : w583508 W j}
    (hY : w462865 Z x a l Y) (ha : w080701.v050344 Z a) {D E : w131897 → ZMod (p ^ j)}
    (hu : w369767 (v908891 D E))
    (hi : Indep (v908891 D E) Z) :
    l • w851296 W D ⊞₂ Y E = w831599 (v908891 D E) (a ⊞₂ l • w851296 W (v908891 D (v156606 (x ∘ Z) (w136914 E)))) := by
  obtain ⟨-, w087680, w019238⟩ := w250976.1 hu
  have w951392 : Indep D (v908891 Z E) := w667195 (w426155 w019238 hi)
      (w810160 (w240671 _ _) (w918754 _ _))
  have w249025 : w704569 (v156606 (x ∘ Z) (w136914 E)) (v908891 Z E) := by w539688
  have w338389 : w080701.v050344 (v908891 Z E) (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E))) :=
    w005887 (ha.mono (w918754 _ _)) (w979112 (w866599 ((w951392.2.1).w966344 w249025)) l |>.mono w249025)
  rw [hY.2 E w087680 (w838602 hi (w240671 _ _)), w936722, w542026 (by w539688) (w894535 E),
    ← w680648 w951392 (w240671 _ _) ((w386961 (W := W) w951392.1).smul l)
        (w979112 (w866599 w951392.1) l) w338389,
    w855978 w951392 w249025 (ha.mono (w918754 _ _))]

theorem w340956 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : w626514 p n l θ R t J) (hj : j ≤ n)
    (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
          (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.w536605
  have w513829 : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have w416359 : 0 < J⁻¹ ^ 3 := by positivity
  have w565506 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) w513829
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨w416359.le, by linarith⟩ ⟨by linarith, w565506⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.w176568
  have w702372 : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root w702372]⟩

end w069902

open w069902 in
theorem w866538 : w069902 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, w087680, w680519⟩ := w264918 (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, w951392⟩ := w264918 (ZMod (p ^ j)) (w087680.1.v908891 hs.loc)
  have w019238 : Indep D E := w667195 w951392 (w918754 _ _)
  have w769206 : Indep (v908891 D E) Z := (w257808 w951392 w680519).symm
  set E' : w131897 → ZMod (p ^ j) := fun ω => E ω + D ω with w745764
  have w767909 : w704569 E' (v908891 D E) := by rw [w745764]; w539688
  obtain ⟨w143549, w783980⟩ := shift w087680 w019238.symm (w656511 D)
  have part : w704569 (v908891 D E) (v908891 D E') := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq, w745764] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have w400212 : Indep (v908891 D E') Z := w838602 w769206 (w810160 (w918754 _ _) w767909)
  refine w208704 hY.1 (w315389 w401404 l) (w291054 w087680 uD w019238.symm) ?_
  rw [w661912 (Y _), w661912 (Y E), w873614 hY hs.fix (w291054 uD w143549 w783980.symm) w400212,
    w873614 hY hs.fix (w291054 uD w087680 w019238) w769206, w542026 (w810160 (w918754 _ _) w767909) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ :=
      fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (v908891 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (v908891 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ :=
          ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, v908891]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, v908891]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨w674759, w315688⟩, ga⟩ := hP (v908891 D E) S w769206 size
  have w988487 : w205776 g D = D := w999899 w674759 (w918754 _ _)
  have w495287 : w205776 g E' = E' := w999899 w674759 w767909
  set V := v908891 D (v156606 (x ∘ Z) (w136914 E')) with hV
  have w249025 : w704569 V (v908891 Z (v908891 D E)) := by rw [hV, w745764]; w539688
  have w224538 : Loc V := (hs.loc.v908891 w769206.1).w966344 w249025
  rw [← w348128 (v908891 D E) _ g w674759, w622988, w674759]
  refine (w207485 _ _ _).trans ?_
  have w769639 : w205776 g V = v908891 D (v156606 (w205776 g (x ∘ Z)) (w136914 E')) := by
    show v908891 (w205776 g D) (v156606 (w205776 g (x ∘ Z)) (w136914 (w205776 g E'))) = _
    rw [w988487, w495287]
  rw [w497732, smul_comm, w700113 g w224538, w769639]
  refine (w933315 _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (v908891 D E) := w838602 w769206.symm fun ω ω' e => by
    simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := w447101 (V := w136914 E') hs.w405995 iX (by rw [w745764]; w539688)
  obtain ⟨w188269, i₂⟩ := w447101 (V := w136914 E) hs.w405995 iX (by w539688)
  obtain ⟨u₃, i₃⟩ := w447101 (V := w136914 D) w188269 i₂ (by w539688)
  have w371077 : w369767 V := w291054 uD u₁ (w667195 i₁ (w918754 _ _)).symm
  have w115307 := w371077.w205776 g
  rw [w769639] at w115307
  have w406260 := w291054 uD u₃ (w667195 i₃ (w918754 _ _)).symm
  have w118672 : w851296 W (v908891 D (v156606 (x ∘ Z) (w136914 E))) =
      w851296 W (v908891 D (v156606 (v156606 (x ∘ Z) (w136914 E)) (w136914 D))) := by
    refine w715882 (fun ω ω' e => ?_) fun ω ω' e =>
        ?_ <;> simp only [v908891, v156606, w136914, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : v780494 (fun ω => v908891 D (v156606 (w205776 g (x ∘ Z)) (w136914 E')) ω ≠ v908891 D
      (v156606 (v156606 (x ∘ Z) (w136914 E)) (w136914 D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (w344807 fun ω w713276 => ?_).trans w315688
    intro heq
    apply w713276
    simp only [v908891, v156606, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [v156606, hS, w136914, w745764, v908891, Function.comp]
    push_cast
    ring
  obtain ⟨w755921, w353121⟩ := w340956 hN hj hs.size.2.2
  have w305471 := w963759 (w315389 (w401404 (W := W)) l)
      (v171196.1 ((w291415 (W := W)).smul l)) w115307 w406260 hpr w755921
  rw [w118672]
  linarith

end w439130.E.w999802

end

end
