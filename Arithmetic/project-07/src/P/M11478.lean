import P.M74285
import P.M49388
import P.M48617
import P.M52542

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
private theorem w372104 {j : ℕ} (x y : w583508 W (j + 1)) (A₁ A₂ : w131897 → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    w501155 x y A₁ A₂ (w502244.v272779 p s) = x (v642264 A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [w501155, w502244.v272779, Int.cast_natCast]
  have hl : v642264 A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [v642264]
  simp only [w339665, w734374, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem w115411 {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def w351979 (L : w057328 D η l) (j : ℕ) (A₁ A₂ : w131897 → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • w419586 (L.G j) (v642264 A₁ A₂ (w074350 v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : w080701.w478944 p η l) (L : w057328 D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (w938979 η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : w131897 → ZMod (p ^ (j + 1)))
    (Z : w131897 → Δ) (c : Fin 3 → W.M.F) (hE : w369767 (v908891 A₁ A₂)) (hi : Indep (v908891 A₁ A₂) Z) (hc : ∀ v, v050344 Z (c v)) :
    dist (w136360 (w938979 η l) fun v => w351979 L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (v642264 A₁ A₂ 6) ⊞₂ w999028 η l • (L.G j).up (j + 1) A₂) ⊞₂ w136360 (w938979 η l) c) ^ 2 ≤
        20 * l * t * w225675 (w962033 (w136360 (w938979 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.w079641]
  obtain ⟨S, hS, hA, hx⟩ := w551233.w676691 h hG hG' (x := w419586 (L.G j)) (Or.inl rfl)
  obtain ⟨w252960, w866324⟩ := w551233.w726644 h hG hq hS hA hx hE
  set x := w351979 L j A₁ A₂ with w099048
  set X := w501155 (fun E => l.toNNReal • w419586 (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, w074350 v < p := fun v => by fin_cases v <;> simp [w074350] <;> omega
  have w269368 : ∀ v : Fin 3, X (w502244.v272779 p (w074350 v)) = x v := fun v => by
    exact w372104 (fun E => l.toNNReal • w419586 (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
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
    rw [hx₁, hc₁, ← box, w502244.w024930 (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [w269368, ext]),
      w502244.w161903, w042391]
  set u₁ := w512847 p (fun v => (w074350 v : ℤ)) x 6
  set w188269 := w512847 p (fun v => (w074350 v : ℤ)) c 6
  have w823843 := (w250976.1 hE).2.1
  have w605166 : v050344 A₂ ((L.G j).up (j + 1) A₂) := (O.w823148 h hG).w228972.eqv.v062926 w823843
  have fx : ∀ v, v050344 (v908891 A₁ A₂) (x v) := fun v => w849039.w005887
    (w849039.w979112 (((O.v752160 h hG).w228972.eqv.v062926 (w250976.1 (w926828 hE _)).1).mono
      (w373903 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (w849039.w979112 (w605166.mono fun _ _ e => congrArg Prod.snd e) _)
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
  have w824006 : ∀ {y : w583508 W (j + 1)}, w762319 y → Le y (w851296 W) → ∀ E, w369767 E → w225675 (y E) ≤ t := fun hy hle E w745764 =>
    (w823887 hy hle w745764).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt w463900).trans (Real.sqrt_sq ht).le)
  have w733626 : ∀ v, w225675 (x v) ≤ 2 * l * t := fun v => by
    refine (w849039.w342624 _ _).trans ?_
    rw [w889675, w889675, Real.coe_toNNReal _ hl]
    have a := w824006 (O.v752160 h hG).w228972 (by simpa using (O.v752160 h hG).le) _ (w250976.1 (w926828 hE (w074350 v))).1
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
  refine ⟨⟨⟨(O.v752160 h hG).w228972, hG.w228972, hq.w228972⟩, ⟨by simpa using (O.v752160 h hG).le, w224931.w963061 L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, w485326⟩
  have e := w224931.split h L hN.w023496 hj hN.w536605.1 (by linarith [hN.w536605.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [w224931.w351979, hl] using e

end w439130.E.w999802
