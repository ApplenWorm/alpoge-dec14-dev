import P.M74285
import P.M59184

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]

private theorem w612433 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : w626514 p n l θ R t J) (hj : j ≤ n)
    {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : w225675 (w851296 W E) ≤ t := by
  refine (w823887 w236607 w291415 hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.w536605.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.w536605.1)

private theorem w191481 {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : w626514 p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : w131897 → ZMod (p ^ j) × ZMod Q} (hU : w369767 U) (hU' : w369767 U')
    (hpr : v780494 (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (w851296 W U) (w851296 W U') ≤ 1 := by
  obtain ⟨w023342, h4, htJ⟩ := hN.w536605
  have w513829 : 16 ≤ J := by nlinarith
  have w632629 : 0 < J := by linarith
  have w551961 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) w513829
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have w305471 := w963759 (x := w851296 W) w401404 (w181844.w877657 w291415) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have w536605 : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨w551961, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card w551961])
  have w176568 := hN.w176568
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (w851296 W U) (w851296 W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (w305471.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem w154686 {j : ℕ} {Δ Γ : Type} {q : w583508 W j} (hq : w762319 q) (l : ℝ≥0) {A B : w131897 → ZMod (p ^ j)}
    {K : w131897 → Δ} {V : w131897 → Γ} (hAB : w369767 (v908891 A B)) (hK : Indep (v908891 A B) K) (hV : w704569 V K) {a : W.M.F}
    (ha : v050344 K a) : (q B ⊞₂ l • w851296 W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • w851296 W V) =
      (q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) V) := by
  obtain ⟨w871664, w918499, w773620⟩ := w250976.1 hAB
  obtain ⟨uS, w609057⟩ := w181844.shift w871664 w773620 (w181844.w656511 B)
  have hK' : Indep (v908891 (fun ω => A ω + B ω) B) K := hK.mono (by w539688) (w181844.w656511 K)
  have w224538 : Loc V := hK.2.1.w966344 hV
  rw [w661912 (q B) (l • w851296 W _), w661912 a (l • w851296 W V),
    w867783 w609057 hK' ((w386961 uS.1).smul l) (w979112 (w866599 uS.1) l) (hq.w252960 B w918499) (hq.eqv.v062926 w918499)
      (w979112 ((w866599 w224538).mono hV) l) ha, ← w658576, ← (w878789 (hK'.mono (w181844.w918754 _ _) hV)).1]

theorem w337807 : w863848 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ w516914 hm hH hν
  have w512847 : Loc Z := hS.loc
  obtain ⟨E, w087680, w680519⟩ := w264918 (ZMod (p ^ j)) w512847
  obtain ⟨U, w425992, iU⟩ := w264918 (ZMod (p ^ j) × ZMod (p ^ j)) (w087680.1.v908891 w512847)
  obtain ⟨A, B, rfl⟩ : ∃ A B : w131897 → ZMod (p ^ j), U = v908891 A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨w871664, w918499, w773620⟩ := w250976.1 w425992
  obtain ⟨w259060, w050207⟩ := w181844.shift w871664 w773620 (w181844.w656511 B)
  obtain ⟨w370630, w833858⟩ := iU.v084743 w680519
  have w882957 : Indep (v908891 A B) Z := iU.mono (w181844.w656511 _) (w181844.w240671 E Z)
  obtain ⟨w532672, w768789⟩ := w181844.shift (f := A) w087680 w833858 (by w539688)
  have w972264 : Indep (v908891 A B) (v908891 Z fun ω => E ω + A ω) :=
    (w768789.v084743 w882957).2.mono (w181844.w656511 _) (by w539688)
  have w222113 : Indep (v908891 A B) (v908891 Z E) := iU.mono (w181844.w656511 _) (by w539688)
  have w680867 : Indep (fun ω => E ω + A ω) Z := w768789.mono (w181844.w656511 _) (w181844.w240671 _ _)
  have w238383 : w369767 (v908891 E A) :=
    w250976.2 ⟨w087680, w871664, (iU.mono (w181844.w918754 A B) (w181844.w918754 E Z)).symm⟩
  have w694965 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.w536605.2.1]
  set w351761 := q B ⊞₂ l • w851296 W (fun ω => A ω + B ω)
  have fx : v050344 (v908891 A B) w351761 :=
    w005887 ((hq.eqv.v062926 w918499).mono (w181844.w240671 _ _)) (w979112 ((w866599 w259060.1).mono (by w539688)) l)
  have w733626 : w521195 w351761 :=
    (w025576 w050207.symm (hq.w252960 B w918499) (hq.eqv.v062926 w918499) (w979112 (w866599 w259060.1) l)).2 ((w386961 w259060.1).smul l)
  have hD : w225675 w351761 ≤ 3 * ρ * l * t := by
    have h₁ := w516914 B w918499
    have h₂ := w612433 (W := W) hN hj w259060
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (w342624 _ _).trans ?_
    rw [w889675]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right w694965 (mul_nonneg hl ht)]
  have w470490 : v551651 W l q A = w831599 A w351761 := w295944 hq.eqv l w425992
  have key : ∀ {E' : w131897 → ZMod (p ^ j)}, w369767 E' → Indep E' Z → Indep (v908891 A B) (v908891 Z E') →
      dist (w831599 (v908891 A E') (w351761 ⊞₂ (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E'))))) (v551651 W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have w249025 : w704569 (v156606 (x ∘ Z) (w136914 E')) (v908891 Z E') := by w539688
    have hy : v050344 (v908891 Z E') (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E'))) :=
      w005887 (hS.fix.mono (w181844.w918754 _ _)) (w979112 ((w866599 ((w512847.v908891 u'.1).w966344 w249025)).mono w249025) l)
    have ye : Y E' = w831599 E' (a ⊞₂ l • w851296 W (v156606 (x ∘ Z) (w136914 E'))) := by
      rw [hY.2 E' u' i', w936722, w542026 (fun ω ω' e => by simp [w136914, e]) (w181844.w894535 E')]
    have := w181844.w882685 h' (w181844.w918754 A B) (w181844.w240671 Z E') fx hy w733626 (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← w470490]; exact hm.w252960 A w871664) hD (by rw [← ye]; exact hν E' u')
    rwa [← w470490, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have w898539 : ∀ ω, |(S ((v908891 (v908891 A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := w181844.w413338 (fun ω => A ω + B ω) ω
    have h₂ := w181844.w413338 E ω
    have h₃ := w181844.w413338 (fun ω => E ω + A ω) ω
    have h₄ := w181844.w675263 (fun ω => A ω + B ω) ω
    have h₅ := w181844.w675263 E ω
    have h₆ := w181844.w675263 (fun ω => E ω + A ω) ω
    have e : (S ((v908891 (v908891 A B) E) ω) : ℝ) = w136914 (fun ω => A ω + B ω) ω + w136914 E ω - w136914 (fun ω => E ω + A ω) ω := by
      simp [S, v908891, w136914]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : w398963 (p ^ j) (S ∘ (v908891 (v908891 A B) E)) = B := funext fun ω => by
    simp only [w398963, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨w674759, w315688⟩, w113447⟩ := hH (v908891 (v908891 A B) E) S w370630 w898539 (by rw [hrs]; exact w918499)
  rw [hrs] at w113447
  have w853079 : ∀ {Γ' : Type} {V : w131897 → Γ'}, w704569 V (v908891 (v908891 A B) E) → w205776 g V = V := fun hV => w999899 w674759 hV
  have w129223 : w205776 g A = A := w853079 (by w539688)
  have w889255 : w205776 g B = B := w853079 (by w539688)
  have w269027 : w205776 g E = E := w853079 (by w539688)
  have w984881 : Indep (x ∘ Z) (v908891 (v908891 A B) E) := w370630.symm.mono (fun ω ω' e => by simp [e]) (w181844.w656511 _)
  obtain ⟨u₁, i₁⟩ := w181844.w447101 (V := w136914 fun ω => E ω + A ω) hS.w405995 w984881 (by w539688)
  obtain ⟨u₃, i₃⟩ :=
    w181844.w447101 (V := fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω) hS.w405995 w984881 (by w539688)
  have hC : w704569 (fun ω => A ω + B ω) (v908891 (v908891 A B) E) := by w539688
  have w504388 : w369767 (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω))) :=
    w250976.2 ⟨w259060, u₁, (i₁.mono (w181844.w656511 _) hC).symm⟩
  have w272550 : w369767 (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω)) :=
    w250976.2 ⟨w259060, u₃, (i₃.mono (w181844.w656511 _) hC).symm⟩
  have hg₁ : w205776 g (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω))) =
      v908891 (fun ω => A ω + B ω) (v156606 (w205776 g (x ∘ Z)) (w136914 fun ω => E ω + A ω)) := by
    show v908891 (fun ω => w205776 g A ω + w205776 g B ω) (v156606 (w205776 g (x ∘ Z)) (w136914 fun ω => w205776 g E ω + w205776 g A ω)) = _
    rw [w129223, w889255, w269027]
  have w278090 : (l : ℝ) * dist (w851296 W (w205776 g (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))))
      (w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine w191481 hN hj hS.size.2.2 (w504388.w205776 g) w272550 ?_
    rw [hg₁]
    refine (w181844.w344807 fun ω w713276 e => w713276 (Prod.ext rfl ?_)).trans w315688
    show w205776 g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [v156606, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, v156606 (x ∘ Z) (fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω) ω =
      v156606 (x ∘ Z) (w136914 E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [v156606, S, v908891, w136914]
    push_cast
    ring
  have w772004 : w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω)) =
      w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 E))) := by
    refine w715882 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : v156606 (x ∘ Z) (w136914 E) ω = v156606 (x ∘ Z) (w136914 E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show v156606 (x ∘ Z) (fun ω => S (v908891 (v908891 A B) E ω) + w136914 (fun ω => E ω + A ω) ω) ω =
          v156606 (x ∘ Z) (fun ω => S (v908891 (v908891 A B) E ω) + w136914 (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : v156606 (x ∘ Z) (fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω) ω =
          v156606 (x ∘ Z) (fun ω => S ((v908891 (v908891 A B) E) ω) + w136914 (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have w942977 : g • ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • w851296 W (w205776 g (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))) := by
    rw [w497732, w497732, (hq.eqv.v062926 w918499) g w889255, smul_comm, w700113 g w504388.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 E)))) ≤ d + 1 := by
    rw [w942977, ← w772004]
    refine (w933315 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [w661912 (q B), w661912 (q B)]
      exact w113447
    · rw [w903466.v039638]
      exact w278090
  have k₁ := key w532672 w680867 w972264
  have k₂ := key w087680 w680519 w222113
  rw [w154686 hq l w425992 w972264 (by w539688) (hS.fix.mono (w181844.w918754 _ _)),
    w542026 (Z' := v908891 A E) (fun ω ω' e => by
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [w154686 hq l w425992 w222113 (by w539688) (hS.fix.mono (w181844.w918754 _ _))] at k₂
  have w649682 := w348128 (v908891 A E)
    ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))) g (w853079 (by w539688))
  rw [w622988, w853079 (by w539688)] at w649682
  have mid := (w207485 (v908891 A E) _ _).trans move
  rw [w649682] at mid
  refine w208704 hY.1 (w325495 hq.eqv l) w238383 ?_
  rw [w661912 (Y _), w661912 (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (v551651 W l q A ⊞₂ Y fun ω => E ω + A ω)
    (w831599 (v908891 A E) ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 fun ω => E ω + A ω)))))
    (w831599 (v908891 A E) ((q B ⊞₂ a) ⊞₂ l • w851296 W (v908891 (fun ω => A ω + B ω) (v156606 (x ∘ Z) (w136914 E)))))
    (v551651 W l q A ⊞₂ Y E)]

end w439130.E.w999802
