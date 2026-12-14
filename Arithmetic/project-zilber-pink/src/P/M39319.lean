module
public import P.M81204
public import P.M51577
import P.M58996
import P.M80661
import P.M67268
import P.M74183
import P.M17797
import P.M01722
import P.M26108
import P.M94947
import P.M25480
import P.M49789
import P.M10674
import P.M08252

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

def w355778 (S : w911996 D) (n : ℕ) (I₀ : Finset v642603) (E : Fin 2 → w131897 → ZMod (p ^ n)) (η ϱ : ℝ) : Prop :=
  ∀ a c : ℕ → ℝ → ℝ≥0, w849085 n a → w849085 n c → (∀ i μ, (a i μ : ℝ) ≤ ϱ) → (∀ i μ, (c i μ : ℝ) ≤ ϱ) →
    ∀ v : ℤ, w445844 I₀ η (w255659 S n a (fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o) ⊞₂ w255659 S n c (E 1))

theorem w238791 {X : Type*} [MetricSpace X] [v767560 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    v767560.w248633 (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := v767560.w773463 y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have w846707 : 0 ≤ t := ht.1
  have w038255 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg w846707 w038255) (sq_nonneg _)
  have hsq : dist x (v767560.w281695 y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 w038255, mul_le_mul_of_nonneg_left hz2 w846707]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

theorem w394711 {n : ℕ} {w385141 : w131897 → ZMod (p ^ n)} (hD : Loc w385141) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hq : v780494 (fun o => w385141 o ≠ 0) ≤ 4 * τ) :
    H w385141 ≤ Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p) := by
  have h := w304879 hD (0 : ZMod (p ^ n))
  have w190203 : 0 ≤ v780494 (fun o => w385141 o ≠ 0) := v724198.w814336 _
  have hcard : Real.log (Fintype.card (ZMod (p ^ n)) : ℝ) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hmono : Real.binEntropy (v780494 fun o => w385141 o ≠ 0) ≤ Real.binEntropy (4 * τ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨w190203, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hq
  have w463900 : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  rw [hcard] at h
  nlinarith [mul_le_mul_of_nonneg_right hq w463900]

theorem w432189 (S : w911996 D) {n : ℕ} {I₀ : Finset v642603} {V : Fin 2 → w131897 → ℤ}
    (hV : ∀ i, DependsOn (V i) (I₀ : Set v642603)) {E : Fin 2 → w131897 → ZMod (p ^ n)} {τ : ℝ} (hE : w098394 τ E V)
    (hτ : τ ≤ 1 / 8) {ϱ : ℝ} (w041845 : 0 ≤ ϱ) :
    w355778 S n I₀ E (8 * ϱ * Real.sqrt (Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p))) ϱ := by
  unfold w355778
  intro a c ha hc hab hcb v
  have w035851 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
    funext o α; fin_cases α <;> rfl
  have hP : w369767 (v908891 (E 0) (E 1)) := w644385.1 (w035851 ▸ hE.1)
  set L : w131897 → ZMod (p ^ n) := fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o with w842274
  have hL : w369767 L := (hP.w153800 fun y => (v : ZMod (p ^ n)) * y).v206528
  have w400209 : w369767 (E 1) := hP.snd
  set B := Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p)
  have w213400 : ((ϱ.toNNReal : ℝ≥0) : ℝ) = ϱ := Real.coe_toNNReal _ w041845
  have w551961 : 0 ≤ τ := le_trans (v724198.w814336 _) (hE.2 0)
  have w300225 : ∀ α, Loc (E α) := fun α => Loc.comp hE.1.1 (fun e : Fin 2 → ZMod (p ^ n) => e α)
  have w399197 : ∀ g : w328301, w205776 g (w886509 I₀) = w886509 I₀ → ∀ α,
      v780494 (fun o => E α o ≠ w205776 g (E α) o) ≤ 2 * τ := by
    intro g hg α
    have w134342 : w205776 g (V α) = V α := w046331.w948667 (w046331.w945478 (hV α)) hg
    have hV' : ∀ o, V α (g.1.symm o) = V α o := fun o => congrFun w134342 o
    have hloc : Loc (fun o => E α o ≠ w398963 (p ^ n) (V α) o) :=
      v724198.w863886 (w300225 α) ⟨I₀, hV α⟩ (fun x y => x ≠ (y : ZMod (p ^ n)))
    have hC : v780494 (fun o => w205776 g (E α) o ≠ w398963 (p ^ n) (V α) o) =
        v780494 (fun o => E α o ≠ w398963 (p ^ n) (V α) o) := by
      rw [← w428642 g hloc]
      congr 1
      funext o
      simp only [w205776, Function.comp_apply, w398963, hV']
    calc v780494 (fun o => E α o ≠ w205776 g (E α) o)
        ≤ v780494 (fun o => E α o ≠ w398963 (p ^ n) (V α) o) + v780494 (fun o => w205776 g (E α) o ≠ w398963 (p ^ n) (V α) o) :=
          v724198.w268309 fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ := by rw [hC]; linarith [hE.2 α]
  have w245098 : ∀ {b : ℕ → ℝ → ℝ≥0}, w849085 n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : w131897 → ZMod (p ^ n)}, w369767 F → w369767 F' → v780494 (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (w255659 S n b F) (w255659 S n b F') ≤ 4 * ϱ * √B := by
    intro b hb w560495 F F' hF hF' hq
    have hle : Le (w255659 S n b) fun E => ϱ.toNNReal • w851296 W E :=
      Cone.w230951 S hb fun μ _ => by
        rw [← NNReal.coe_le_coe, w213400]; exact w560495 0 μ
    have h := v974137 (Cone.w005909 S hb).eqv (v171196.1 hle) hF hF'
    have hloc : Loc (fun o => F o - F' o) := v724198.w863886 hF.1 hF'.1 (fun x y => x - y)
    have hH : √(H fun o => F o - F' o) ≤ √B := Real.sqrt_le_sqrt (w394711 hloc hτ hq)
    rw [w213400] at h
    have := mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ 4 * ϱ)
    linarith
  have w036682 : ∀ g : w328301, w205776 g (w886509 I₀) = w886509 I₀ →
      dist (w255659 S n a L ⊞₂ w255659 S n c (E 1)) (g • (w255659 S n a L ⊞₂ w255659 S n c (E 1))) ≤
        8 * ϱ * √B := by
    intro g hg
    have h0 := w399197 g hg 0
    have h1 := w399197 g hg 1
    rw [w497732, (Cone.w005909 S ha).eqv g L hL, (Cone.w005909 S hc).eqv g (E 1) w400209]
    have w017274 : v780494 (fun o => L o - w205776 g L o ≠ 0) ≤ 4 * τ := by
      calc v780494 (fun o => L o - w205776 g L o ≠ 0)
          ≤ v780494 (fun o => E 0 o ≠ w205776 g (E 0) o) + v780494 (fun o => E 1 o ≠ w205776 g (E 1) o) :=
            v724198.w268309 fun o w918091 w860464 h => h (by
              have e0 := not_not.1 w918091
              have e1 := not_not.1 w860464
              simp only [w842274, w205776, Function.comp_apply] at e0 e1 ⊢
              rw [← e0, ← e1, sub_self])
        _ ≤ 4 * τ := by linarith
    have w094685 : v780494 (fun o => E 1 o - w205776 g (E 1) o ≠ 0) ≤ 4 * τ := by
      have e : v780494 (fun o => E 1 o - w205776 g (E 1) o ≠ 0) = v780494 (fun o => E 1 o ≠ w205776 g (E 1) o) := by
        congr 1; funext o; simp only [ne_eq, sub_eq_zero]
      rw [e]; linarith
    calc dist (w255659 S n a L ⊞₂ w255659 S n c (E 1))
          (w255659 S n a (w205776 g L) ⊞₂ w255659 S n c (w205776 g (E 1)))
        ≤ dist (w255659 S n a L) (w255659 S n a (w205776 g L)) +
            dist (w255659 S n c (E 1)) (w255659 S n c (w205776 g (E 1))) := w933315 _ _ _ _
      _ ≤ 4 * ϱ * √B + 4 * ϱ * √B :=
          add_le_add (w245098 ha hab hL (hL.w205776 g) w017274) (w245098 hc hcb w400209 (w400209.w205776 g) w094685)
      _ = 8 * ϱ * √B := by ring
  have w458178 : 0 ≤ 8 * ϱ * √B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨J, w513829⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset v642603) : Set v642603) :=
    w513829.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have w718289 : DependsOn L ((I₀ ∪ J : Finset v642603) : Set v642603) := fun x y hxy => by
    have h := congrArg (fun e : Fin 2 → ZMod (p ^ n) => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [w842274] using h
  have w898159 : DependsOn (E 1) ((I₀ ∪ J : Finset v642603) : Set v642603) := fun x y hxy =>
    congrFun (hJ' hxy) 1
  have w958299 : DependsOn (w886509 I₀) ((I₀ ∪ J : Finset v642603) : Set v642603) :=
    (w046331.w866709 I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)
  have w372514 : w964890 (I₀ ∪ J) (w255659 S n a L ⊞₂ w255659 S n c (E 1)) :=
    (w070183 (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.w005909 S ha).eqv.v062926 hL).w658189 w718289) _
      (((Cone.w005909 S hc).eqv.v062926 w400209).w658189 w898159)
  have hmem := w894829.w485007 (I₀ := ∅) (Finset.disjoint_empty_right _) w958299 w372514
    (w238791 _ w458178) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, dist_comm]; exact w036682 g hg)
  rw [Metric.mem_closedBall] at hmem
  show dist _ _ ≤ _
  rw [dist_comm]
  exact hmem

end w883580
