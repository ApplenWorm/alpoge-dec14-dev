module

public import P.M59365
public import P.M87152
import P.M28683

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w121671

open w883580 w357961 w357961.w080701 w903466
open v477383 w477555

variable {w : w883580.w178017}

theorem w724895 {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (w181890 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, w889322 w (Γ' α)) {o : ℝ} (hz : ∀ v α, w790130 (z v α) (R' / t) o) :
    w623087 (w482450 hν pt t R fun v => w889322.v361912 (z v)) (w889322.v361912 fun α => w482450 hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) := by
  intro X hX
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := w167635.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  have w111153 : ∀ α, w369767 fun o => X o α := fun α =>
    w723595 v477383.w668252 _ (w723595 (v477383.w546029 (Equiv.piSplitAt α Γ')) X hX)
  choose u hu hud using fun v α => hz v α (fun o => X o α) (w111153 α)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
  set n : ℕ := Fintype.card σ with hn
  set a : Fin k → σ → w.A.M.F := fun v α => (z v α).Y fun o => X o α with ha
  set w501155 : Fin k → σ → w.A.M.F := fun v α => w904492.w381057 R' (t • a v α) with w000056
  have w833458 : ∀ v α, w904492.w327685 (w501155 v α) R' := fun v α => w904492.w179018 R' _
  have hfix : ∀ v α, v050344 (fun o => X o α) (w501155 v α) := fun v α =>
    w729761 (w163945 ((z v α).fix _ (w111153 α)) t) R'
  set F : σ → w.A.M.F := fun α => (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v))
    (w318072 hν) (fun v => w501155 v α) R' (fun v => w833458 v α)).v565840.v892529 q with hF
  set w764856 := w143472 hν t R (fun v => w889322.v361912 (z v)) X with hDL
  have hlen : (Finset.univ : Finset σ).toList.length = n := by rw [Finset.length_toList, Finset.card_univ]
  have hS : ∀ v, w904492.w327685 (((Finset.univ : Finset σ).toList.map (w501155 v)).foldr (· ⊞₂ ·) 0)
      ((Finset.univ : Finset σ).toList.length * R') := fun v => w123469 _ (w833458 v)
  set w557457 := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
    (fun v => ((Finset.univ : Finset σ).toList.map (w501155 v)).foldr (· ⊞₂ ·) 0)
    ((Finset.univ : Finset σ).toList.length * R') hS with w868476
  have w985034 : w764856.g = w557457.g := by rw [hDL, w868476]; rfl
  have w811480 : ∀ v, w764856.z v = w904492.w381057 R (t • w381257 Finset.univ (a v)) := fun v => by rw [hDL]; rfl
  have w055033 : ∀ v, w557457.z v = w381257 Finset.univ (w501155 v) := fun v => by rw [w868476]; rfl
  have c1 : dist (w764856.v565840.v892529 q) (w557457.v565840.v892529 q) ≤ k * (n * (2 * (t * o) + 3)) := by
    refine (w904492.w477901 w764856 w557457 w985034 q w190203).trans ?_
    calc _ ≤ ∑ _v : Fin k, ((n : ℝ) * (2 * (t * o) + 3)) := Finset.sum_le_sum fun v _ => by
          rw [w811480, w055033]
          have w266118 : (Finset.univ : Finset σ).card * R' ≤ R := by rw [Finset.card_univ]; exact w181890
          have := w710737 (R := R) (R' := R') (Finset.univ : Finset σ) ht w266118
            (u := u v) (a := a v) (fun α => hu v α) (fun α => hud v α)
          rw [Finset.card_univ] at this
          exact this
      _ = k * (n * (2 * (t * o) + 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c2 : dist (w557457.v565840.v892529 q) (w381257 Finset.univ F) ≤ 10 * k * n := by
    have := w924642 hν w167635 hX w833458 hfix (Finset.univ : Finset σ).toList (Finset.nodup_toList _)
      ((Finset.univ : Finset σ).toList.length * R') hS
    refine this.trans (le_of_eq ?_)
    rw [hlen]
  have hY : (w482450 hν pt t R fun v => w889322.v361912 (z v)).Y X = ((k : ℝ≥0) * t)⁻¹ • (w764856.v565840.v892529 q).w219048 := rfl
  have hY' : (w889322.v361912 fun α => w482450 hν pt t R' fun v => z v α).Y X =
      w381257 Finset.univ fun α => ((k : ℝ≥0) * t)⁻¹ • (F α).w219048 := rfl
  rw [hY, hY', ← w024786, ← w637253, w357961.w903466.v039638]
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w915672 := w560912.w473092 hm (w764856.v565840.v892529 q) (w381257 Finset.univ F)
  have w577141 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [w577141]
  have w666504 : (0 : ℝ) < k * t := mul_pos w532320 w846707
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (n * (2 * (t * o) + 3)) + 10 * k * n) :=
        mul_le_mul_of_nonneg_left (w915672.trans ((dist_triangle _ _ _).trans (add_le_add c1 c2)))
          (inv_nonneg.mpr w666504.le)
    _ = (2 * o + 13 / t) * n := by field_simp; ring
    _ ≤ (2 * o + 22 / t) * n := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
        have : (13 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) w846707.le
        linarith

end w920300.w121671
