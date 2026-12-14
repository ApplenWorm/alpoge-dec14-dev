module

public import P.M48366
public import P.M08298
import P.M92004
import P.M38826
import P.M10674
import P.M62551
import P.M26091
import P.M74183
import P.M68071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w348364

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

namespace w557283

variable {w : w883580.w178017}

theorem v758105 (x y : w.A.M.F) : dist x y ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 - 2 * w530770 x y := by
  unfold w530770
  ring

theorem w868403 (sc : w816080) (hT : w841544 sc) {r c : ℝ} (hr : 1 / 1000 ≤ r) (hc : c ≤ 10 ^ 5) :
    c ≤ sc.T ^ r := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have w754179 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    have e1 : ((10 : ℝ) ^ 5000) = ((10 : ℝ) ^ 5) ^ 1000 := by rw [← pow_mul]
    have e2 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e1, e2, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  calc c ≤ 10 ^ 5 := hc
    _ = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := w754179.symm
    _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    _ ≤ sc.T ^ r := Real.rpow_le_rpow_of_exponent_le w857782 hr

theorem w925761 (sc : w816080) (hT : w841544 sc) {c : ℝ} (hc : c ≤ 10 ^ 5) :
    c * sc.T ^ (-(999 / 1000 : ℝ)) ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have hsplit : sc.T ^ (-(3 / 4 : ℝ)) = sc.T ^ (-(999 / 1000 : ℝ)) * sc.T ^ (249 / 1000 : ℝ) := by
    rw [← Real.rpow_add w404670]
    norm_num
  rw [hsplit, mul_comm c]
  exact mul_le_mul_of_nonneg_left (w868403 sc hT (by norm_num) hc) (Real.rpow_nonneg w404670.le _)

theorem w106093 (sc : w816080) (hT : w841544 sc) : sc.e * sc.T ≤ sc.T ^ (-(999 / 1000 : ℝ)) := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  calc sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right hT.2.2 w404670.le
    _ = sc.T ^ (-19 : ℝ) := by
      rw [← Real.rpow_add_one w404670.ne']
      norm_num
    _ ≤ sc.T ^ (-(999 / 1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)

theorem w639458 (sc : w816080) (hT : w841544 sc) :
    sc.T ^ (1 / 1000 : ℝ) / sc.T = sc.T ^ (-(999 / 1000 : ℝ)) := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add w404670]
  norm_num

theorem w054616 (sc : w816080) (hT : w841544 sc) : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have h2 : (2 : ℝ) ≤ sc.T ^ (999 / 1000 : ℝ) := w868403 sc hT (by norm_num) (by norm_num)
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add w404670]
    norm_num
  have hp : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  nlinarith

variable {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q']

theorem w477848 {W : w131897 → ZMod Q'} {B : w131897 → ZMod Q} {X : w131897 → ZMod q}
    (h : w369767 fun o => (W o, (B o, X o))) :
    w369767 W ∧ w369767 B ∧ w369767 X ∧ w369767 (fun o => (B o, X o)) ∧ Indep W (fun o => (B o, X o)) ∧
      Indep X B := by
  have hBX : w369767 (v908891 B X) := w369767.snd (E := W) (E' := v908891 B X) h
  exact ⟨w369767.v206528 (E := W) (E' := v908891 B X) h, w369767.v206528 hBX, w369767.snd hBX, hBX,
    w369767.v255836 (E := W) (E' := v908891 B X) h, (w369767.v255836 hBX).symm⟩

theorem w890276 {W : w131897 → ZMod Q'} {B : w131897 → ZMod Q} {X : w131897 → ZMod q}
    (h : w369767 fun o => (W o, (B o, X o))) (k : ZMod Q × ZMod q → ZMod Q') :
    w369767 (fun o => W o + k (B o, X o)) ∧ Indep (fun o => W o + k (B o, X o)) B := by
  obtain ⟨hW, -, -, -, hi, -⟩ := w477848 h
  have hs := Indep.w381272 hW hi fun z => Equiv.addRight (k z)
  exact ⟨hs.1, hs.2.mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h⟩

end w557283

variable {w : w883580.w178017} {sc : w816080} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem w051667 (w535100 : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc) (w173335 : w.w514595 sc Q a) (w716763 : w.w514595 sc Q g)
    (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (w895695 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (w488843 : w.w514595 sc Q' a)
    {ζ : w551197 w sc q a} (hζ : w464626 ζ) {W : w131897 → ZMod Q'} {B : w131897 → ZMod Q} {X : w131897 → ZMod q}
    (w282279 : w369767 fun o => (W o, (B o, X o))) :
    dist (w488843.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q'))) (w716763.Y B) ^ 2 ≤
      dist (w173335.Y (fun o => B o + ((X o).val : ZMod Q))) (w716763.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, hBX, -, hXB⟩ := w557283.w477848 w282279
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, w221249⟩ := w557283.w890276 w282279
    fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q') + (z.1.val : ZMod Q'))
  dsimp only at hV w221249
  simp only [← add_assoc] at hV w221249
  have hS : w369767 fun o => B o + ((X o).val : ZMod Q) :=
    (Indep.w381272 hB (w369767.v255836 hBX) fun x : ZMod q => Equiv.addRight ((x.val : ZMod Q))).1
  set V := fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') with w885043
  set S := fun o => B o + ((X o).val : ZMod Q) with w677583
  set F := w851296 w.A.tow058570 B with hF
  have h0 : w530770 (w488843.Y V) (w716763.Y B) = 0 :=
    w145035 w221249 (w755866 w.A.prod (w488843.mean V hV)) (w488843.fix V hV) (w716763.fix B hB)
  have hn1 := abs_le.mp (w178017.w514595.w099495 w w488843 hV)
  have hn2 := abs_le.mp (w178017.w514595.w099495 w w173335 hS)
  have w463900 : Real.log Q ≤ sc.T / 2 := w869645.trans (w557283.w054616 sc hT)
  have w800729 : v156606 B (w136914 X) = S := by
    funext o
    simp [v156606, w136914, w677583]
  have hc := ζ.cell Q hQ w463900 w173335 B X hBX
  rw [w800729] at hc
  have w364670 : w521195 (ζ.Y X) := w755866 w.A.prod (ζ.mean X hX)
  have w728137 := (w986775 (Z := X) (Z' := B) hXB w364670 (x' := 0) (fun p _ => by simp)
    (by rwa [w360789]) (ζ.fix X hX) (w140289 X).1.zero (w866599 hB.1) (w716763.fix B hB)).2.1
  rw [w305512, w087532, zero_add] at w728137
  have hsup := w828581 (w716763.Y B) (w173335.Y S) F
  have hlip := w000746 (w716763.Y B) (w173335.Y S ⊞₂ F) (ζ.Y X ⊞₂ F)
  have hg0 := w603083 (w716763.Y B)
  have w609937 := w348364.w929673 hT w716763 hB
  have hg : w225675 (w716763.Y B) ≤ 3 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := w557283.w868403 sc hT le_rfl (by norm_num)
    nlinarith [sq_nonneg (w225675 (w716763.Y B) - 1)]
  have hd : w225675 (w716763.Y B) * dist (w173335.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by
    calc w225675 (w716763.Y B) * dist (w173335.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ w225675 (w716763.Y B) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_left hc hg0
      _ ≤ 3 * sc.T ^ (1 / 1000 : ℝ) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by ring
  have c1 := w044525 (w716763.Y B) (ζ.Y X ⊞₂ F)
  have c2 := w044525 (w716763.Y B) F
  have w915672 := w044525 (w173335.Y S) (w716763.Y B)
  have he := w557283.w106093 sc hT
  have hr := w557283.w639458 sc hT
  have hm := w557283.w925761 sc hT (c := 206) (by norm_num)
  rw [w557283.v758105, w557283.v758105, h0]
  nlinarith

theorem w513115 (hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q') (w895695 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : w841544 sc) (w716763 : w.w514595 sc Q g) (w488843 : w.w514595 sc Q' a) {ζ : w551197 w sc q a}
    (hζ : w464626 ζ) {W : w131897 → ZMod Q'} {B : w131897 → ZMod Q} {X : w131897 → ZMod q}
    (w282279 : w369767 fun o => (W o, (B o, X o))) :
    dist (w488843.Y (fun o => W o + ((X o).val : ZMod Q'))) (w716763.Y B) ^ 2 ≤
      dist (ζ.Y X) (w716763.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, -, -, hXB⟩ := w557283.w477848 w282279
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, w221249⟩ := w557283.w890276 w282279 fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q'))
  dsimp only at hV w221249
  set V := fun o => W o + ((X o).val : ZMod Q') with w885043
  have h0 : w530770 (w488843.Y V) (w716763.Y B) = 0 :=
    w145035 w221249 (w755866 w.A.prod (w488843.mean V hV)) (w488843.fix V hV) (w716763.fix B hB)
  have h1 : w530770 (ζ.Y X) (w716763.Y B) = 0 :=
    w145035 hXB (w755866 w.A.prod (ζ.mean X hX)) (ζ.fix X hX) (w716763.fix B hB)
  have hn1 := abs_le.mp (w178017.w514595.w099495 w w488843 hV)
  have hn2 := abs_le.mp (hζ.w803044 X hX)
  have w313712 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := w557283.w868403 sc hT le_rfl (by norm_num)
  have hinv : 1 / sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / sc.T := div_le_div_of_nonneg_right w313712 w404670.le
  have he := w557283.w106093 sc hT
  have hr := w557283.w639458 sc hT
  have hm := w557283.w925761 sc hT (c := 101) (by norm_num)
  rw [w557283.v758105, w557283.v758105, h0, h1]
  nlinarith

end w920300.w648824.w348364
