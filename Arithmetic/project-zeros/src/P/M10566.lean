module

public import P.M27058
public import P.M75763

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w920300.v493898

open w357961.w080701

variable {J : Type} [Fintype J] [DecidableEq J]

def w864679 {q : ℕ} (Z : J → ZMod q) : J → ℤ := fun j => ((Z j).val : ℤ)

def w038725 (q : ℕ) (g : Matrix J J ℤ) (Z : J → ZMod q) : J → ℤ :=
  fun j => ((g.mulVec (w864679 Z)) j - w864679 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j) / (q : ℤ)

def w035907 (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod q'' := fun j => ((Z j).val : ZMod q'')

def w432545 (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod m := fun j => (((Z j).val / q'' : ℕ) : ZMod m)

theorem w779722 (q : ℕ) [NeZero q] (g : Matrix J J ℤ) (Z : J → ZMod q) :
    w864679 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) = g.mulVec (w864679 Z) - (q : ℤ) • w038725 q g Z := by
  funext j
  have hd : (q : ℤ) ∣ (g.mulVec (w864679 Z)) j - w864679 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [w864679, Matrix.mulVec, dotProduct, Matrix.map_apply]
  simp only [w038725, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' hd]
  ring

theorem w495190 (q'' m : ℕ) [NeZero q''] [NeZero m] (Z : J → ZMod (q'' * m)) :
    w864679 Z = w864679 (w035907 q'' m Z) + (q'' : ℤ) • w864679 (w432545 q'' m Z) := by
  funext j
  simp only [w864679, w035907, w432545, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have w573381 := (Z j).val_lt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul w573381)]
  exact_mod_cast (Nat.mod_add_div _ _).symm

theorem w409024 (q'' m : ℕ) [NeZero q''] [NeZero m] {Z : w131897 → J → ZMod (q'' * m)} (w512847 : w369767 Z) :
    w369767 (v908891 (fun ω => w035907 q'' m (Z ω)) fun ω => w432545 q'' m (Z ω)) := by
  classical
  have hinj : Function.Injective (fun z : J → ZMod (q'' * m) => (w035907 q'' m z, w432545 q'' m z)) := by
    intro z z' h
    simp only [Prod.mk.injEq] at h
    have hl := w495190 q'' m z
    have hl' := w495190 q'' m z'
    rw [h.1, h.2, ← hl'] at hl
    funext j
    have := congrFun hl j
    simp only [w864679, Nat.cast_inj] at this
    exact ZMod.val_injective _ this
  have hbij : Function.Bijective (fun z : J → ZMod (q'' * m) => (w035907 q'' m z, w432545 q'' m z)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [ZMod.card, mul_pow]
  exact w755990.w439253 w512847 hbij

theorem w728384 (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ) (Z : J → ZMod (q'' * m)) (j : J)
    (w965006 : ¬ (((g.map (Int.cast : ℤ → ZMod m)).mulVec (w432545 q'' m Z) j).val < ∑ k, (g j k).natAbs ∨
      m ≤ ((g.map (Int.cast : ℤ → ZMod m)).mulVec (w432545 q'' m Z) j).val + ∑ k, (g j k).natAbs)) :
    w038725 (q'' * m) g Z j = (g.mulVec (w864679 (w432545 q'' m Z))) j / (m : ℤ) := by
  set x := (g.map (Int.cast : ℤ → ZMod m)).mulVec (w432545 q'' m Z) j with w099048
  set S : ℕ := ∑ k, (g j k).natAbs with w677583
  set A : ℤ := (g.mulVec (w864679 (w035907 q'' m Z))) j with w948971
  set B : ℤ := (g.mulVec (w864679 (w432545 q'' m Z))) j with w332491
  have hq : (0 : ℤ) < q'' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q'')
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : ((x.val : ℕ) : ℤ) = B % m := by
    rw [← ZMod.val_intCast]
    congr 2
    simp [w099048, w332491, Matrix.mulVec, dotProduct, w864679, Matrix.map_apply]
  have hS : ((S : ℕ) : ℤ) = ∑ k, |g j k| := by
    simp [w677583]
  have hA : |A| ≤ (S : ℤ) * q'' := by
    calc |A| ≤ ∑ k, |g j k * ((w035907 q'' m Z k).val : ℤ)| := by
          simp only [w948971, Matrix.mulVec, dotProduct, w864679]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |g j k| * (q'' : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h0 := (w035907 q'' m Z k).val_lt
          have h1 : |((w035907 q'' m Z k).val : ℤ)| ≤ q'' := by
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast h0.le
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (S : ℤ) * q'' := by rw [← Finset.sum_mul, hS]
  have w964068 : S ≤ x.val ∧ x.val + S < m := by omega
  have h1 : (S : ℤ) ≤ B % m := by rw [← hx]; exact_mod_cast w964068.1
  have h2 : B % m + S < m := by rw [← hx]; exact_mod_cast w964068.2
  have hL : g.mulVec (w864679 Z) j = A + (q'' : ℤ) * B := by
    rw [w495190 q'' m Z, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [w948971, w332491]
  have hc := congrFun (w779722 (q'' * m) g Z) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  have w221876 : (0 : ℤ) ≤ w864679 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j := by
    simp only [w864679]
    exact Int.natCast_nonneg _
  have hR1 : w864679 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j < ((q'' * m : ℕ) : ℤ) := by
    simp only [w864679]
    exact_mod_cast ZMod.val_lt _
  have hqm : (0 : ℤ) < ((q'' * m : ℕ) : ℤ) := by push_cast; positivity
  have w873329 : w038725 (q'' * m) g Z j = g.mulVec (w864679 Z) j / ((q'' * m : ℕ) : ℤ) := by
    set c := w038725 (q'' * m) g Z j
    have w456038 : c * ((q'' * m : ℕ) : ℤ) ≤ g.mulVec (w864679 Z) j := by linarith
    have w475049 : g.mulVec (w864679 Z) j < (c + 1) * ((q'' * m : ℕ) : ℤ) := by linarith
    have e1 := (Int.le_ediv_iff_mul_le hqm).mpr w456038
    have e2 := (Int.ediv_lt_iff_lt_mul hqm).mpr w475049
    exact le_antisymm e1 (Int.lt_add_one_iff.mp e2)
  rw [w873329, hL]
  push_cast
  exact w755990.w963218 hq hm hA h1 h2

theorem w326876 (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ)
    (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) (H : ℝ) (hH : ∀ j, ∑ k, ((|g j k| : ℤ) : ℝ) ≤ H)
    {Z : w131897 → J → ZMod (q'' * m)} (w512847 : w369767 Z) :
    ∃ c : (J → ZMod m) → J → ℤ,
      v780494 (fun ω => w038725 (q'' * m) g (Z ω) ≠ c (w432545 q'' m (Z ω))) ≤ 4 * Fintype.card J * H / m := by
  classical
  set w656176 := g.map (Int.cast : ℤ → ZMod m) with hgm
  let S : J → ℕ := fun j => ∑ k, (g j k).natAbs
  let w757149 : J → Finset (ZMod m) := fun j =>
    Finset.univ.filter (fun x => x.val < S j ∨ m ≤ x.val + S j)
  refine ⟨fun h j => (g.mulVec (w864679 h)) j / (m : ℤ), ?_⟩
  have hY : w369767 (fun ω => w656176.mulVec (w432545 q'' m (Z ω))) :=
    w755990.w439253 (w063112.w949131 (w409024 q'' m w512847))
      (w755990.w482470 q'' m g hg)
  have key : ∀ ω, w038725 (q'' * m) g (Z ω) ≠ (fun j => (g.mulVec (w864679 (w432545 q'' m (Z ω)))) j / (m : ℤ)) →
      ∃ j, w656176.mulVec (w432545 q'' m (Z ω)) j ∈ w757149 j := by
    intro ω w713276
    by_contra w264725
    push Not at w264725
    apply w713276
    funext j
    have := w264725 j
    simp only [w757149, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact w728384 q'' m g (Z ω) j this
  have hcard : ∀ j, ((w757149 j).card : ℝ) ≤ 4 * H := by
    intro j
    have h1 : (w757149 j).card ≤ 2 * S j := w755990.w804235 m (S j)
    have h2 : (S j : ℝ) ≤ H := by
      have := hH j
      simpa [S, Nat.cast_sum, Nat.cast_natAbs] using this
    have h3 : ((w757149 j).card : ℝ) ≤ 2 * (S j : ℝ) := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ S j := Nat.cast_nonneg _
    linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  calc v780494 (fun ω => w038725 (q'' * m) g (Z ω) ≠ (fun h j => (g.mulVec (w864679 h)) j / (m : ℤ)) (w432545 q'' m (Z ω)))
      ≤ v780494 (fun ω => ∃ j, w656176.mulVec (w432545 q'' m (Z ω)) j ∈ w757149 j) := w755990.w612694 key
    _ ≤ ∑ j, v780494 (fun ω => w656176.mulVec (w432545 q'' m (Z ω)) j ∈ w757149 j) := w755990.w370327 _
    _ = ∑ j, ((w757149 j).card : ℝ) / m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [w755990.w133843 (w755990.w750216 hY j) (w757149 j), ZMod.card]
    _ ≤ ∑ _j : J, 4 * H / m := Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hcard j) hm.le
    _ = 4 * Fintype.card J * H / m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end w920300.v493898
