module

public import P.M75561
public import P.M52795

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w122954
variable {K : Type} [Field K] {M : w322504.{0} K}

def v512875 (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem w394216 (z : M.F) : Antitone (v512875 z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem w597385 (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = v512875 z m := by rw [h, v512875]

theorem w129404 {z : M.F} {R : ℕ} (h : w327685 z R) {m : ℤ} (hm : m ≤ -R) : v512875 z m = ⊤ :=
  top_le_iff.1 (h.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem w876114 {z : M.F} {R : ℕ} (h : w327685 z R) {m : ℤ} (hm : (R : ℤ) < m) : v512875 z m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans h.2.2.le)

variable (c : v174840 M)

def swap : v174840 M := ⟨c.z', c.z, c.R, (w661912 _ _).trans c.w224517, c.w318804⟩

def v252668 (m : ℤ) : M.tov747052.w775052 := c.v420153.choose m

def v780494 (m : ℤ) : M.W →ₗ[K] M.W := (v252668 c m).1

theorem w122550 (m : ℤ) (w : M.W) : (v252668 c m).1 w = v780494 c m w := rfl

theorem w128075 (m : ℤ) (w : M.W) : v780494 c m (v780494 c m w) = v780494 c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.v420153.choose_spec.1 m)) w

theorem w720777 {l m : ℤ} (h : l ≠ m) (w : M.W) : v780494 c l (v780494 c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.v420153.choose_spec.2.1 l m h)) w

theorem w710407 (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, v780494 c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.v420153.choose_spec.2.2.1) w
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  exact h

private theorem w822683 (m : ℤ) (w : M.W) : v780494 c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).v602622 := by
  rw [← c.v420153.choose_spec.2.2.2.1 m]
  exact w872898.2 ⟨w, w425913 w, rfl⟩

theorem w719578 (m : ℤ) (w : M.W) : v780494 c m w ∈ (v512875 c.z m).v602622 := (w822683 c m w).1

theorem w920194 (m : ℤ) (w : M.W) : v780494 c m w ∈ (v512875 c.z' (-m)).v602622 := by
  rw [← w597385 _ (Int.cast_neg m).symm]
  exact (w822683 c m w).2

private theorem w004701 {l m : ℤ} (h : l ≠ m) :
    Sub.v945542 (c.v420153.choose m) (⊤ : M.Sub Unit) ≤ Sub.w884235 (v252668 c l) ⊥ := w876561 fun _ hw => by
  obtain ⟨v, -, rfl⟩ := w872898.1 hw
  exact w478419.2 (w680132.2 (w720777 c h v))

variable {c} {m : ℤ} {w : M.W}

theorem w319508 : w ∈ (v512875 c.z m).v602622 ↔ ∀ l < m, v780494 c l w = 0 := by
  constructor
  · intro hw l hl
    have : v512875 c.z m ≤ Sub.w884235 (v252668 c l) ⊥ :=
      (c.v420153.choose_spec.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => w004701 c (hl.trans_le hi).ne)
    exact w680132.1 (w478419.1 (w319274 this hw))
  · intro h
    rw [← w710407 c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge l m).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact w319274 (w394216 _ hl) (w719578 c l w)

theorem w802680 : w ∈ (v512875 c.z' (-m)).v602622 ↔ ∀ l > m, v780494 c l w = 0 := by
  constructor
  · intro hw l hl
    have : v512875 c.z' (-m) ≤ Sub.w884235 (v252668 c l) ⊥ :=
      (w597385 _ (Int.cast_neg m).symm).symm.trans_le <|
        (c.v420153.choose_spec.2.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => w004701 c (hi.trans_lt hl).ne')
    exact w680132.1 (w478419.1 (w319274 this hw))
  · intro h
    rw [← w710407 c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge m l).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact w319274 (w394216 _ (neg_le_neg hl)) (w920194 c l w)

theorem w938789 {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → v780494 c l w = v780494 c l w') : w = w' := by
  rw [← w710407 c w, ← w710407 c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2

theorem w570744 (h : (c.R : ℤ) < m) (w : M.W) : v780494 c m w = 0 := by
  simpa only [w876114 c.int h, w680132] using w719578 c m w

theorem w790859 (h : m < -(c.R : ℤ)) (w : M.W) : v780494 c m w = 0 := by
  simpa only [w876114 c.w318804 (lt_neg_of_lt_neg h), w680132] using w920194 c m w

theorem w136893 (h : w ∈ (v512875 c.z (m + 1)).v602622) (h' : w ∈ (v512875 c.z' (-m)).v602622) : w = 0 :=
  w938789 fun l _ _ => by
    rw [map_zero]
    exact (lt_or_ge m l).elim (w802680.1 h' l) fun hl => w319508.1 h l (by omega)

theorem w696826 (h : w ∈ (v512875 c.z m).v602622) : w - v780494 c m w ∈ (v512875 c.z (m + 1)).v602622 :=
  w319508.2 fun l hl => by
    rcases eq_or_ne l m with rfl | w713276
    · rw [map_sub, w128075, sub_self]
    · rw [map_sub, w720777 c w713276, w319508.1 h l (by omega), sub_self]

theorem w292939 (h : w ∈ (v512875 c.z' (-m)).v602622) : w - v780494 c m w ∈ (v512875 c.z' (-(m - 1))).v602622 :=
  w802680.2 fun l hl => by
    rcases eq_or_ne l m with rfl | w713276
    · rw [map_sub, w128075, sub_self]
    · rw [map_sub, w720777 c w713276, w802680.1 h l (by omega), sub_self]

theorem w942929 (h : w ∈ (v512875 c.z m).v602622) (h' : w ∈ (v512875 c.z' (-m)).v602622) : v780494 c m w = w :=
  (sub_eq_zero.1 (w136893 (w696826 h) (Submodule.sub_mem _ h' (w920194 c m w)))).symm

theorem w233299 {S : M.Sub Unit} : w560912.w911999 (swap c).z (swap c).z' S ↔ w560912.w911999 c.z c.z' S := by
  rw [w560912.w911999, w560912.w911999, add_comm]; rfl

theorem w618373 (c : v174840 M) (S : M.Sub Unit) :
    c.w888118 Unit S = ⨆ m : ℤ, ((S ⊓ v512875 c.z m) ⊔ v512875 c.z (m + 1)) ⊓ v512875 c.z' (-m) := by
  have one : ∀ U : M.Sub Unit, (w264436 fun _ : Unit => U) = U := fun U =>
    Sub.ext fun x => (w380618 _ x).trans ⟨fun h => h (), fun h _ => h⟩
  simp only [v174840.w888118, one, v512875, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem w985726 {S : M.Sub Unit} (h : w ∈ S.v602622) (h' : w ∈ (v512875 c.z m).v602622) : v780494 c m w ∈ (c.w888118 Unit S).v602622 := by
  rw [w618373]
  refine w319274 (le_iSup (fun m => ((S ⊓ v512875 c.z m) ⊔ v512875 c.z (m + 1)) ⊓ v512875 c.z' (-m)) m)
    (w362631.2 ⟨w688056.2 ⟨w, w362631.2 ⟨h, h'⟩, ?_⟩, w920194 c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (w696826 h')

end w904492.w122954
end w357961
