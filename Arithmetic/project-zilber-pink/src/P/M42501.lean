module

public import P.M17602
import P.M31527
import P.M64749
import P.M64211
import P.M44549

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
open w903466
def w421156 (deg : L → EReal) (h : w560912 L) : Prop :=
  (∀ S, deg S ≤ (w530770 (v777704 S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (w530770 (v777704 (h.step a)) h : ℝ)
structure w203559 (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  w873438 : @UpperSemicontinuous L _ (w919496.v424952 (L := L)).toUniformSpace.toTopologicalSpace _
    deg

private theorem w105734 {deg : L → EReal}
    (w873438 : @UpperSemicontinuous L _ (w919496.v424952 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, w919496.v560712 S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) :
    (c : EReal) ≤ deg T := by
  let _ := w919496.v424952 (L := L)
  by_contra! hlt
  obtain ⟨r, hr1, w367731⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (w873438 T r hr1)
  obtain ⟨S, hS, w795580⟩ := h (min δ (c - r)) (lt_min hδ (sub_pos.2 (mod_cast w367731)))
  have : c - min δ (c - r) < r := mod_cast w795580.trans (hball (hS.trans_le (min_le_left _ _)))
  linarith [min_le_right δ (c - r)]

private theorem w203559.w766138 {deg : L → EReal} (hd : w203559 deg) : ∃ P : Sublattice L,
    (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧ ∀ a ∈ P, ∀ b ∈ P,
      (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have key : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := by
    intro a b ha hb
    constructor <;> intro h0 <;> simpa [h0, ha, hb] using hd.sup a b
  refine ⟨{ carrier := {S | deg S ≠ ⊥}
            supClosed' := fun a ha b hb => (key a b ha hb).1
            infClosed' := fun a ha b hb => (key a b ha hb).2 }, fun S => Iff.rfl,
    fun a ha b hb => ?_⟩
  obtain ⟨hs, hi⟩ := key a b ha hb
  have h' := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) hs, ← EReal.coe_toReal (hd.ne_top _) hi] at h'
  exact_mod_cast h'

theorem w203559.w351473 {deg : L → EReal} (hd : w203559 deg) (B : ℝ)
    (hB : ∀ x : w560912 L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → w615686 (fun S => (deg S).toReal) x ≤ B * w225675 x) :
    ∃ h : w560912 L, w421156 deg h ∧ w225675 h ≤ |B| := by
  obtain ⟨P, hP, hsup⟩ := hd.w766138
  set d : L → ℝ := fun S => (deg S).toReal
  have hcoe : ∀ S ∈ P, deg S = (d S : EReal) :=
    fun S hS => (EReal.coe_toReal (hd.ne_top S) ((hP S).1 hS)).symm
  have h0 : d ⊥ = 0 := by simp [d, hd.bot]
  have bot : ⊥ ∈ P := (hP ⊥).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (hP ⊤).2 hd.top
  have hB' : ∀ y : w560912 L, (Set.range y.step).Finite → (∀ a, y.step a ∈ P) →
      w615686 d y ≤ B * w225675 y := fun y hy w883883 => hB y hy fun a => (hP _).1 (w883883 a)
  have hR : w925553.w726447 P d :=
    { bot_mem := bot
      top_mem := top
      bot := h0
      sup := hsup
      w873438 := fun T c hc => by
        have hle : (c : EReal) ≤ deg T := w105734 hd.w873438 fun ε hε => by
          obtain ⟨S, hS, h1, h2⟩ := hc ε hε
          exact ⟨S, h1, by rw [hcoe S hS]; exact_mod_cast h2⟩
        have hT : T ∈ P := (hP T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hle)
        exact ⟨hT, by rw [hcoe T hT] at hle; exact_mod_cast hle⟩
      bdd := ⟨|B| * √(v296260 L), fun S hS =>
        (w925553.w798740 h0 bot top hB' hS).trans <| by
          gcongr; exacts [le_abs_self B, w694147.w021539 S]⟩ }
  obtain ⟨h, hle, w424931, hn⟩ := hR.w501296 hB'
  refine ⟨h, ⟨fun S => ?_, fun a => ?_⟩, hn⟩
  · by_cases hS : S ∈ P
    · rw [hcoe S hS]; exact_mod_cast hle S hS
    · simp [not_not.1 (mt (hP S).2 hS)]
  · rw [hcoe _ (w424931 a).1, (w424931 a).2]

private theorem v895692 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) :=
  (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f s).symm

theorem w351473 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (w873438 : @UpperSemicontinuous L _ (w919496.v424952 (L := L)).toUniformSpace.toTopologicalSpace _
      deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : w560912 L), Antitone S →
      (∀ z, w530770 z x = ∑ i, w i * w530770 z (v777704 (S i)) - c * z.v463997) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * w225675 x : ℝ)) :
    ∃ h : w560912 L, w421156 deg h := by
  set d : L → ℝ := fun S => (deg S).toReal
  have w918091 : d ⊥ = 0 := by simp [d, h0]
  refine (w203559.w351473 ⟨h0, h1, hT, sup, w873438⟩ B fun x hx w713276 => ?_).imp fun h hh => hh.1
  obtain ⟨n, β, hβ, htop, hxs⟩ := w761673 hx
  let S : Fin (n + 1) → L := fun i => x.step (β i)
  let w : Fin (n + 1) → ℝ≥0 :=
    Fin.cons (β 0).toNNReal fun i : Fin n => (β i.succ - β i.castSucc).toNNReal
  let c : ℝ≥0 := (-β 0).toNNReal
  have hw : ∀ i : Fin n, ((β i.succ - β i.castSucc).toNNReal : ℝ) = β i.succ - β i.castSucc :=
    fun i => Real.coe_toNNReal _ (sub_nonneg.2 (hβ.monotone (Fin.castSucc_le_succ i)))
  have key : ∀ f : L → ℝ, f ⊥ = 0 → w615686 f x = ∑ i, (w i : ℝ) * f (S i) - (c : ℝ) * f ⊤ := by
    intro f hf
    rw [w925553.w356603 hβ htop hxs hx hf, Fin.sum_univ_succ]
    simp only [w, S, c, Fin.cons_zero, Fin.cons_succ, hw, htop]
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    linear_combination (-f ⊤) * max_zero_sub_max_neg_zero_eq_self (β 0)
  have w795580 : ∀ T, deg T ≠ ⊥ → deg T = (d T : EReal) :=
    fun T hT' => (EReal.coe_toReal (hT T) hT').symm
  have hchain := hB (n + 1) S w c x (fun i j hij => x.anti (hβ.monotone hij)) fun z => by
    rw [w044525 z x, w911232 x z, key (fun T => w530770 (v777704 T) z) (w925553.w510089 z)]
    rw [w259590]
    simp only [w044525 (v777704 _) z]
  have e : ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ =
      ((∑ i, (w i : ℝ) * d (S i) - c * d ⊤ : ℝ) : EReal) := by
    rw [EReal.coe_sub, ← v895692, EReal.coe_mul, ← w795580 ⊤ h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, ← w795580 _ (w713276 _)]
  rw [key d w918091]
  exact_mod_cast e ▸ hchain

def w316019 (deg : L → EReal) (h x : w560912 L) : ℝ≥0∞ :=
  ∫⁻ a, (((w530770 (v777704 (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg w985445 : L → EReal} {h h' : w560912 L}

private theorem w121823 (x : w560912 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, w919496.v560712 (x.step a) ⊤ < ε := by
  have hm : Monotone fun n : ℕ => x.step (-(n : ℝ)) :=
    fun m n hmn => x.anti (neg_le_neg (Nat.cast_le.2 hmn))
  have hsup : ⨆ n : ℕ, x.step (-(n : ℝ)) = ⊤ := by
    rw [eq_top_iff, ← x.top]
    exact iSup_le fun a => (exists_nat_ge (-a)).elim fun n hn =>
      le_iSup_of_le n (x.anti (by linarith))
  have hlim := hsup ▸ w694147.w446637 hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨-(N : ℝ), ?_⟩
  rw [w919496.w217093 le_top]
  linarith [(abs_lt.1 (hN N le_rfl)).1]

private theorem w587876 (x : w560912 L) (T : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S, w919496.v560712 S T < δ → |w530770 (v777704 S) x - w530770 (v777704 T) x| < ε := by
  have hn : 0 ≤ w225675 x := dist_nonneg
  refine ⟨(ε / (w225675 x + 1)) ^ 2, by positivity, fun S hS => (w335166 S T x).trans_lt ?_⟩
  have := (lt_div_iff₀ (by positivity)).1 ((Real.sqrt_lt' (by positivity)).2 hS)
  nlinarith [Real.sqrt_nonneg (w919496.v560712 S T)]

theorem w421156.w499633 (H : w421156 deg h)
    (w873438 : @UpperSemicontinuous L _ (w919496.v424952 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) :
    deg ⊤ = (h.v463997 : ℝ) := by
  rw [← w259590 h]
  refine le_antisymm (H.1 ⊤) (w105734 w873438 fun ε hε => ?_)
  obtain ⟨δ, hδ, w752278⟩ := w587876 h ⊤ hε
  obtain ⟨a, ha⟩ := w121823 h (lt_min hε hδ)
  refine ⟨h.step a, ha.trans_le (min_le_left _ _), ?_⟩
  rw [H.2 a]
  have := abs_lt.1 (w752278 _ (ha.trans_le (min_le_right _ _)))
  exact_mod_cast (show w530770 (v777704 ⊤) h - ε < w530770 (v777704 (h.step a)) h by linarith)

private theorem w894690 {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simpa using EReal.coe_ne_bot (e - r)
  | top => simp
  | coe g =>
    rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff]
    constructor <;> intro <;> linarith

private theorem w421156.w934655 (hd : w203559 deg) (H : w421156 deg h) :
    w925553.w736887 fun S => (((w530770 (v777704 S) h : ℝ) : EReal) - deg S).toENNReal where
  bot := by rw [w925553.w510089, hd.bot]; simp
  top := by rw [w259590, H.w499633 hd.w873438, ← EReal.coe_sub, sub_self]; simp
  w241212 := by
    let _ := w919496.v424952 (L := L)
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y => ?_
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    have hpre : (fun S => (((w530770 (v777704 S) h : ℝ) : EReal) - deg S).toENNReal) ⁻¹' Set.Iic y =
        {S | ((w530770 (v777704 S) h - y.toReal : ℝ) : EReal) ≤ deg S} := by
      ext S
      simpa [ENNReal.ofReal_toReal hy] using w894690 (ENNReal.toReal_nonneg (a := y))
    rw [hpre]
    refine isClosed_of_closure_subset fun T hT => ?_
    rw [Metric.mem_closure_iff] at hT
    refine w105734 hd.w873438 fun ε hε => ?_
    obtain ⟨δ, hδ, w752278⟩ := w587876 h T (half_pos hε)
    obtain ⟨S, hS, hTS⟩ := hT (min ε δ) (lt_min hε hδ)
    have hST : w919496.v560712 S T < min ε δ := by rwa [w919496.w640794]
    refine ⟨S, hST.trans_le (min_le_left _ _), lt_of_lt_of_le ?_ hS⟩
    have := abs_lt.1 (w752278 S (hST.trans_le (min_le_right _ _)))
    exact_mod_cast (show w530770 (v777704 T) h - y.toReal - ε < w530770 (v777704 S) h - y.toReal by linarith)

theorem w421156.w456489 (hd : w203559 deg) (H : w421156 deg h) : LowerSemicontinuous (w316019 deg h) :=
  (H.w934655 hd).w351212
theorem w421156.w253504 (hd : w203559 deg) (H : w421156 deg h) (x : w560912 L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : w560912 L, (Set.range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ w316019 deg h y ≤ w316019 deg h x :=
  (H.w934655 hd).w048976 x hε
end w560912

end w357961
