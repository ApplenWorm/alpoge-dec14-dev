module

public import P.M42797
public import P.M53265
import P.M81527
import P.M03889
import P.M44101
import P.M84527

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

private theorem w814878 {ι : Type} [Finite ι] {x : ι → w142571 w656522} (hx : ∀ i, (x i).v887503) :
    ∀ᶠ I in atTop, ∀ i, w338030 I (x i) :=
  eventually_all.2 fun i => let ⟨J, w513829⟩ := (hx i).1
    (eventually_ge_atTop J).mono fun _ hI => w338030.mono ⟨hx i, w513829⟩ hI

variable {F : Flat} {r : w879198 (w142571 w656522) (w142571 w656522)} (h : w375746 F r)
include h

theorem w375746.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (v257026 w656522)) (hb : ∀ k, (b k).c.v887503) (ha : ∀ i, (a i).c.v887503)
    (hg : w663204 g) :
    r.N (Tag.map (w142571.move g) ∘ b) (Tag.map (w142571.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, w513829⟩ := hg
  obtain ⟨I, hI, hb, ha⟩ := ((eventually_ge_atTop J).and ((w814878 hb).and (w814878 ha))).exists
  have hg := w880906 w513829 hI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hb k).move hg) fun i => (ha i).move hg)
    ((h I b a m hb ha).congr fun j => ?_))
  obtain ⟨e, he⟩ := w017704 hg j
  refine Eq.trans ?_ (w361295 F e ..)
  exact le_antisymm
    ((w590455 (fun _ => (w122755.w635623 he _).2.up le_rfl) (fun _ => (w122755.w635623 he _).2.up le_rfl) m).w222813 F
      one_pos)
    ((w590455 (fun _ => (w122755.w635623 he _).1.up le_rfl) (fun _ => (w122755.w635623 he _).1.up le_rfl) m).w222813 F
      one_pos)

private theorem w375746.v986121 {I : Finset w656522} {x : w142571 w656522} (hx : w338030 I x) (y : ℝ≥0) (β : ℝ) :
    0 < r.v122109 ⟨w142571.v665726, 0⟩ ⟨w745815 x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.v113546 I (fun _ => x) (fun _ => hx.1) hx.w047643
  have h₁ := hN (fun _ : Unit => (true, 0, 0)) (fun _ : Unit => (true, y, β)) 1
  have h₂ := hr'.w017790.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩) (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  have h₃ := hr'.pair ((y : ℝ) • ξ true) (((0 : ℝ≥0) : ℝ) • ξ true)
  have h₀ : w745815 x ((0 : ℝ≥0) : ℝ) = w142571.v665726 := ite_eq_left le_rfl
  simp only [Function.comp_def, Tag.up, zero_add] at h₂
  rw [w141786.v122109, ← h₀, h₁, h₂]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_eq h₃.symm)

private theorem w375746.w921672 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    {s : w911996 w656522 ρ κ} {I : Finset w656522} (hs : s.v225906 (w338030 I)) {a : ℝ} (ha : 0 ≤ a) : 0 < w072078 r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  let v : Matrix ρ κ ℚ := s.v.map (↑)
  have e : (1 : Matrix Unit Unit ℚ) = (p * v : Matrix Unit κ ℚ) * q := by
    ext
    simp [p, q, v, Matrix.mul_apply, hi]
  refine (h.v986121 (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [w141786.v122109, e]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨w745815 (s.x i) a, a * s.β i⟩) _ _ q fun i' _ hq => ?_).trans
    (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  obtain rfl : i' = i := (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem w375746.w158275 (hF : F.w735106) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (hs : s.v225906 (v349236 I E)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun j => (w819932 F.tov412880 (w420562 E j L)).w167355 (w158275 s I E j) (w219733 s I E j) - L * w156585 I j) v706521
      (𝓝 (L * Real.log (w072078 r s (1 / L)))) := by
  have hon (i) : w338030 I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.w921672 ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (w122755.w696592 s I j L fun i => w162415 (s.x i)).ex F L) v706521 (𝓝 (w072078 r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨w142571.v665726, 0⟩) (fun i => ⟨w745815 (s.x i) (1 / L), 1 / L * s.β i⟩) _ (fun _ => w356567 I)
      fun i => (hon i).w745815 _).congr fun j => (w122755.w234394 I j F hL hF fun i => (hon i).1.1).symm
  have hR : Tendsto (fun j => (∑ e ∈ E, e) * v489123 j) v706521 (𝓝 0) := by
    simpa using (w765066.w919663.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have w974735 := hP.mul ((hR.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at w974735
  have hW : Tendsto (fun j => (w122755.w023798 s I E j L).ex F L) v706521 (𝓝 (w072078 r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP w974735 (fun j => w122755.w621094 I j F hL fun i => (hs.1 i).2.2)
      fun j => w122755.w456582 I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (w765066.w529570 j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he) (w765066.w529570 j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [w930260.w668142 F L fun h0 => hj.ne' (w930260.w920610 F L h0), Real.log_exp, mul_div_cancel₀ _ hL.ne']
  rfl

end w357961.v174784
