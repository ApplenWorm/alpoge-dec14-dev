module

public import P.M39365
import P.M77897
import P.M62154
import P.M11033

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {K : Type} [Field K] {M : w322504.{0} K}

namespace w816164
variable (m : w816164 M)
def w683415 (k : ℕ) : w067741 M := (m.w931247 two_ne_zero k).choose
def w403186 (k : ℕ) (φ : v879065 M) : v879065 M := ((m.w683415 k).v378646 fun i => (m.w683415 k).π i * φ).choose
def w552988 (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.w683415 k).v494659 i).v945542 ((m.w683415 k).π i)
def v755777 (φ φ₀ : v879065 M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => w322504.v857391 (m.w403186 k φ - φ₀)) atTop (𝓝 0)
def w832109 (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => w919496.v560712 (m.w552988 k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ w652736 : v879065 M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem w428317 (m : w816164 M) (k : ℕ) (i : ℤ) : (m.w683415 k).v494659 i = m.up.step (i / 2 ^ k) := by
  simpa [w683415] using (m.w931247 two_ne_zero k).choose_spec.2.2.1 i
private theorem w858774 (m : w816164 M) (k : ℕ) (i : ℤ) :
    (m.w683415 k).v269580 i ≤ m.w807418.step (-(i / 2 ^ k)) := by
  rw [show (m.w683415 k).v269580 i = _ from (m.w931247 two_ne_zero k).choose_spec.2.2.2 i]
  exact iSup₂_le fun b hb => m.w807418.anti (by push_cast at hb ⊢; exact hb.le)
private theorem w606318 (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) :
    Stab φ ((m.w683415 k).v494659 i) := by
  rw [w428317]; exact h _
private theorem w130626 (h : m.w911999 S) (k : ℕ) (i : ℤ) : Stab ((m.w683415 k).π i) S := by
  rw [show (m.w683415 k).π i = _ from (m.w931247 two_ne_zero k).choose_spec.1 i]; exact w522434 h _
private theorem w082643 (m : w816164 M) (k : ℕ) (φ : v879065 M) :
    m.w403186 k φ = w079682.w403186 (m.w683415 k) φ := rfl
private theorem w107398 (m : w816164 M) (k : ℕ) (S : M.Sub Unit) :
    m.w552988 k S = w079682.w552988 (m.w683415 k) S := rfl

theorem w883122 (h : S ≤ T) : m.w552988 k S ≤ m.w552988 k T :=
  w079682.w883122 _ h

theorem v755777.v122109 : m.v755777 1 1 :=
  ⟨fun _ => Stab.v122109 _, by simp [w082643, w079682.w116906, w322504.w794152]⟩

private theorem v755777.v665726 : m.v755777 0 0 :=
  ⟨fun _ => Stab.v665726 _, by simp [w082643, w079682.w888148, w322504.w794152]⟩

theorem v755777.mul (h : m.v755777 φ φ₀) (h' : m.v755777 ψ w652736) : m.v755777 (φ * ψ) (φ₀ * w652736) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => w322504.w445682 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [w082643, w079682.w610656 (w606318 h.1 k) (w606318 h'.1 k),
    show ∀ a b c d : v879065 M, a * b - c * d = (a - c) * b + c * (b - d) from fun a b c d => by
      simp only [sub_mul, mul_sub]; abel]
  exact (w322504.w776086 _ _).trans (add_le_add (w322504.w606456 _ _).1 (w322504.w606456 _ _).2)

private theorem v755777.add (h : m.v755777 φ φ₀) (h' : m.v755777 ψ w652736) : m.v755777 (φ + ψ) (φ₀ + w652736) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => w322504.w445682 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [w082643, w079682.w173500, add_sub_add_comm]
  exact w322504.w776086 _ _

private theorem v755777.smul (c : K) (h : m.v755777 φ φ₀) : m.v755777 (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => w322504.w445682 _) (fun k => ?_) h.2⟩
  rw [w082643, w079682.w919274, ← smul_sub]
  exact w079682.w146814 _ _

private theorem v755777.w878232 {a a₀ : ℕ → v879065 M} (h : ∀ n, m.v755777 (a n) (a₀ n))
    (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => w322504.v857391 (a n - φ)) atTop (𝓝 0))
    (w285976 : Tendsto (fun n => w322504.v857391 (a₀ n - φ₀)) atTop (𝓝 0)) : m.v755777 φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (w322504.w445682 _),
    fun ε hε => ?_⟩⟩
  have w694113 : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hn₀⟩ :=
    ((lim.eventually (gt_mem_nhds w694113)).and (w285976.eventually (gt_mem_nhds w694113))).exists
  filter_upwards [(h n).2.eventually (gt_mem_nhds w694113)] with k hk
  have e1 := w079682.w340235 (w606318 (fun b => (hφ b).v121055 ((h n).1 b)) k)
  rw [w079682.w940004, w079682.w828040 φ, ← w082643, ← w082643] at e1
  linarith [w079682.w744529 (m.w403186 k φ) (m.w403186 k (a n)) φ₀,
    w079682.w744529 (m.w403186 k (a n)) (a₀ n) φ₀]

theorem w832109.w574338 (h : m.w746031 x) : m.w832109 x x := fun a =>
  (tendsto_congr fun k => by
    rw [w107398, w079682.w835283 (w130626 (h a) k), w919496.w445792]).2 tendsto_const_nhds

private theorem w515097 (h : m.w746031 x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.w552988 k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  have hz : m.w746031 (x₀ ⊞₂ m.up) := m.w224517.w867545 h m.w224517.w472739
  refine iSup_le fun i => ?_
  have h₁ : (x.step a ⊓ (m.w683415 k).v494659 i).v945542 ((m.w683415 k).π i) ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) :=
    (v747052.Sub.w316784 _ (by rw [w428317, ← e]; exact w560912.w570824 _ _ _ _)).trans
      (w130626 (hz _) k i)
  have h₂ : (x.step a ⊓ (m.w683415 k).v494659 i).v945542 ((m.w683415 k).π i) ≤ m.w807418.step (-((i + 1 : ℤ) / 2 ^ k)) :=
    (w291878 _ _).trans (((m.w683415 k).w746417 (lt_add_one i)).trans (w858774 m k (i + 1)))
  have h₃ := (le_inf h₁ h₂).trans (w560912.w570824 _ _ _ _)
  rwa [m.w224517.w527326 h,
    show a + (i : ℝ) / 2 ^ k + -(((i + 1 : ℤ) : ℝ) / 2 ^ k) = a - 1 / 2 ^ k by
    push_cast; ring] at h₃

private theorem w339146 (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun i j hij =>
    x.anti (by gcongr <;> norm_num)
  have e : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                                                       linarith))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hb) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [one_div_pow] at hk
    exact (iInf_le _ k).trans (x.anti (by linarith))
  simpa only [e] using w694147.w630051 anti

theorem w832109.w607196 (h : m.w746031 x₀) (law : x.v008408 = x₀.v008408) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) :
    m.w832109 x x₀ := fun a => by
  have w573381 : val (x.step a) = val (x₀.step a) := by rw [← w560912.w212221, ← w560912.w212221, law]
  refine squeeze_zero (fun _ => w919496.w678893 _ _) (fun k => ?_)
    (by simpa only [sub_self, mul_zero] using
      ((w339146 x₀ a).sub_const (val (x₀.step a))).const_mul 2)
  have w265582 : val (m.w552988 k (x.step a)) = val (x.step a) := w079682.w306747 _ _
  have le₂ : x₀.step a ≤ x₀.step (a - 1 / 2 ^ k) :=
    x₀.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                linarith)
  have t := w919496.w654087 (m.w552988 k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [w919496.w217093 (w515097 h e k a),
    w919496.w640794 (x₀.step (a - 1 / 2 ^ k)) (x₀.step a),
    w919496.w217093 le₂, w265582, w573381] at t
  linarith

section w992271
variable (N : w816164 M) (a : ℝ)

private theorem w611188 :
    N.v688623 ((Set.Ici a).indicator 1) * N.v688623 ((Set.Ici a).indicator 1) =
      N.v688623 ((Set.Ici a).indicator 1) := by
  rw [w816164.v688623, ← w409202 (.v371112 measurableSet_Ici) (.v371112 measurableSet_Ici),
    ← Set.inter_indicator_one, Set.inter_self]

private theorem w205713 :
    v825352 (1 - N.v688623 ((Set.Ici a).indicator 1)) ≤ N.w807418.step (-a) := by
  have e : 1 - N.v688623 ((Set.Ici a).indicator 1) =
      N.v688623 ((Set.Iic (- -a)).indicator 1) * N.v688623 ((Set.Iio a).indicator 1) := by
    rw [neg_neg, w816164.v688623, w816164.v688623, w816164.v688623,
      ← w409202 (.v371112 measurableSet_Iic) (.v371112 measurableSet_Iio),
      ← Set.inter_indicator_one, Set.inter_eq_right.2 Set.Iio_subset_Iic_self, sub_eq_iff_eq_add',
      ← w086005 (.v371112 measurableSet_Ici) (.v371112 measurableSet_Iio), ← Set.compl_Ici,
      Set.indicator_self_add_compl, w165171]
  rw [e, ← N.w114777]
  exact w675749 _ _

private theorem w669519 (ha : N.up.v008408 {a} = 0) :
    v825352 (1 - N.v688623 ((Set.Ici a).indicator 1)) = N.w807418.step (-a) := by
  refine w322504.w481802 (w205713 N a) ?_
  have h₁ : w322504.w553964 (v825352 (N.v688623 ((Set.Ici a).indicator 1))) +
      w322504.w553964 (v825352 (1 - N.v688623 ((Set.Ici a).indicator 1))) = M.v296260 :=
    w322504.w472516 (v747052.Sub.w551292 (w611188 N a))
  have h₂ := w322504.w472516 (N.w224517.v538817 ha)
  rw [N.w095933] at h₁
  linarith
end w992271

private theorem v755777.w306043 {N N₀ : w816164 M} (h : N.w746031 m.up) (up : m.w832109 N.up N₀.up)
    (w807418 : m.w832109 N.w807418 N₀.w807418)
    {a : ℝ} (ha : N₀.up.v008408 {a} = 0) :
    m.v755777 (N.v688623 ((Set.Ici a).indicator 1)) (N₀.v688623 ((Set.Ici a).indicator 1)) := by
  have st : ∀ b, Stab (N.v688623 ((Set.Ici a).indicator 1)) (m.up.step b) := fun b => w522434 (h b) _
  refine ⟨st, squeeze_zero (fun _ => w322504.w445682 _) (fun k => ?_)
    (by simpa using (up a).add (w807418 (-a)))⟩
  refine (w079682.w788968 (w611188 N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [N₀.w095933]
    refine (w919496.w473026 ?_ _).trans (w079682.w387477 _ _)
    rw [← N.w095933 a]
    exact w079682.w716544 (w606318 st k)
  · rw [w669519 N₀ a ha]
    refine (w919496.w473026 ?_ _).trans (w079682.w387477 _ _)
    rw [w082643, ← w079682.w116906 (m.w683415 k), ← w079682.w940004]
    exact (w079682.w716544 (w606318 (fun b => (Stab.v122109 _).v121055 (st b)) k)).trans
      (w079682.w883122 _ (w205713 N a))

theorem v755777.v688623 {N N₀ : w816164 M} (h : N.w746031 m.up) (up : m.w832109 N.up N₀.up)
    (w807418 : m.w832109 N.w807418 N₀.w807418) (f : ℝ → K) :
    m.v755777 (N.v688623 f) (N₀.v688623 f) := by
  by_cases hf : w481656 f
  swap
  · have z : ∀ C : w420018 ℝ (M.Sub Unit), w571012 C f = 0 := fun C =>
      (w932676 C).choose_spec.2.2.2.2 f hf
    rw [w816164.v688623, w816164.v688623, z, z]
    exact v755777.v665726
  have cl : w079682.v556251 fun f => m.v755777 (N.v688623 f) (N₀.v688623 f) :=
    { one := by rw [w816164.v688623, w816164.v688623, w165171, w165171]; exact v755777.v122109
      add := fun f g hf hg p q => by simpa only [w816164.v688623, w086005 hf hg] using p.add q
      mul := fun f g hf hg p q => by simpa only [w816164.v688623, w409202 hf hg] using p.mul q
      smul := fun c f hf p => by simpa only [w816164.v688623, w148283 c hf] using p.smul c
      lim := fun f g hf hg p lim => v755777.w878232 p (fun b => w522434 (h b) f)
        (w079682.w152476 _ hf hg lim) (w079682.w152476 _ hf hg lim) }
  refine cl.w084300
    ((Measure.countable_meas_level_set_pos (μ := N₀.up.v008408) measurable_id).dense_compl ℝ)
    (fun a ha => v755777.w306043 h up w807418 ?_) hf
  simpa [Set.setOf_eq_eq_singleton] using ha

private theorem v755777.w926360 (h : m.v755777 φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => w919496.v560712 (m.w552988 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => w919496.v560712 (L := M.Sub Unit) ((m.w552988 k S).v945542 (m.w403186 k φ))
      (S₀.v945542 φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => w919496.w678893 _ _) (fun k => (w919496.w654087 _
    ((m.w552988 k S).v945542 φ₀) _).trans (add_le_add (w322504.w902777 _ _ _)
    (w079682.w902777 _ _ _))) ?_
  simpa using (h.2.const_mul 2).add hS

theorem w832109.v791575 {u u₀ : (v879065 M)ˣ} (h : m.v755777 u.1 u₀.1) (h' : m.v755777 u⁻¹.1 u₀⁻¹.1)
    (hx : m.w832109 x x₀) :
    m.w832109 (w287216 u • x) (w287216 u₀ • x₀) := fun a => by
  simp only [w769543]
  refine (h.w926360 (hx a)).congr fun k => ?_
  rw [w107398, w082643, w079682.w510641 (w606318 h.1 k) (w606318 h'.1 k)]
  try rfl

theorem w552533 (h : m.v755777 φ φ₀) (hx : m.w832109 x x₀) (hy : m.w832109 y y₀)
    (s : w633124 φ x y c) :
    w633124 φ₀ x₀ y₀ c := fun a =>
  w919496.w313745 (h.w926360 (hx a)) (hy (a - c)) (.of_forall fun k =>
    (w079682.w043363 (w606318 h.1 k) _).trans (w883122 (s a)))

theorem w474705 (hx : m.w832109 x x₀) (hy : m.w832109 y y₀) (s : w623087 x y c) : w623087 x₀ y₀ c :=
  ⟨fun a => w919496.w313745 (hx a) (hy (a - c)) (.of_forall fun _ => w883122 (s.1 a)),
    fun a => w919496.w313745 (hy a) (hx (a - c)) (.of_forall fun _ => w883122 (s.2 a))⟩
end w816164

end w357961.w560388
