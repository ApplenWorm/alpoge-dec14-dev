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

private theorem w354497 (m : w816164 M) (k : ℕ) (i : ℤ) : (m.w683415 k).π i = m.v780494 2 k i :=
  (m.w931247 two_ne_zero k).choose_spec.1 i
private theorem w428317 (m : w816164 M) (k : ℕ) (i : ℤ) : (m.w683415 k).v494659 i = m.up.step (i / 2 ^ k) := by
  simpa [w683415] using (m.w931247 two_ne_zero k).choose_spec.2.2.1 i
private theorem w858774 (m : w816164 M) (k : ℕ) (i : ℤ) : (m.w683415 k).v269580 i ≤ m.w807418.step (-(i / 2 ^ k)) := by
  have lt : (m.w683415 k).v269580 i = _ := (m.w931247 two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.w807418.anti (by simpa using hb.le))
private theorem w606318 (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) : Stab φ ((m.w683415 k).v494659 i) :=
  w428317 m k i ▸ h _
private theorem w130626 (h : m.w911999 S) (k : ℕ) (i : ℤ) : Stab ((m.w683415 k).π i) S := w354497 m k i ▸ w522434 h _
private theorem w082643 (m : w816164 M) (k : ℕ) (φ : v879065 M) : m.w403186 k φ = w079682.w403186 (m.w683415 k) φ := rfl
private theorem w107398 (m : w816164 M) (k : ℕ) (S : M.Sub Unit) : m.w552988 k S = w079682.w552988 (m.w683415 k) S := rfl

theorem w883122 (h : S ≤ T) : m.w552988 k S ≤ m.w552988 k T := w079682.w883122 (m.w683415 k) h
theorem w306747 (S : M.Sub Unit) : w322504.w553964 (m.w552988 k S) = w322504.w553964 S := w079682.w306747 (m.w683415 k) S
theorem w835283 (h : m.w911999 S) : m.w552988 k S = S := w079682.w835283 (w130626 h k)
theorem w610656 (h : ∀ a, Stab φ (m.up.step a)) (h' : ∀ a, Stab ψ (m.up.step a)) :
    m.w403186 k (φ * ψ) = m.w403186 k φ * m.w403186 k ψ := w079682.w610656 (w606318 h k) (w606318 h' k)
theorem w043363 (h : ∀ a, Stab φ (m.up.step a)) (S : M.Sub Unit) :
    (m.w552988 k S).v945542 (m.w403186 k φ) ≤ m.w552988 k (S.v945542 φ) := w079682.w043363 (w606318 h k) S

theorem v755777.v122109 : m.v755777 1 1 :=
  ⟨fun _ => Stab.v122109 _, by simp [w082643, w079682.w116906, w322504.w794152.2 rfl]⟩

private theorem v755777.v665726 : m.v755777 0 0 :=
  ⟨fun _ => Stab.v665726 _, by simp [w082643, w079682.w888148, w322504.w794152.2 rfl]⟩

theorem v755777.mul (h : m.v755777 φ φ₀) (h' : m.v755777 ψ w652736) : m.v755777 (φ * ψ) (φ₀ * w652736) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => w322504.w445682 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.w403186 k φ * m.w403186 k ψ - φ₀ * w652736 = (m.w403186 k φ - φ₀) * m.w403186 k ψ + φ₀ * (m.w403186 k ψ - w652736) := by
    noncomm_ring
  rw [w610656 h.1 h'.1, split]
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

private theorem v755777.w878232 {a a₀ : ℕ → v879065 M} (h : ∀ n, m.v755777 (a n) (a₀ n)) (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => w322504.v857391 (a n - φ)) atTop (𝓝 0))
    (w285976 : Tendsto (fun n => w322504.v857391 (a₀ n - φ₀)) atTop (𝓝 0)) : m.v755777 φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (w322504.w445682 _), fun ε hε => ?_⟩⟩
  have w364845 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const w364845).and (w285976.eventually_lt_const w364845)).exists
  filter_upwards [(h n).2.eventually_lt_const w364845] with k hk
  have small : w322504.v857391 (m.w403186 k φ - m.w403186 k (a n)) ≤ w322504.v857391 (a n - φ) := by
    rw [w079682.w828040, w082643, w082643, ← w079682.w940004]
    exact w079682.w340235 (w606318 (fun b => ((h n).1 b).v121055 (hφ b)) k)
  linarith [w079682.w744529 (m.w403186 k φ) (m.w403186 k (a n)) φ₀, w079682.w744529 (m.w403186 k (a n)) (a₀ n) φ₀]

theorem w832109.w574338 (h : m.w746031 x) : m.w832109 x x := fun a => by
  simpa only [w835283 (h a), w919496.w445792] using tendsto_const_nhds

private theorem w515097 (h : m.w746031 x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.w552988 k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.w683415 k).v494659 i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [w428317, ← e]
    exact w560912.w570824 _ _ _ _
  have keep := w130626 (m.w224517.w867545 h m.w224517.w472739 (a + i / 2 ^ k)) k i
  have w807418 := ((m.w683415 k).w746417 (lt_add_one i)).trans (w858774 m k _)
  refine (le_inf ((v747052.Sub.w316784 _ up).trans keep) ((w291878 _ _).trans w807418)).trans ?_
  refine (w560912.w570824 _ _ _ _).trans (le_of_eq ?_)
  rw [m.w224517.w527326 h]
  congr 1
  push_cast
  ring

private theorem w339146 (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have w484530 : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (w484530.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ w694147.w630051 anti

theorem w832109.w607196 (h : m.w746031 x₀) (law : x.v008408 = x₀.v008408) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.w832109 x x₀ := by
  intro a
  have lim := ((w339146 x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => w919496.w678893 _ _) (fun k => ?_) lim
  have len : val (m.w552988 k (x.step a)) = val (x₀.step a) :=
    (w306747 _).trans (by rw [← w322504.w230914, ← w560912.w212221, law, w560912.w212221])
  have w881442 := w919496.w654087 (m.w552988 k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [w919496.w217093 (w515097 h e k a), w919496.w640794 (x₀.step (a - _)),
    w919496.w217093 (x₀.anti (sub_le_self a (by positivity))), len] at w881442
  linarith

section w992271
variable (N : w816164 M) (a : ℝ)
private theorem w755880 : w481656 ((Set.Ici a).indicator (1 : ℝ → K)) := .v371112 measurableSet_Ici
private theorem w821586 : w481656 ((Set.Iio a).indicator (1 : ℝ → K)) := .v371112 measurableSet_Iio

private theorem w611188 :
    N.v688623 ((Set.Ici a).indicator 1) * N.v688623 ((Set.Ici a).indicator 1) = N.v688623 ((Set.Ici a).indicator 1) := by
  rw [v688623, ← w409202 (w755880 a) (w755880 a), ← Set.inter_indicator_one, Set.inter_self]

private theorem w205713 : v825352 (1 - N.v688623 ((Set.Ici a).indicator 1)) ≤ N.w807418.step (-a) := by
  have compl : 1 - N.v688623 ((Set.Ici a).indicator 1) = N.v688623 ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', v688623, v688623, ← w086005 (w755880 a) (w821586 a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, w165171]
  rw [compl, ← N.w114777, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, v688623, w409202 (.v371112 measurableSet_Iic) (w821586 a)]
  exact w675749 _ _

private theorem w669519 (ha : N.up.v008408 {a} = 0) :
    v825352 (1 - N.v688623 ((Set.Ici a).indicator 1)) = N.w807418.step (-a) := by
  refine w322504.w481802 (w205713 N a) ?_
  have idem : IsCompl (v825352 _) (v825352 _) := v747052.Sub.w551292 (w611188 N a)
  have add := w322504.w472516 idem
  rw [w095933] at add
  linarith [w322504.w472516 (N.w224517.v538817 ha)]
end w992271

private theorem v755777.w306043 {N N₀ : w816164 M} (h : N.w746031 m.up) (up : m.w832109 N.up N₀.up) (w807418 : m.w832109 N.w807418 N₀.w807418)
    {a : ℝ} (ha : N₀.up.v008408 {a} = 0) :
    m.v755777 (N.v688623 ((Set.Ici a).indicator 1)) (N₀.v688623 ((Set.Ici a).indicator 1)) := by
  have w006465 := fun b => w522434 (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨w006465, squeeze_zero (fun _ => w322504.w445682 _) (fun k => ?_) (by simpa using (up a).add (w807418 (-a)))⟩
  refine (w079682.w788968 (w611188 N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [w095933, ← N.w095933]
    exact (w919496.w473026 (w079682.w716544 (w606318 w006465 k)) _).trans (w079682.w387477 _ _)
  · rw [w669519 N₀ a ha, w082643, ← w079682.w116906 (m.w683415 k), ← w079682.w940004]
    refine (w919496.w473026 ?_ _).trans (w079682.w387477 _ _)
    exact (w079682.w716544 (w606318 (fun b => (Stab.v122109 _).v121055 (w006465 b)) k)).trans
      (w883122 (w205713 N a))

theorem v755777.v688623 {N N₀ : w816164 M} (h : N.w746031 m.up) (up : m.w832109 N.up N₀.up) (w807418 : m.w832109 N.w807418 N₀.w807418) (f : ℝ → K) :
    m.v755777 (N.v688623 f) (N₀.v688623 f) := by
  by_cases hf : w481656 f
  · have closed : w079682.v556251 fun f : ℝ → K => m.v755777 (w571012 N.v205952 f) (w571012 N₀.v205952 f) :=
      { one := by simpa only [w165171] using v755777.v122109
        add := fun f g hf hg p q => by simpa only [w086005 hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [w409202 hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [w148283 c hf] using p.smul c
        lim := fun f g hf hg p lim => v755777.w878232 p (fun b => w522434 (h b) f)
          (w079682.w152476 _ hf hg lim) (w079682.w152476 _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.v008408 {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.w084300 (atoms.dense_compl ℝ) (fun a ha => v755777.w306043 h up w807418 (by simpa using ha)) hf
  · have zero : ∀ n : w816164 M, n.v688623 f = 0 := fun n => (w932676 n.v205952).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact v755777.v665726

private theorem v755777.w926360 (h : m.v755777 φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => w919496.v560712 (m.w552988 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => w919496.v560712 (L := M.Sub Unit) ((m.w552988 k S).v945542 (m.w403186 k φ)) (S₀.v945542 φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => w919496.w678893 _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (w919496.w654087 _ ((m.w552988 k S).v945542 φ₀) _).trans (add_le_add ?_ (w079682.w902777 _ _ _))
  simpa using w322504.w902777 (m.w403186 k φ) φ₀ (m.w552988 k S)

theorem w832109.v791575 {u u₀ : (v879065 M)ˣ} (h : m.v755777 u.1 u₀.1) (h' : m.v755777 u⁻¹.1 u₀⁻¹.1) (hx : m.w832109 x x₀) :
    m.w832109 (w287216 u • x) (w287216 u₀ • x₀) := fun a =>
  (h.w926360 (hx a)).congr fun k => by
    rw [w769543, w769543, w107398, w107398, w082643,
      w079682.w510641 (w606318 h.1 k) (w606318 h'.1 k)]

theorem w552533 (h : m.v755777 φ φ₀) (hx : m.w832109 x x₀) (hy : m.w832109 y y₀) (s : w633124 φ x y c) :
    w633124 φ₀ x₀ y₀ c := fun a =>
  w919496.w313745 (h.w926360 (hx a)) (hy (a - c))
    (.of_forall fun _ => (w043363 h.1 _).trans (w883122 (s a)))

theorem w474705 (hx : m.w832109 x x₀) (hy : m.w832109 y y₀) (s : w623087 x y c) : w623087 x₀ y₀ c :=
  ⟨fun a => w919496.w313745 (hx a) (hy (a - c)) (.of_forall fun _ => w883122 (s.1 a)),
    fun a => w919496.w313745 (hy a) (hx (a - c)) (.of_forall fun _ => w883122 (s.2 a))⟩
end w816164

end w357961.w560388
