import P.M17789
import P.M19756
import P.M21430
import P.M79862
import P.M87397

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem w622940 (hs : w554842 K dep τ) :
    w180949 (fun β : w036615 dep => w766202 K dep τ (β, false))
      fun β => (.inr (β, true) : w028244 K dep) :=
  ⟨fun _ _ e => congrArg Prod.fst (w779453 hs e),
    fun β β' => w390043 (K := K) β β' (w183528 K τ (G.w036615.v153197 β))⟩

omit [DecidableEq ι] in
private theorem w695656 (hs : w554842 K dep τ) (ω : ι → ℝ≥0) (β : w036615 dep)
    (hω : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)) :
    (fun j => (w507064 K dep τ + w745136 K dep τ ω) (w766202 K dep τ (β, false), j)) =
      fun j => (w507064 K dep τ + w745136 K dep τ ω) (.inr (β, true), j) := by
  funext j
  simp only [Pi.add_apply, w368437 hs, (w361908 ω).1]
  simp [w507064, w745136, w520435, hω]

namespace w319818
variable {R : w348423 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem w484897 (h : K.w919035) (hs : w554842 K dep τ)
    (hg : w319818 R q m) (ω : ι → ℝ≥0) (z : ι → ℤ) (g : w354531) (hz : ∀ l, ω l ≠ τ l → z l = 0)
    (hoff : w587580 (w982874 g R.Z) (w975189 (w521337 K dep τ z) R.Z) K.π) :
    Real.log (q : ℕ) * dist (g • R.w368079 q m ω) (R.w368079 q m ω) ≤
      K.w717789 10 * K.J := by
  have w474264 := h.w823120 (i := 60) (by norm_num)
  have hQ (j : ℕ) : 100 ≤ K.Q ^ (j + 1) := by
    simpa using h.w811410 (i := 0) (j := j + 1) j.succ_pos
  have hw := R.w595336.w502595 h (R.w801304 ω) (le_trans (by norm_num) (hQ 59))
  have w731111 := (hw.smul h g R.w024166.1).w606910 (i := 99) h hoff
  have w735764 := (w444176.w469295 _ _ _ _ _ _ _
    (w622940 hs) fun β => ?_).1 w731111
  · have w887369 := (w444176.w977628 h (Z' := R.Z) g R.w024166 (fun x => (w006251 h x).2)
      (w525460 h hs).1).2.1
    have hd := w735764.w890664 h w887369 hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.w717789 60 := by
      have := (abs_le.1 hd.1).2
      rw [hd.2.2.2.2, sub_zero] at this
      linarith
    have w040236 : dist (g • R.w368079 q m ω) (R.w368079 q m ω) ≤ m * (7 * K.w717789 60) := by
      unfold w348423.w368079
      rw [← (A.w504797 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 v887503.o).1]
      refine ((A.pl q).w995829 _ _).trans ?_
      rw [w058570.w527087, ← w058570.v050755, w903466.v039638, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm : m * Real.log (q : ℕ) ≤ K.w861225 := hg.hi.trans (sub_le_self _ h.w169921.1)
    have w776187 := h.w057182 (i := 10) (j := 73) (by norm_num)
    calc Real.log (q : ℕ) * dist (g • R.w368079 q m ω) (R.w368079 q m ω)
        ≤ (m * Real.log (q : ℕ)) * (7 * K.w717789 60) := by
          nlinarith [mul_le_mul_of_nonneg_left w040236 w463900]
      _ ≤ K.w861225 * (7 * K.w717789 60) := by gcongr
      _ = 7 * (K.w717789 73 * K.J) := by rw [mul_left_comm, K.w760867]
      _ ≤ K.w717789 10 * K.J := by nlinarith [h.w705503, h.w978070 73]
  · by_cases hω : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
    · exact .inr fun l => (congrArg (w499190 · l) (w695656 hs ω β hω)).le
    · exact .inl (hz _ hω)

end w319818

theorem w444176.w141924.w839287 (h : K.w141924) (hs : w554842 K dep τ)
    (w867326 : List (ι → ℝ≥0)) (M : ℤ) (w965095 : w867326.length ≤ K.Q) (hM : M ≠ 0)
    (w625586 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ a : v235887 K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ w867326, (∀ l, ω l = τ l ∨ ω l = 0) → a.w655499 ω := by
  have hu := h.w322204
  obtain ⟨R⟩ := h.w801601 hs
  obtain ⟨q, m, hg, hdvd, w597636⟩ := h.w156698 hs R w867326 M w965095 hM w625586
  obtain ⟨w354342, move, w399197, hoff⟩ := hg.w292467 hu hs
  have w938749 (β : w036615 dep) : w719274 K dep (w766202 K dep τ (β, true)) + K.w544112 ≤
      w719274 K dep (w766202 K dep τ (β, false)) := by
    have htop := (w614258 hs (G.w036615.v153197 β)).2.1
    have : 0 ≤ (w183528 K τ (G.w036615.v153197 β) : ℝ) * K.w861225 := by
      have := hu.w026634; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.w705503; positivity
    change K.w544112 + K.w544112 ≤ w719274 K dep (w473205 K dep β (w183528 K τ (G.w036615.v153197 β)))
    rw [w197139 β htop]
    linarith [hu.w169921.2.2.2.1]
  refine ⟨⟨q, R.v922057 q m, R.v761929, w719274 K dep ∘ w766202 K dep τ,
    fun l => m * w183528 K τ l, move, hg.mem, ((A.pl q).w453492 _ 0).2.1, R.w495615,
    fun _ => w006251 hu _, w938749, w354342, w399197, fun z hz => (hoff z hz).2, hg.w667249 hu hs,
    hg.w230475 hu hs, hg.w153483 hu hs, hg.w981697 hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.w368079 q m ω, ((A.pl q).w453492 _ 0).2.1, hg.w813668 hu hs ω hτ (w597636 ω hω),
      fun z hz w465981 => hg.w484897 hu hs ω z _ w465981 (hoff z hz).1⟩⟩

end w403962.w816080
