module
public import P.M44762
public import P.M57676
public import P.M94857
public import P.M08120
public import P.M52070
public import P.M13513
public import P.M81169
public import P.M67268

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

theorem w196528 : MeasurableSet (v383305 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (w925589 (p := p)).1.1

theorem w136054 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : w727035 p (w883580.v036057 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨hf.indicator w196528, ⟨B, ?_⟩⟩, fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self (v383305 p) f μ).trans (hB μ)

abbrev w750049 (a : ℕ → ℝ → ℝ≥0) (p m : ℕ) : ℝ → ℝ≥0 := w883580.v036057 p (a m - a (m + 1))

theorem w041343 (ha : w849085 n a) (m : ℕ) : w727035 p (w750049 a p m) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact w136054 ((hm m).sub (hm (m + 1))) ⟨B, fun μ => tsub_le_self.trans (hB m μ)⟩

theorem w039053 (ha : w849085 n a) (m : ℕ) : w727035 p (w883580.v036057 p (a m)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact w136054 (hm m) ⟨B, hB m⟩

theorem w364825 : w255659 S n a E = w381257 (Finset.range n) fun m => S.G (w750049 a p m) n (m + 1) E := rfl

theorem w161081 : w848504 {x | Cone (S.w083519 n E) x} :=
  ⟨Cone.zero, fun c _ hx => Cone.smul c hx, fun _ hx _ hy => Cone.box hx hy⟩

theorem w906188 (ha : w849085 n a) {m : ℕ} (hm : m < n) : Cone (S.w083519 n E) (S.G (w750049 a p m) n (m + 1) E) :=
  Cone.gen (Or.inl ⟨_, _, w041343 ha m, hm, rfl⟩)

theorem w673802 (ha : w849085 n a) : Cone (S.w083519 n E) (w255659 S n a E) := by
  rw [w364825]
  exact (w161081 S).w381257 fun m hm => w906188 S ha (Finset.mem_range.1 hm)

abbrev w751685 (S : w911996 D) (n : ℕ) (E : w131897 → ZMod (p ^ n)) : Set W.M.F := {x | Cone (S.w083519 n E) x}

theorem w213686 (ha : w849085 n a) (hb : w849085 n b) (m : ℕ) : w750049 (a + b) p m = w750049 a p m + w750049 b p m := by
  funext μ
  simp only [w750049, w883580.v036057, Pi.add_apply]
  by_cases h : μ ∈ v383305 p
  · simp only [Set.indicator_of_mem h, Pi.sub_apply, Pi.add_apply]
    exact (tsub_add_tsub_comm (ha.2.2.1 m μ) (hb.2.2.1 m μ)).symm
  · simp [Set.indicator_of_notMem h]

theorem w211894 (t : ℝ≥0) (m : ℕ) : w750049 (t • a) p m = t • w750049 a p m := by
  funext μ
  simp only [w750049, w883580.v036057, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases h : μ ∈ v383305 p
  · simp [Set.indicator_of_mem h, mul_tsub]
  · simp [Set.indicator_of_notMem h]

theorem w526209 (j : ℕ) (hj : j ≤ n) (hE : w369767 E) : S.G 0 n j E = 0 := by
  have h := S.w501587 (w727035.v665726 (p := p)) 0 hj hE
  simpa using h

theorem w990707 (X : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (X i - X n) = ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (X m - X (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ Finset.range n, (X i - X (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) + n * (X n - X (n + 1)) := by
      rw [Finset.sum_congr rfl fun i _ => (show X i - X (n + 1) = (X i - X n) + (X n - X (n + 1)) by ring),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h, ih]
    push_cast
    ring

theorem w652374 (X Y : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
        (((min m m' : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y m' - Y (m' + 1))) =
      ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ m ∈ Finset.range n, (((min m n : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y n - Y (n + 1))) =
        (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) := by
      rw [w990707, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_left (Finset.mem_range.1 hm).le]
      ring
    have h2 : ∑ m' ∈ Finset.range n, (((min n m' : ℕ) : ℝ) + 1) * ((X n - X (n + 1)) * (Y m' - Y (m' + 1))) =
        (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) := by
      rw [w990707, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_right (Finset.mem_range.1 hm).le]
      ring
    have h3 : ∑ i ∈ Finset.range n, (X i - X (n + 1)) * (Y i - Y (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) + (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) +
          (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) + n * ((X n - X (n + 1)) * (Y n - Y (n + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [show (n : ℝ) * ((X n - X (n + 1)) * (Y n - Y (n + 1))) =
        ∑ _i ∈ Finset.range n, ((X n - X (n + 1)) * (Y n - Y (n + 1))) by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    conv_lhs => simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ, h3]
    rw [ih, h1, h2, min_self]
    push_cast
    ring

theorem v817523 {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) (w099946 p) := by
  have := w485894.v425929 (m := w099946 p) w478601.w388431 (h.mul h')
  simpa using this

theorem w698045 {γ : ℝ → ℝ≥0} (h : w485894 p γ) : Integrable (fun μ => (γ μ : ℝ)) (w099946 p) :=
  w485894.v425929 (m := w099946 p) w478601.w388431 h

theorem w774555 (ha : w849085 n a) (m : ℕ) (μ : ℝ) :
    (w750049 a p m μ : ℝ) = (w883580.v036057 p (a m) μ : ℝ) - w883580.v036057 p (a (m + 1)) μ := by
  simp only [w750049, w883580.v036057]
  by_cases h : μ ∈ v383305 p
  · simp [Set.indicator_of_mem h, NNReal.coe_sub (ha.2.2.1 m μ)]
  · simp [Set.indicator_of_notMem h]

theorem w343229 (ha : w849085 n a) (μ : ℝ) : w883580.v036057 p (a n) μ = 0 := by
  simp [ha.2.2.2 n le_rfl, w883580.v036057]

theorem w447364 {γ : ℝ → ℝ≥0} {j : ℕ} (w418518 : Measurable γ) (w341837 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B)
    (hj : j ≤ n) : w849085 n (w398937 j γ) := by
  obtain ⟨B, hB⟩ := w341837
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold w398937; split_ifs
    · exact w418518
    · exact measurable_const
  · unfold w398937; split_ifs
    · exact hB μ
    · exact bot_le
  · unfold w398937; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · exact bot_le
    · exact le_rfl
  · unfold w398937; rw [if_neg (by omega)]

theorem w917591 (γ : ℝ → ℝ≥0) (k m : ℕ) :
    w750049 (w398937 (k + 1) γ) p m = if m = k then w883580.v036057 p γ else 0 := by
  funext μ
  simp only [w750049, w883580.v036057, w398937]
  by_cases w062960 : m = k
  · subst w062960; simp
  · rcases Nat.lt_or_gt_of_ne w062960 with h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg w062960]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg w062960]; simp

end w883580.Cone
