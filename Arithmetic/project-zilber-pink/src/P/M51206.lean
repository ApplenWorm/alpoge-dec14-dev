module
public import P.M63480
public import P.M86731
public import P.M19817
public import P.M88714
public import P.M92488
public import P.M98724
public import P.M66853
public import P.M03106
public import P.M44795
public import P.M59638

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w656129
variable (D : w656129 w c c₁ k κ w255117 w875734) {X : κ × Fin D.N → w131897 → w778835 w.D w875734}

theorem w945135 (p : v921748 L) (i : κ × Fin D.N) : w704569 (D.w586213 X p i) (X i) := by
  intro o o' h
  simp only [w586213, w027634, w170613, w178017.w623945, h]

theorem w226862 (i : κ × Fin D.N) : w704569 (D.w488433 X i) (X i) := by
  intro o o' h
  simp only [w488433, w027634, w170613, w178017.w623945, h]

theorem w189585 (p : v921748 L) : w704569 (fun o i => D.w586213 X p i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.w945135 p i o o' (congrFun h i)

theorem w305098 : w704569 (fun o i => D.w488433 X i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.w226862 i o o' (congrFun h i)

theorem w656206 (hX : w369767 fun o i => X i o) : (∀ i, w369767 (X i)) ∧ w380137 X := w834876.mp hX

theorem w964331 (hX : w369767 fun o i => X i o) (p : v921748 L) (i : κ × Fin D.N) : Loc (D.w586213 X p i) :=
  ((D.w656206 hX).1 i).1.w966344 (D.w945135 p i)

theorem w322651 (hX : w369767 fun o i => X i o) (p : v921748 L) : w380137 (D.w586213 X p) :=
  w883580.w380137.w318014 (D.w656206 hX).2 (D.w945135 p)

theorem w125019 (hX : w369767 fun o i => X i o) : Loc fun o i => D.w488433 X i o :=
  Loc.v361912 fun i => ((D.w656206 hX).1 i).1.w966344 (D.w226862 i)

open Classical in
theorem w493771 (hX : w369767 fun o i => X i o) (p : v921748 L) : w521195 (D.w637167 X p) := by
  unfold w637167
  split_ifs
  · exact w456370.w970876 w.tov166225 _ _ (D.w322651 hX p) (D.w964331 hX p)
  · exact (w386961 (D.w125019 hX)).smul _

open Classical in
theorem w403290 (hX : w369767 fun o i => X i o) (p : v921748 L) : v050344 (fun o i => X i o) (D.w637167 X p) := by
  unfold w637167
  split_ifs
  · exact (w456370.w703193 w.tov166225 _ _ (D.w964331 hX p)).mono (D.w189585 p)
  · exact w357961.w080701.w565168.w979112 ((w866599 (D.w125019 hX)).mono D.w305098) _

open Classical in
theorem w745098 (hX : w369767 fun o i => X i o) (p : v921748 L) : w950391 w.tov166225 (D.w637167 X p) := by
  unfold w637167
  split_ifs
  · exact w456370.w981644 w.tov166225 _ _ (D.w322651 hX p) (D.w964331 hX p)
  · exact (w690848 (D.w125019 hX)).smul _

theorem w651084 (hX : w369767 fun o i => X i o) :
    (D.w335949 X).v463997 = 0 ∧ w521195 (D.w335949 X) ∧ v050344 (fun o i => X i o) (D.w335949 X) :=
  ⟨(w386961 (D.w125019 hX)).v463997, w386961 (D.w125019 hX), (w866599 (D.w125019 hX)).mono D.w305098⟩


theorem w898361 : 1 ≤ D.g.β := (one_le_pow₀ D.w374580).trans D.w386130

theorem w788163 : (2 : ℝ) ≤ D.sc.T := by
  have h : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  exact h.trans D.w993878

theorem w545579 : 0 < D.g.β * D.sc.T := mul_pos (by linarith [D.w898361]) (by linarith [D.w788163])

theorem w619924 : Real.log (Fintype.card (w778835 w.D w875734)) ≤ D.z := by
  have h : Real.log (Fintype.card (w778835 w.D w875734)) = (Fintype.card w.D : ℝ) * Real.log w875734 := by
    show Real.log (Fintype.card (w.D → ZMod w875734)) = _
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  rw [h]; exact D.w664846

theorem w672183 : 0 ≤ D.z := by
  have h : (1 : ℝ) ≤ Fintype.card (w778835 w.D w875734) := by exact_mod_cast Fintype.card_pos
  exact (Real.log_nonneg h).trans D.w619924

open Classical in
theorem w880464 (hX : w369767 fun o i => X i o) {p : v921748 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    w225675 (D.w637167 X p) ≤ min (D.w037696 p) (D.g.β * D.sc.T) * Real.sqrt (Fintype.card κ * D.N * D.z) := by
  set m := min (D.w037696 p) (D.g.β * D.sc.T) with hm
  have hz := D.w672183
  have hcard : (Fintype.card (κ × Fin D.N) : ℝ) = Fintype.card κ * D.N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hA : 0 ≤ (Fintype.card κ : ℝ) * D.N * D.z := by positivity
  have hsq : (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
    rw [mul_pow, Real.sq_sqrt hA]
  have w674471 : ∀ i, H (X i) ≤ D.z := fun i => by
    rw [((D.w656206 hX).1 i).H]; exact D.w619924
  by_cases hP : p ∈ D.Ps
  · have hm0 : 0 ≤ m := le_min (by simp only [w037696, if_pos hP]; exact D.w509979 p) D.w545579.le
    have hs : ∀ i : κ × Fin D.N, ((D.s i.1 p).toNNReal : ℝ) ≤ m := fun i => by
      rw [Real.coe_toNNReal']
      refine max_le (le_min ?_ ?_) hm0
      · simp only [w037696, if_pos hP]; exact D.w042251 _ _
      · rcases D.w196681 i.1 p with h | h
        · rw [h]; exact D.w545579.le
        · exact h.2
    have key : w225675 (D.w637167 X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [w637167, if_pos hP]
      rw [w456370.w921500 w.tov166225 _ _ (D.w322651 hX p) (D.w964331 hX p)]
      calc ∑ i, ((D.s i.1 p).toNNReal : ℝ) ^ 2 * H (D.w586213 X p i)
          ≤ ∑ _i : κ × Fin D.N, m ^ 2 * D.z := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : H (D.w586213 X p i) ≤ D.z :=
              (w899499 ((D.w656206 hX).1 i).1 (D.w945135 p i)).trans (w674471 i)
            exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hs i) 2) h1 (w763856 _) (sq_nonneg _)
        _ = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by positivity) two_ne_zero).1 key
  · have hQ : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hP
    have ha₂ : 0 ≤ D.a₂ := (div_nonneg (by linarith [D.w898361]) (by linarith [D.w788163])).trans D.w232772
    have w681542 : m = D.a₂ := by
      simp only [hm, w037696, if_neg hP, if_pos hQ]; exact min_eq_left D.w628292
    have key : w225675 (D.w637167 X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [w637167, if_neg hP]
      rw [w903466.w889675, mul_pow, w335949, w761826 (D.w125019 hX), Real.coe_toNNReal _ ha₂, w681542]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc H (fun o i => D.w488433 X i o) ≤ H (fun o i => X i o) := w899499 (hX.1) D.w305098
        _ = (Fintype.card (κ × Fin D.N) : ℝ) * Real.log (Fintype.card (w778835 w.D w875734)) := by
            rw [hX.H, Fintype.card_fun, Nat.cast_pow, Real.log_pow]
        _ ≤ (Fintype.card (κ × Fin D.N) : ℝ) * D.z :=
            mul_le_mul_of_nonneg_left D.w619924 (Nat.cast_nonneg _)
        _ = Fintype.card κ * D.N * D.z := by rw [hcard]
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by rw [w681542]; positivity) two_ne_zero).1 key

open Classical in
theorem w466112 (hX : w369767 fun o i => X i o) :
    w.w606687 (D.ν X) ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * (min (D.w037696 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)) :=
  w227355 (D.w637167 X) _ fun p hp => by
    rw [w573395 (D.w493771 hX p).v463997]
    exact D.w880464 hX hp

open Classical in
theorem w672788 (hX : w369767 fun o i => X i o) {p : v921748 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    w381257 Finset.univ (fun i : κ × Fin D.N => (D.w392112 i.1 p).toNNReal • w851296 w.W (fun o =>
      (Ideal.Quotient.mk (D.w663594 p) (w.w623945 1 (fun o => w035907 (w255117 i.1) (X i o)) o),
        w847494 (D.Ω i.1) (w035907 (w255117 i.1) (X i o)), w625435 (w255117 i.1) (D.v' i.1) (X i o)))) = D.w637167 X p :=
  w469715.w294880 D hX hp

open Classical in
theorem w623035 (hX : w369767 fun o i => X i o) {p : v921748 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    w381257 Finset.univ (fun i : κ × Fin D.N => (D.w392112 i.1 p).toNNReal • w851296 w.W (fun o =>
      (Ideal.Quotient.mk (D.w663594 p) (w.w623945 D.σ (X i) o), w847494 (D.Ω i.1) (X i o), ()))) = D.w637167 X p :=
  w015655.w854401 D hX hp

open Classical in
theorem w303885 (hX : w369767 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * ∑ i : κ × Fin D.N, D.w392112 i.1 p * Real.log (Nat.card (D.w130799 i.1)) ≤
      w228578 (D.ν X) (w851296 w.W fun o i => w625435 (w255117 i.1) (D.v' i.1) (X i o)) +
        w228578 (D.ν X) (w851296 w.W fun o i => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o)) :=
  w455277.w405355 D hX

end w656129
end w883580.Field.v690086
