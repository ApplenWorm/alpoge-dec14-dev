module

public import P.M95856
public import P.M09036
public import P.M90859
public import P.M31879
public import P.M94378
public import P.M62551
public import P.M74183
public import P.M68071
public import P.M37323

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w777362
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

instance w937798 (E : w541013 L) : Fact E.P.Prime := ⟨(E.p.1.P).prop⟩

theorem w509221 (E : w541013 L) {j r q : ℕ} (h : j ≤ r) (X : w131897 → w778835 E.w.D q) (ω : w131897) (c : E.w.D) :
    E.v163401 j X ω c = v040221 E.P j (E.v163401 r X ω c) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (Fact.out : E.P.Prime).ne_zero⟩
  simp only [w541013.v163401, w883580.Field.w909024, v040221]
  rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow _ h)]

def w493776 (E : w541013 L) {r : ℕ} (j : ℕ) (V : w131897 → w778835 E.w.D (E.P ^ r)) : w131897 → w778835 E.w.D (E.P ^ j) :=
  fun ω c => v040221 E.P j (V ω c)

theorem w326286 (E : w541013 L) {j r q : ℕ} (h : j ≤ r) (X : w131897 → w778835 E.w.D q) :
    E.v163401 j X = w493776 E j (E.v163401 r X) :=
  funext fun ω => funext fun c => w509221 E h X ω c

theorem w422600 (E : w541013 L) {j r : ℕ} (h : j ≤ r) (V : w131897 → w778835 E.w.D (E.P ^ r)) (ω ω' : w131897) :
    w493776 E j V ω = w493776 E j V ω' ↔ ∀ c, ∀ l < j, w117678 E.P l (V ω c) = w117678 E.P l (V ω' c) := by
  rw [funext_iff]
  exact forall_congr' fun c => w368836.w925359 h

def w841093 (E : w541013 L) {r : ℕ} (V : w131897 → w778835 E.w.D (E.P ^ r)) : Fin r × E.w.D → w131897 → ZMod E.P :=
  fun a ω => w117678 E.P (a.1 : ℕ) (V ω a.2)

theorem w254787 (E : w541013 L) {r : ℕ} {V : w131897 → w778835 E.w.D (E.P ^ r)} (hU : w369767 V) :
    w369767 fun ω a => w841093 E V a ω := by
  let f : w778835 E.w.D (E.P ^ r) → (Fin r × E.w.D → ZMod E.P) := fun v a => w117678 E.P (a.1 : ℕ) (v a.2)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v v' w573381 => funext fun c => w368836.w770522 fun i hi => ?_, ?_⟩
    · exact congrFun w573381 (⟨i, hi⟩, c)
    · simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, w883580.Field.w778835]
      rw [← pow_mul]
  exact w368836.w879404 hU hf

theorem w282318 (E : w541013 L) {j : ℕ} {Z : w131897 → w778835 E.w.D (E.P ^ j)} (h : Loc Z) :
    H Z ≤ (j : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  refine (w357961.w075803.w110713.w093035 h).trans (le_of_eq ?_)
  simp only [w883580.Field.w778835, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

def w400290 (E : w541013 L) (r j : ℕ) : Finset (Fin r × E.w.D) :=
  Finset.univ.filter fun a => (a.1 : ℕ) < j + 1

def w266143 (E : w541013 L) {r : ℕ} (σ : ℕ → ℝ) (V : w131897 → w778835 E.w.D (E.P ^ r)) : E.w.W.M.F :=
  w381257 (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • w851296 E.w.W (w493776 E (j + 1) V)

theorem w696200 (E : w541013 L) (σ : ℕ → ℝ) {r q : ℕ} (X : w131897 → w778835 E.w.D q) :
    E.v911147 σ r X = w266143 E σ (E.v163401 r X) := by
  unfold w541013.v911147 w266143
  refine w368836.w660159 fun j hj => ?_
  rw [w326286 E (Nat.succ_le_of_lt (Finset.mem_range.1 hj)) X]

theorem w006627 (E : w541013 L) {r : ℕ} (σ : ℕ → ℝ) {V : w131897 → w778835 E.w.D (E.P ^ r)}
    (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hU : w369767 V) :
    w225675 (w266143 E σ V) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
  have : E.w.W.IsDense := w883580.Field.Ext.w175832 E.w.toExt
  have w887369 := w254787 E hU
  obtain ⟨w639430, hI⟩ := w834876.1 w887369
  have hx : ∀ a, w521195 (w851296 E.w.W (w841093 E V a)) ∧ v050344 (w841093 E V a) (w851296 E.w.W (w841093 E V a)) :=
    fun a => ⟨w386961 (w639430 a).1, w866599 (w639430 a).1⟩
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 hI hx
  have hF : ∀ j < r, w851296 E.w.W (w493776 E (j + 1) V) = w381257 (w400290 E r j) fun a => w851296 E.w.W (w841093 E V a) := by
    intro j hj
    refine w845605 w887369 _ fun ω ω' => ?_
    rw [w422600 E (Nat.succ_le_of_lt hj) V ω ω']
    simp only [w400290, Finset.mem_filter, Finset.mem_univ, true_and, w841093]
    constructor
    · intro h a ha
      exact h a.2 a.1 ha
    · intro h c l hl
      exact h (⟨l, by omega⟩, c) hl
  have hK : ∀ j ∈ Finset.range r, w851296 E.w.W (w493776 E (j + 1) V) ∈ 𝒦 := by
    intro j hj
    rw [hF j (Finset.mem_range.1 hj)]
    exact (w368836.w734597 w209780).w381257 fun a _ => hmem a
  have hloc : ∀ j, Loc (w493776 E j V) := fun j => Loc.comp hU.1 (fun v c => v040221 E.P j (v c))
  have w990265 : ∀ a b, a ≤ b → b < r → w704569 (w493776 E (a + 1) V) (w493776 E (b + 1) V) := by
    intro a b hab hb ω ω' hω
    have e := (w422600 E (by omega : b + 1 ≤ r) V ω ω').1 hω
    exact (w422600 E (by omega : a + 1 ≤ r) V ω ω').2 fun c l hl => e c l (by omega)
  have hip : ∀ a ∈ Finset.range r, ∀ b ∈ Finset.range r,
      w530770 (w851296 E.w.W (w493776 E (a + 1) V)) (w851296 E.w.W (w493776 E (b + 1) V)) ≤
        ((min a b + 1 : ℕ) : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    rcases le_total a b with hab | hab
    · rw [w044525, w040912 (hloc (b + 1)) (w990265 a b hab hb), min_eq_left hab]
      exact w282318 E (hloc _)
    · rw [w040912 (hloc (a + 1)) (w990265 b a hab ha), min_eq_right hab]
      exact w282318 E (hloc _)
  unfold w266143
  rw [w449324 w209780 _ _ _ hK]
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) * (((σ b - σ (b + 1)).toNNReal : ℝ≥0) : ℝ) *
          w530770 (w851296 E.w.W (w493776 E (a + 1) V)) (w851296 E.w.W (w493776 E (b + 1) V))
      ≤ ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
          (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) *
            (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        rw [hΔ, hΔ, mul_assoc _ _ (Fintype.card E.w.D * Real.log (E.P : ℝ))]
        exact mul_le_mul_of_nonneg_left (hip a ha b hb)
          (mul_nonneg (sub_nonneg.2 (hσ (Nat.le_succ a))) (sub_nonneg.2 (hσ (Nat.le_succ b))))
    _ = Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
        rw [← w938161 σ r h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

end w920300.w541013.w777362

end
