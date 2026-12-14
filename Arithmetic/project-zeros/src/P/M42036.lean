module

public import P.M22798
public import P.M14906
public import P.M90437
public import P.M83736
public import P.M15734

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w169249 {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c) (ha : w733139 w sc c B m a)
    (ha' : w733139 w sc c B m a') (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    |w530770 (R.w293067 a q X) (R.w293067 a' q X) - w979548 m a a'| ≤ sc.e * sc.T ^ 2 := by
  apply w862178.w169249 R <;> assumption

theorem w353427 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) : w225675 (R.w293067 a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  apply w862178.w353427 R <;> assumption

theorem w999721 {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c) (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a')
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    dist (R.w293067 a q X) (R.w293067 a' q X) ^ 2 ≤ w060503 m a a' + sc.e * sc.T ^ 2 := by
  apply w862178.w999721 R <;> assumption

theorem w795979 {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c) (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a')
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    dist (R.w293067 a q X) (R.w293067 a' q X) ≤ √(w060503 m a a') + sc.e * sc.T ^ 2 := by
  apply w862178.w795979 R <;> assumption

theorem w830214 {m q : ℕ} [NeZero q] {a a' : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a')
    (w824370 : w733139 w sc c B m (a + a')) (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    dist (R.w293067 (a + a') q X) (R.w293067 a q X ⊞₂ R.w293067 a' q X) ≤ sc.e * sc.T ^ 2 := by
  apply w227720.w830214 R <;> assumption

theorem v638665 {m q : ℕ} [NeZero q] {a : w354910 L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (w372949 : w733139 w sc c B m (κ • a)) (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    dist (R.w293067 (κ • a) q X) (κ • R.w293067 a q X) ≤ sc.e * sc.T ^ 2 := by
  apply w227720.v638665 R <;> assumption

theorem w684553 {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → w354910 L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, w733139 w sc c B m (a i)) (hs : w733139 w sc c B m (∑ i, a i))
    (w998640 : ∀ s : Finset ν, w733139 w sc c B m (∑ i ∈ s, a i))
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    dist (R.w293067 (∑ i, a i) q X) (w381257 Finset.univ fun i => R.w293067 (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  apply w227720.w684553 R <;> assumption

theorem w389633 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (ha' : w733139 w sc c B m' a') (hq : w668408 w sc m q) (hq' : w668408 w sc m' q') {X : w131897 → w778835 w.D q}
    {X' : w131897 → w778835 w.D q'} (hX : w369767 X) (hX' : w369767 X') :
    -(sc.e * sc.T ^ 2) ≤ w530770 (R.w293067 a q X) (R.w293067 a' q' X') := by
  apply w874615.w389633 R <;> assumption

theorem w817524 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (w512847 : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ w530770 (R.w293067 a q X) (w851296 w.W Z) := by
  apply w874615.w817524 R <;> assumption

theorem w727510 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (w009678 : 2 ≤ c) (ha : w733139 w sc c B m a)
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    |w530770 (R.w293067 a q X) (w851296 w.W X) - w850857 m a| ≤ sc.e * sc.T ^ 2 := by
  apply w224956.w727510 R <;> assumption

theorem w390090 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) (w760178 : w036615) (hB : w225675 (w760178.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -w850857 m a - sc.e * sc.T ^ 2 ≤ w530770 (R.w293067 a q X) (w760178.v480196 w.W) := by
  apply w874615.w390090 R <;> assumption

theorem w113616 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) {Ω v : ℕ} (w480260 : q = Ω * v) (w976298 : w668408 w sc m Ω) :
    w530770 (R.w293067 a q X) (w851296 w.W fun o => w847494 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  apply w224956.w113616 R <;> assumption

end w920300.v476373
