module

public import P.M22798
public import P.M71056
public import P.M02951
public import P.M00967
public import P.M77683
public import P.M44242
public import P.M79979
public import P.M42796
public import P.M87564
public import P.M44901
public import P.M19182
import P.M01645
import P.M53389
import P.M68164
import P.M44414

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w772829
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

def w905098 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m :=
  fun j => Sum.elim (fun i => e (Sum.inl i, j.2) + σ i * e (Sum.inr i, j.2)) (fun i => e (Sum.inr i, j.2)) j.1

def w337278 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → w131897 → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → w131897 → ZMod m :=
  fun j o => w905098 σ (fun j' => E j' o) j

theorem w557229 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    w905098 (-σ) (w905098 σ e) = e := by
  funext j
  obtain ⟨j, τ⟩ := j
  rcases j with i | i
  · simp only [w905098, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    ring
  · simp only [w905098, Sum.elim_inr]

def w120196 {ν : Type} {m : ℕ} (σ : ν → ZMod m) :
    ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) ≃ ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) where
  toFun := w905098 σ
  invFun := w905098 (-σ)
  left_inv := w557229 σ
  right_inv e := by simpa using w557229 (-σ) e

def v632250 {ν : Type} (q q' : ν → ℕ) : ν ⊕ ν → ℕ := Sum.elim q q'

instance w508897 {ν : Type} (q q' : ν → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] :
    ∀ j, NeZero (v632250 q q' j)
  | Sum.inl i => (inferInstance : NeZero (q i))
  | Sum.inr i => (inferInstance : NeZero (q' i))

def v993887 {D : Type} {ν : Type} {q q' : ν → ℕ} (X : ∀ i, w131897 → w778835 D (q i)) (Y : ∀ i, w131897 → w778835 D (q' i)) :
    ∀ j, w131897 → w778835 D (v632250 q q' j)
  | Sum.inl i => X i
  | Sum.inr i => Y i

open Classical in
theorem w453697 (w : w883580.Field.v690086.w178017 L) {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν : Type} [Fintype ν] {A : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ j, w849085 n (A j))
    (hle : ∀ i τ k μ, A (Sum.inl i, τ) k μ ≤ A (Sum.inr i, τ) k μ)
    {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o j => E j o)
    (σ : ν → ZMod ((P : ℕ) ^ n)) :
    (w381257 Finset.univ fun j => w.v886128.v439092 P n (A j) (w337278 σ E j)) =
      w381257 Finset.univ fun j => w.v886128.v439092 P n (A j) (E j) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [w178017.v439092, dif_neg h7]
  change w.v886128.v896483 P n A (w337278 σ E) = w.v886128.v896483 P n A E
  rw [w178017.w190463 _ P h7, w178017.w190463 _ P h7]
  congr 1
  have w713276 : ∀ p : ν × (L ≃ₐ[ℚ] L),
      ((Sum.inl p.1, p.2) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inr p.1, p.2) := fun p h => by simp at h
  let H : Finset (ν × (L ≃ₐ[ℚ] L)) → (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n) :=
    fun T j o => Sum.elim (fun i => if (i, j.2) ∈ T then E (Sum.inl i, j.2) o + σ i * E (Sum.inr i, j.2) o
      else E (Sum.inl i, j.2) o) (fun i => E (Sum.inr i, j.2) o) j.1
  have step : ∀ (T : Finset (ν × (L ≃ₐ[ℚ] L))) (p : ν × (L ≃ₐ[ℚ] L)), p ∉ T →
      H (insert p T) = w026286 (H T) (Sum.inl p.1, p.2) (Sum.inr p.1, p.2) (σ p.1) := by
    intro T p hp
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i
    · by_cases h : (i, τ) = p
      · subst h
        simp [H, w026286, hp]
      · have h' : ((Sum.inl i, τ) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inl p.1, p.2) := by
          intro he
          apply h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at he
          exact Prod.ext he.1 he.2
        simp [H, w026286, Function.update_apply, h', h]
    · simp [H, w026286, Function.update_apply]
  have key : ∀ T : Finset (ν × (L ≃ₐ[ℚ] L)), (w369767 fun o j => H T j o) ∧
      Cone.v896483 (w.v886128.sys P h7) n A (fun o j => H T j o) = Cone.v896483 (w.v886128.sys P h7) n A fun o j => E j o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by
        funext j o
        obtain ⟨j, τ⟩ := j
        rcases j with i | i <;> simp [H]
      rw [h0]
      exact ⟨hE, rfl⟩
    | @insert p T hpT ih =>
      rw [step T p hpT]
      refine ⟨w883580.w572385.w440379 ih.1 (w713276 p) (σ p.1), ?_⟩
      rw [← ih.2]
      have w500537 : ∀ m, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ),
          A (Sum.inl p.1, p.2) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (Sum.inr p.1, p.2) m μ :=
        fun m μ _ => by simpa using hle p.1 p.2 m μ
      have w800729 := Cone.w682671 (w.v886128.sys P h7) hA (w713276 p) (0 : Fin 2) w500537 1 (σ p.1) ih.1
      rw [← w800729]
      congr 1
      funext o j
      by_cases hj : j = (Sum.inl p.1, p.2)
      · subst hj; simp [w026286]
      · simp [w026286, Function.update_apply, hj]
  have w264725 : w337278 σ E = H Finset.univ := by
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i <;> simp [H, w337278, w905098]
  rw [w264725]
  exact (key Finset.univ).2

theorem w907081 (w : w883580.Field.v690086.w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} {ε δ : ℝ}
    {ν : Type} [Fintype ν] [DecidableEq ν] {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)}
    {V W V' : ν → w131897 → 𝓞 L} (hE : w.w356504 P n ε E (Sum.elim V W)) (s : ν → 𝓞 L)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : ∀ i, v780494 (fun o => V' i o ≠ V i o + s i * W i o) ≤ δ) :
    w.w356504 P n (δ + 2 * ε) (w337278 (fun i => w.w293067 P n (s i)) E) (Sum.elim V' W) := by
  classical
  unfold w883580.Field.v690086.w178017.w356504 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  refine ⟨?_, fun α τ' => ?_⟩
  · have hU' : w369767 (fun o j => E j o) := by convert hU
    convert w357961.w080701.w063112.w523873      hU' (w120196 fun i => w.w293067 P n (s i)) <;> rfl
  · rcases α with i | i
    · have w925897 : τ' • s i = s i := by
        rcases hs i with h1 | h1 <;> rw [h1]
        · exact smul_one τ'
        · rw [smul_neg, smul_one]
      have h0 := hpr (Sum.inl i) τ'
      have h1 := hpr (Sum.inr i) τ'
      simp only [Sum.elim_inl, Sum.elim_inr] at h0 h1 ⊢
      have hsub : {o | w337278 (fun i => w.w293067 P n (s i)) E (Sum.inl i, τ') o ≠ w.w293067 P n (τ' • V' i o)} ⊆
          ({o | E (Sum.inl i, τ') o ≠ w.w293067 P n (τ' • V i o)} ∪ {o | E (Sum.inr i, τ') o ≠ w.w293067 P n (τ' • W i o)}) ∪
            {o | V' i o ≠ V i o + s i * W i o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, w951878⟩ := hn
        simp only [w337278, w905098, Sum.elim_inl]
        rw [e0, e1, w951878, smul_add, smul_mul', w925897, map_add, w.w305434 hP]
      calc v780494 (fun o => w337278 (fun i => w.w293067 P n (s i)) E (Sum.inl i, τ') o ≠ w.w293067 P n (τ' • V' i o))
          ≤ w682678.real (({o | E (Sum.inl i, τ') o ≠ w.w293067 P n (τ' • V i o)} ∪
              {o | E (Sum.inr i, τ') o ≠ w.w293067 P n (τ' • W i o)}) ∪ {o | V' i o ≠ V i o + s i * W i o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ (h i))
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr (Sum.inr i) τ'
      have hε : 0 ≤ ε := le_trans measureReal_nonneg h1
      have hδ : 0 ≤ δ := le_trans measureReal_nonneg (h i)
      simp only [Sum.elim_inr] at h1 ⊢
      have w800729 : ∀ o, w337278 (fun i => w.w293067 P n (s i)) E (Sum.inr i, τ') o = E (Sum.inr i, τ') o := fun o => by
        simp only [w337278, w905098, Sum.elim_inr]
      simp only [w800729]
      linarith

theorem w719642 {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, w131897 → w778835 D (q i)} {Y : ∀ i, w131897 → w778835 D (q' i)}
    (h : w369767 (v908891 (fun o i => X i o) (fun o i => Y i o))) : w369767 fun o j => v993887 X Y j o := by
  have h' := w357961.w080701.w063112.w523873 h
    (Equiv.sumPiEquivProdPi fun j => w778835 D (v632250 q q' j)).symm
  convert h' using 1
  funext o j
  rcases j with i | i <;> rfl

theorem w309675 {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, w131897 → w778835 D (q i)} {Y : ∀ i, w131897 → w778835 D (q' i)}
    (h : w369767 fun o j => v993887 X Y j o) (j : ν ⊕ ν) : w369767 (v993887 X Y j) :=
  w357961.w080701.w063112.w812984 (E := v993887 X Y j) (E' := fun o (k : {k // k ≠ j}) => v993887 X Y k o)
    (w357961.w080701.w063112.w523873 h (Equiv.piSplitAt j _))

theorem w159672 {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a a' : ν → w354910 L} (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T)
    (ha : ∀ i, w733139 w sc c B m (a i)) (ha' : ∀ i, w733139 w sc c B m (a' i)) (hq : ∀ i, w668408 w sc m (q i))
    (hq' : ∀ i, w668408 w sc m (q' i)) {X : ∀ i, w131897 → w778835 w.D (q i)} {Y : ∀ i, w131897 → w778835 w.D (q' i)}
    (hXY : w369767 (v908891 (fun o i => X i o) (fun o i => Y i o))) :
    w.w937997 (w816080.depth sc m) (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => Sum.elim a a' p.1 p.2)
      (Sum.elim (fun i => w.w623945 1 (X i)) fun i => w.w623945 1 (Y i))
      ((w381257 Finset.univ fun i => R.w293067 (a i) (q i) (X i)) ⊞₂ w381257 Finset.univ fun i => R.w293067 (a' i) (q' i) (Y i)) := by
  classical
  have hU := w719642 hXY
  have w141772 : ∀ j, w369767 (v993887 X Y j) := w309675 hU
  have haS : ∀ j, w733139 w sc c B m (Sum.elim a a' j) := fun j => by
    rcases j with i | i
    exacts [ha i, ha' i]
  have w569101 : ∀ j, w668408 w sc m (v632250 q q' j) := fun j => by
    rcases j with i | i
    exacts [hq i, hq' i]
  have hT : (Fintype.card (ν ⊕ ν) : ℝ) ≤ sc.T := by
    rw [Fintype.card_sum]
    push_cast
    linarith
  have h := R.w973593 (ν := ν ⊕ ν) m (Sum.elim a a') (v632250 q q') (v993887 X Y) (fun _ => 1) hT haS w569101 w141772
    (fun _ => le_rfl)
  have w054073 : (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) p.1 • Sum.elim a a' p.1 p.2) =
      fun p => Sum.elim a a' p.1 p.2 := by
    funext p
    exact one_smul _ _
  have w329077 : (fun j => w.w623945 1 (v993887 X Y j)) = Sum.elim (fun i => w.w623945 1 (X i)) fun i => w.w623945 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  have w046396 : (w381257 Finset.univ fun j => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) j •
      R.w293067 (Sum.elim a a' j) (v632250 q q' j) (v993887 X Y j)) =
      (w381257 Finset.univ fun i => R.w293067 (a i) (q i) (X i)) ⊞₂ w381257 Finset.univ fun i => R.w293067 (a' i) (q' i) (Y i) := by
    simp only [one_smul]
    exact w920300.v476373.w490051 hU _ (fun j => R.w252960 _ (haS j) (w569101 j) (w141772 j))
      (fun j => R.fix _ (haS j) (w569101 j) (w141772 j))
  rw [w054073, w329077, w046396] at h
  exact h

theorem w526637 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → w354910 L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, w733139 w sc c B m (a i)) (ha' : ∀ i, w733139 w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, w668408 w sc m (q i)) (hq' : ∀ i, w668408 w sc m (q' i))
    (hq'' : ∀ i, w668408 w sc m (q'' i)) {X : ∀ i, w131897 → w778835 w.D (q i)} {Y : ∀ i, w131897 → w778835 w.D (q' i)}
    {X' : ∀ i, w131897 → w778835 w.D (q'' i)} (hXY : w369767 (v908891 (fun o i => X i o) (fun o i => Y i o)))
    (w559208 : w369767 (v908891 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, v780494 (fun o => w.w623945 1 (X' i) o ≠ w.w623945 1 (X i) o + s i * w.w623945 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((w381257 Finset.univ fun i => R.w293067 (a i) (q'' i) (X' i)) ⊞₂ w381257 Finset.univ fun i => R.w293067 (a' i) (q' i) (Y i))
      ((w381257 Finset.univ fun i => R.w293067 (a i) (q i) (X i)) ⊞₂ w381257 Finset.univ fun i => R.w293067 (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ν with w221587 | ⟨⟨i₀⟩⟩
  ·
    have h0 : ∀ f : ν → w.W.M.F, w381257 Finset.univ f = 0 := fun f => by
      rw [Finset.univ_eq_empty]
      unfold w381257
      simp
    simp only [h0, dist_self]
    exact mul_nonneg (le_of_lt sc.w126749) (sq_nonneg _)
  obtain ⟨hm1, hmn, g, w080981, -, -⟩ := ha i₀
  have w007926 : (w816080.depth sc m).n = m := w816080.w495889 hm1 hmn
  have hx := w159672 R hν ha ha' hq'' hq' w559208
  have hx' := w159672 R hν ha ha' hq hq' hXY
  obtain ⟨⟨⟨-, w665466⟩, -, -, w874779, w691213, -⟩, -, w223238, w916902⟩ := w080981
  have w660186 : w.w231743 sc.ω := w883580.Field.v690086.w178017.w183439.w131364 w w223238
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w718289 : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w336675 : 1 ≤ w.w809109 := w110546.trans w718289
  have hT : 100 ≤ sc.T := sc.w487912
  have w798550 : w.w809109 ≤ sc.T := (le_self_pow₀ w336675 (by norm_num : (10 : ℕ) ≠ 0)).trans w916902
  have h32 : 32 * w.w809109 ≤ sc.T := by
    rcases le_or_gt w.w809109 2 with h2 | h2
    · linarith
    · have w004267 : (2 : ℝ) ^ 9 ≤ w.w809109 ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have w754179 : w.w809109 ^ 10 = w.w809109 * w.w809109 ^ 9 := by ring
      nlinarith
  have w857782 : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ w857782 hc0).trans w874779
  have w814361 : 0 < g.β := by linarith
  have w320978 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ w320978 hc0).trans w691213
  have w206306 : 1 ≤ sc.lo := w320978.trans hlo
  have hτ : 0 < sc.τ := sc.w282656
  have w607208 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right w665466 w814361.le
    rwa [inv_mul_cancel₀ w814361.ne'] at this
  have w589451 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.w809109) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have w694113 : w.w809109 ≤ sc.τ * g.β * w.w809109 := le_mul_of_one_le_left (by linarith) w607208
    linarith
  have w820612 : Loc (fun _ : w131897 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have w152520 : H (fun _ : w131897 => ()) ≤ (w816080.depth sc m).T ^ 2 := by
    have : H (fun _ : w131897 => ()) = 0 := by simp [H, v780494]
    rw [this]
    positivity
  have key := w315057 (sd := w816080.depth sc m) w798550 w660186 hx hx' w820612 w820612 w152520 w152520
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [w903466.v720974, w903466.w360789] at key
    calc _ ≤ 0 + (w816080.depth sc m).e * (w816080.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.w467740 := w660186 hP
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have w597482 : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans w768970
  have w022361 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 m
  have w857546 : 0 ≤ sc.Y ^ m := pow_nonneg w597482 m
  set Q : ℕ := ⌈sc.Y ^ m * sc.lo⌉₊ with w880091
  have w546741 : sc.Y ^ m * sc.lo ≤ (Q : ℝ) := Nat.le_ceil _
  have w227398 : ∀ j, Q ≤ v632250 q q' j := fun j => by
    rcases j with i | i
    · exact Nat.ceil_le.2 (hq i).1
    · exact Nat.ceil_le.2 (hq' i).1
  have w261234 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m * sc.lo := w022361.trans (le_mul_of_one_le_right w857546 w206306)
  have hPQ : (P : ℕ) ^ (w816080.depth sc m).n ≤ Q := by
    rw [w007926]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      exact w261234.trans w546741
    exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.prop.one_lt.le)
  have w332728 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ / 32 := by
    rw [div_le_iff₀ w332728, w007926]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left w022361 (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right w589451 w857546
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * (Q : ℝ) := mul_le_mul_of_nonneg_left w546741 (by positivity)
  obtain ⟨E', w745764⟩ := w.w715382 hSp (w816080.depth sc m).n (ν := ν ⊕ ν) (q := v632250 q q') Q hPQ w227398
    (v993887 X Y) (w719642 hXY)
  have w329077 : (fun j => w.w623945 1 (v993887 X Y j)) = Sum.elim (fun i => w.w623945 1 (X i)) fun i => w.w623945 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  rw [w329077] at w745764
  have hE := w907081 w hSp w745764 s hs h
  have hA : ∀ j : (ν ⊕ ν) × (L ≃ₐ[ℚ] L), w849085 (w816080.depth sc m).n (Sum.elim a a' j.1 j.2) := by
    rintro ⟨j, τ⟩
    rw [w007926]
    rcases j with i | i
    · obtain ⟨-, -, g, -, -, hon⟩ := ha i
      exact (hon τ).1
    · obtain ⟨-, -, g, -, -, hon⟩ := ha' i
      exact (hon τ).1
  refine ⟨w337278 (fun i => w.w293067 P (w816080.depth sc m).n (s i)) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨w745764.1, fun α τ => (w745764.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := w453697 w (A := fun j => Sum.elim a a' j.1 j.2) (E := E') hA
    (fun i τ k μ => hle i τ k μ) (by convert w745764.1) (fun i => w.w293067 P (w816080.depth sc m).n (s i))
  simp only [hcone, dist_self, le_refl]

end w920300.v476373.w772829
