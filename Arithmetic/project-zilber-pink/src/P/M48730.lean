module

public import P.M46990
public import P.M89833
public import P.M84161
public import P.M43777
public import P.M61577
import P.M66599

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w700974
open w903466

theorem w373917 (z : ℝ) : Loc (w080701.v339805 z 0) := by
  exact ⟨_, w080701.w131669 z 0⟩
theorem w801650 {z : ℝ} (hz : 0 ≤ z) : w514042 (w682678.map (w080701.v339805 z 0)) (w631431 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := w080701.w355114 (J := 0) le_rfl hz 0
  have hm := w208564 (w373917 z)
  refine w517245 fun A => ?_
  have e := h A
  have c : (↑(w594725.box z) ∩ A : Set ℤ) = ↑((w594725.box z).filter (· ∈ A)) :=
    by ext; simp
  rw [inv_zero, zero_pow (by norm_num), abs_nonpos_iff, sub_eq_zero,
    ← w080701.w432888 (I := I) (A := fun ω => w080701.v339805 z 0 ω ∈ A)
      fun x y hxy => by beta_reduce; rw [w080701.w736670.2 hI hxy]] at e
  rw [map_measureReal_apply hm (.of_discrete), add_zero, w594725.w038145,
    w420807 (Finset.finite_toSet _), c, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine e.le.trans_eq ?_
  congr 1
  have := Int.floor_nonneg.2 (Real.exp_pos z).le
  rw [w594725.box, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; ring
theorem w651118 (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → w131897 → ZMod q,
    (w369767 fun ω α => E α ω) ∧
    (0 ≤ z → (v780494 fun ω => ∃ α, E α ω ≠ (w080701.v339805 z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  obtain ⟨E, hE, hpr⟩ := w016296.w534442 (σ := Unit) (q := q) fun _ => w373917 z
  refine ⟨E, hE, fun hz => hpr.trans ?_⟩
  have hq : 1 ≤ q := NeZero.one_le
  have := w772196 (u := q) (by exact_mod_cast hq)
  have hm := w208564 (w373917 z)
  have e : (w682678.map fun ω (_ : Unit) => w080701.v339805 z 0 ω) =
      (w682678.map (w080701.v339805 z 0)).map fun x (_ : Unit) => x :=
    (Measure.map_map (Measurable.of_eval fun _ => measurable_id) hm).symm
  have law : w514042 (w682678.map fun ω (_ : Unit) => w080701.v339805 z 0 ω)
      (Measure.pi fun _ => w631431 z) ≤ 0 := by
    rw [e, ← w594725.w969044]
    exact (w095889 _ _ _).trans (w801650 hz)
  have := w059237 (fun _ : Unit => z) (fun _ => q) fun _ => hq
  simp only [Fintype.sum_unique] at this
  linarith [w016296.w537913 (σ := Unit) (fun _ => w373917 z) (fun _ => (q : ℤ))
    (fun _ => by exact_mod_cast hq)
    (Measure.pi fun _ => w631431 z), w790946 z hq]

abbrev v066965 (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem w684300 {J : ℝ} (h : 3 ≤ Real.log J) : 0 < v066965 J ∧ v066965 J < 1 / 4 := by
  have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h
  have h0 := inv_pos.2 (by linarith : (0 : ℝ) < Real.log J)
  exact ⟨pow_pos h0 2, by nlinarith⟩
abbrev w473136 (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev w631246 (A : v746865) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → w080701.w090445 (p := p) (A.res p) n
    (v066965 J) Λ

variable {A : v746865} (d : v622112 A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : w631246 A n J Λ)

open Classical in
def w076961 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ) (y : A.M.F) (w757149 : Finset ℕ) : Prop :=
  A.w152852 y ∧ y.v463997 = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * w080701.lo (v066965 J) l * w080701.v489123 (v066965 J) * z +
      Real.log J ^ C ∧
    (w757149.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * w473136 J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603), w369767 E →
      v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I → w080701.w631387 I (fun ω => E ω ≠ L ω) ≤
        J⁻¹ ^ 4 →
      dist (A.w420401 p y) ((𝒥 p h h').comb (fun _ : Unit => E)
          fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev w927159 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, w080701.lo (v066965 J) l ^ 2 * w080701.v489123 (v066965 J)
abbrev w394330 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, w080701.lo (v066965 J) l * w080701.v489123 (v066965 J)

structure w556548 (b C : ℕ) (J : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n) : Prop where
  w865349 : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ w080701.v579514 (v066965 J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  w515110 : ∃ 𝒥 : w631246 A n J Λ, (∀ P h h', (𝒥 P h h').w576916 ∧ @ζ P = @w158275 _ _ _ _ _ _ _
    (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ),
      C * Real.log J ≤ z → z ≤ 2 * J → w080701.v322820 J z L →
      ∃ y w757149, w076961 d 𝒥 C l j z L y w757149

structure w381683 (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : w131897 → ℤ) (y : A.M.F) (w757149 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.v463997| ≤ 4 * Real.log J ^ 2
  w354834 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  w057403 : (w757149.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * w473136 J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ w757149 →
    ∀ E : Unit → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun ω α => E α ω) →
    (v780494 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.w420401 P y)
      (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) +
        √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : w131897 → ℤ} {y : A.M.F} {w757149 : Finset ℕ}

theorem w076961.w694196 (h : w076961 d 𝒥 C l j z L y w757149) : y.v804745 (Real.log J + 2) := by
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← h.2.2.2.1]; exact y.anti ha
  · rw [← h.2.2.1]; exact y.anti ha.le
open Classical in
theorem w076961.v040221 (h : w076961 d 𝒥 C l j z L y w757149) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ w757149)
    {E : Unit → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun ω α => E α ω)
    (hat : (v780494 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.w420401 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
      2 * (Real.log J)⁻¹ ^ 5 := by
  have w400209 : w369767 (E ()) := w080701.w063112.w523873 hE (Equiv.funUnique Unit _)
  obtain ⟨I, hI, hI'⟩ := w080701.w063112.w334028 w400209.1 hL
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I w400209 (w080701.w736670.1 hI)
    (w080701.w736670.1 hI') ?_
  rw [← w080701.w432888 (A := fun ω => E () ω ≠ (L ω : ZMod _))
    (I := I) fun x y hxy => by beta_reduce; rw [hI hxy, hI' hxy]]
  exact (w016296.w344807 fun ω hω => ⟨(), hω⟩).trans hat
open Classical in
theorem w042595 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) *
      (w080701.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (w080701.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then
        (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, i⟩
  simp [Pi.single_apply, Finset.sum_apply, ite_and]
theorem v351515 {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have w846707 : (0 : ℝ) ≤ t := by linarith
  have hb : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have h3 : 2 * t + 8 ≤ t ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht)) w846707]
  apply Nat.le_floor
  push_cast
  rw [pow_add]
  nlinarith [mul_le_mul hN (add_le_add_right (Nat.ceil_lt_add_one
      (mul_nonneg (pow_nonneg w846707 b) (by linarith : (0 : ℝ) ≤ t + 2))).le 1) (by positivity)
        (by positivity),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg t) (zero_le_one.trans hb)),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 hb)]
theorem w556548.w119324 {c : ℝ} (hA : d.w339979 c) {b : ℕ} {ζ} (h : w556548 d b C J Λ ζ)
    (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : w080701.v322820 J z L) : ∃ y w757149 err,
      (A.w152852 y ∧ w904492.w327685 y ⌊Real.log J ^ (b + 5)⌋₊) ∧ w381683 d c b C J (w927159 J Λ) ζ j z L y
        w757149 err := by
  obtain ⟨𝒥, w117811, lifts⟩ := h.w515110
  choose y w757149 hy using fun l : Λ => lifts l j z L hz hz' size
  have t0 : (0 : ℝ) < Real.log J := by linarith [h.w865349]
  have hη := w684300 h.w865349
  have c0 := mul_nonneg zero_le_two hA.nonneg
  have w343697 : 0 ≤ 2 * (Real.log J)⁻¹ ^ 5 := mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.2 t0.le) 5)
  have lam : ∀ l : Λ, 0 ≤ w080701.lo (v066965 J) l ∧ w080701.lo (v066965 J) l ≤ Real.log J ^ b :=
    fun l =>
    ⟨mul_nonneg (h.mem l l.2).1.le (by linarith [hη.2]),
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hη.1]) (h.mem l l.2).1.le) (h.mem l l.2).2⟩
  set t : Λ → ℝ≥0 := fun l => (w080701.lo (v066965 J) l).toNNReal
  have ht : ∀ l, (t l : ℝ) = w080701.lo (v066965 J) l := fun l => Real.coe_toNNReal _ (lam l).1
  choose y' w197121 w821584 w452373 w982714 using fun l => w665973 d (hy l).1 (hy l).w694196 (t l)
  have hcard : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * Real.log J ^ 2 := by simpa using h.card
  have hs := v351515 h.w865349 b hcard
  have hρ := Nat.floor_le (pow_nonneg t0.le (b + 5))
  obtain ⟨Y, err, w369714, hY⟩ := w495990 d y' hA
    (Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith [h.w865349]))) w197121
      (fun l => (w821584 l).mono
      (Nat.add_le_add_right (Nat.ceil_mono (by
        rw [ht]; exact mul_le_mul_of_nonneg_right (lam l).2 (by linarith))) 1)) Finset.univ hs
  refine ⟨Y, Finset.univ.biUnion w757149, err, ⟨hY.fin, w369714.mono hs⟩, ?_, hY.w354834, fun T => ?_,
    ?_, ?_⟩
  ·
    have e : ∀ l, |(y' l).v463997| ≤ 2 := fun l => by
      simpa [w560912.w064075, (hy l).2.1] using
        (w560912.w869930 (w352097.w136977 A) (y' l) (t l • y l)).trans (w982714 l)
    have := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => e l)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    rw [hY.mean]; linarith
  ·
    have hD : ∀ l : Λ, d.D (y' l) ≤ (1 + 3 / √(Real.log J)) * (j + 1) *
        (w080701.lo (v066965 J) l ^ 2 * w080701.v489123 (v066965 J)) * z + Real.log J ^ b * Real.log J ^ C :=
      fun l => by
        have := (w452373 l).trans (mul_le_mul_of_nonneg_left (hy l).2.2.2.2.1 (t l).2)
        rw [ht] at this
        linarith [mul_le_mul_of_nonneg_right (lam l).2 (pow_nonneg t0.le C)]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hD l
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => w080701.lo (v066965 J) l ^ 2 * w080701.v489123 (v066965 J)] at s
    rw [w927159]
    linarith [hY.height T, mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg t0.le b) (pow_nonneg t0.le C)),
      mul_le_mul hcard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hρ 2) c0)
        (mul_nonneg c0 (sq_nonneg _)) (by positivity)]
  ·
    have e : Real.log J ^ 2 * ((Real.log J)⁻¹ ^ 5 * w473136 J) = (Real.log J)⁻¹ ^ 3 * w473136 J := by
      rw [← mul_assoc, show 5 = 2 + 3 from rfl, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ t0.ne',
        one_pow, one_mul]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (hy l).2.2.2.2.2.1
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le (s := Finset.univ) (t := w757149))
    push_cast at this
    linarith [mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg (inv_nonneg.2 t0.le) 5) (Nat.cast_nonneg (w473136 J)))]
  ·
    intro P h₁ h₂ hP E hE hat
    have hl : ∀ l : Λ, dist (A.w420401 P (y' l)) ((𝒥 P h₁ h₂).comb E (t l • fun q : Unit × Λ × Fin n =>
        if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤ 2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) :=
          fun l => by
      have e := mul_le_mul_of_nonneg_left ((hy l).v040221 size.v807956 h₁ h₂
        (fun h => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h⟩)) hE hat) (t l).coe_nonneg
      rw [← w903466.v039638] at e
      have e' : dist (A.w420401 P (y' l)) (t l • A.w420401 P (y l)) ≤ 2 := by
        rw [← v746865.w817772]
        exact ((v746865.w586893 (P := P)).dist_le_mul _ _).trans (by simpa using w982714 l)
      rw [(𝒥 P h₁ h₂).w872667 E _ _ hE]
      have := (dist_triangle _ _ _).trans (add_le_add e' e)
      rw [ht] at this
      linarith [mul_le_mul_of_nonneg_right (lam l).2 w343697]
    rw [(w117811 P h₁ h₂).2]; unfold w158275; rw [w042595]
    refine (hY.red P ((𝒥 P h₁ h₂).comb E) _ (by simpa using (𝒥 P h₁ h₂).w872667 E 0 0 hE)
      fun u v => (𝒥 P h₁ h₂).w952185 E u v hE).trans ((add_le_add
        (Finset.sum_le_sum fun l _ => hl l)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 8)) (hY.w354834 P)))
            (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg (add_nonneg zero_le_two
      (mul_nonneg (pow_nonneg t0.le b) w343697)) (Real.sqrt_nonneg _))
end w357961.w075803.w700974
