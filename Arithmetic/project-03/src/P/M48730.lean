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

theorem w373917 (z : ℝ) : Loc (w080701.v339805 z 0) := ⟨_, w080701.w131669 z 0⟩

theorem w801650 {z : ℝ} (hz : 0 ≤ z) : w514042 (w682678.map (w080701.v339805 z 0)) (w631431 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := w080701.w355114 (J := 0) le_rfl hz 0
  refine ciSup_le fun S => ?_
  have dep : DependsOn (fun ω => w080701.v339805 z 0 ω ∈ S) (I : Set v642603) := fun ω ω' e => by
    simp only [w080701.w736670.2 hI e]
  have card : ((w594725.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [w594725.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (w594725.box z : Set ℤ) ∩ S = ((w594725.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [map_measureReal_apply (w208564 (w373917 z)) MeasurableSet.of_discrete, w594725.w038145,
    w420807 (Finset.finite_toSet _), inter, Set.ncard_coe_finset, Set.ncard_coe_finset, card]
  have := h S
  rw [← w080701.w432888 dep] at this
  simpa [v780494, w594725.box, Set.preimage] using this

theorem w651118 (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → w131897 → ZMod q, (w369767 fun ω α => E α ω) ∧
    (0 ≤ z → (v780494 fun ω => ∃ α, E α ω ≠ (w080701.v339805 z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := w772196 (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := w016296.w534442 (q := q) (Z := fun _ : Unit => w080701.v339805 z 0) fun _ => w373917 z
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [w016296.w634907 (Z := fun ω => w080701.v339805 z 0 ω % (q : ℤ)) ((w373917 z).comp (· % (q : ℤ)))]
  refine (w460993 _ ((w631431 z).map (· % (q : ℤ))) _).trans ?_
  linarith [w016296.w512642 (w373917 z) (· % (q : ℤ)) (w631431 z), w801650 hz, w790946 z hq]

abbrev v066965 (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem w684300 {J : ℝ} (h : 3 ≤ Real.log J) : 0 < v066965 J ∧ v066965 J < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [v066965, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev w473136 (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev w631246 (A : v746865) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → w080701.w090445 (p := p) (A.res p) n (v066965 J) Λ

variable {A : v746865} (d : v622112 A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : w631246 A n J Λ)

open Classical in
def w076961 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ) (y : A.M.F) (w757149 : Finset ℕ) : Prop :=
  A.w152852 y ∧ y.v463997 = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * w080701.lo (v066965 J) l * w080701.v489123 (v066965 J) * z + Real.log J ^ C ∧
    (w757149.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * w473136 J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603), w369767 E →
      v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I → w080701.w631387 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
      dist (A.w420401 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev w927159 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, w080701.lo (v066965 J) l ^ 2 * w080701.v489123 (v066965 J)
abbrev w394330 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, w080701.lo (v066965 J) l * w080701.v489123 (v066965 J)

structure w556548 (b C : ℕ) (J : ℝ) (Λ : Finset ℝ) (ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n) : Prop where
  w865349 : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ w080701.v579514 (v066965 J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  w515110 : ∃ 𝒥 : w631246 A n J Λ, (∀ P h h', (𝒥 P h h').w576916 ∧ @ζ P = @w158275 _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ), C * Real.log J ≤ z → z ≤ 2 * J → w080701.v322820 J z L →
      ∃ y w757149, w076961 d 𝒥 C l j z L y w757149

structure w381683 (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n) (j : Fin n) (z : ℝ)
    (L : w131897 → ℤ) (y : A.M.F) (w757149 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.v463997| ≤ 4 * Real.log J ^ 2
  w354834 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  w057403 : (w757149.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * w473136 J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ w757149 →
    ∀ E : Unit → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun ω α => E α ω) →
    (v780494 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.w420401 P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) + √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : w131897 → ℤ} {y : A.M.F} {w757149 : Finset ℕ}

theorem w076961.w694196 (h : w076961 d 𝒥 C l j z L y w757149) : y.v804745 (Real.log J + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem w076961.v040221 (h : w076961 d 𝒥 C l j z L y w757149) (hL : Loc L) {P : Nat.Primes} (h₁ h₂) (hP : P.1 ∉ w757149)
    {E : Unit → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun ω α => E α ω)
    (hat : (v780494 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.w420401 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤ 2 * (Real.log J)⁻¹ ^ 5 := by
  have w745764 : w369767 (E ()) := (w080701.w834876.1 hE).1 ()
  obtain ⟨I, hI⟩ := w745764.1.v908891 hL
  have w544493 : DependsOn (E ()) (I : Set v642603) := fun _ _ e => congrArg Prod.fst (hI e)
  have w444354 : DependsOn L (I : Set v642603) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set v642603) := fun _ _ e => by simp only [w544493 e, w444354 e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I w745764 (w080701.w736670.1 w544493) (w080701.w736670.1 w444354) ?_
  rw [← w080701.w432888 dep]
  exact (w016296.w344807 fun ω hω => ⟨(), hω⟩).trans hat

open Classical in
theorem w042595 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) * (w080701.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (w080701.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, j'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single l (fun l' _ ne => by simp [ne.symm]) (by simp)]
  by_cases e : j' = j <;> simp [e]

theorem v351515 {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have u : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ t ^ b * (t + 2) by positivity)).le
  have w778835 : 2 * (t + 4) ≤ t ^ 3 := by nlinarith [mul_le_mul ht ht (by norm_num) (by linarith)]
  refine Nat.le_floor ?_
  push_cast
  calc (N : ℝ) * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ 2 * t ^ 2 * (t ^ b * (t + 4)) := by
        gcongr
        linarith
    _ = t ^ b * t ^ 2 * (2 * (t + 4)) := by ring
    _ ≤ t ^ b * t ^ 2 * t ^ 3 := by gcongr
    _ = t ^ (b + 5) := by ring

theorem w556548.w119324 {c : ℝ} (hA : d.w339979 c) {b : ℕ} {ζ} (h : w556548 d b C J Λ ζ) (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : w080701.v322820 J z L) : ∃ y w757149 err,
      (A.w152852 y ∧ w904492.w327685 y ⌊Real.log J ^ (b + 5)⌋₊) ∧ w381683 d c b C J (w927159 J Λ) ζ j z L y w757149 err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, w018422⟩ := w684300 ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ w080701.lo (v066965 J) l ∧ w080701.lo (v066965 J) l ≤ Real.log J ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.v807956
  choose y₀ w843214 lift using fun l => h l j z L hz hz' size
  choose y₁ fin w501155 ht₁ w305471 using fun l : Λ =>
    w665973 d (lift l).1 (lift l).w694196 (w080701.lo (v066965 J) l).toNNReal
  have coe : ∀ l : Λ, ((w080701.lo (v066965 J) l).toNNReal : ℝ) = w080701.lo (v066965 J) l := fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at w501155 ht₁
  set t := Real.log J
  have t₀ : 0 < t := by linarith
  have w886166 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have w982453 : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m := fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right w886166 hm))
  have range := v351515 ht b w886166
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, w061016, sum⟩ := w495990 d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (w501155 l).v558824 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion w843214, err, ⟨sum.fin, w061016.v558824 range⟩, ?_, sum.w354834, fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).v463997| ≤ 2 := fun l => by
      have := (w560912.w869930 (w352097.w136977 A) _ _).trans (w305471 l)
      rwa [w560912.w064075, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).v463997) Finset.univ, w982453 zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) * (w080701.lo (v066965 J) l ^ 2 * w080701.v489123 (v066965 J)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := w982453 (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => w080701.lo (v066965 J) l ^ 2 * w080701.v489123 (v066965 J)] at all
    have w194281 : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion w843214).card : ℝ) ≤ ∑ l, ((w843214 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((w982453 (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).w872667 E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (w080701.lo (v066965 J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).w952185 E u v hE
    have one : ∀ l : Λ, dist (A.w420401 P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((w080701.lo (v066965 J) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((v746865.w586893 P).dist_le_mul _ _).trans ((one_mul _).trans_le (w305471 l))
      have red := (lift l).v040221 hL h₁ h₂ (fun hb => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).w872667 E _ _ hE]
      rw [v746865.w817772] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [w903466.v039638, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have w316019 : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.w354834 P
      gcongr
    rw [(hζ P h₁ h₂).2, w158275, w042595]
    linarith [w982453 (by positivity) one]

end w357961.w075803.w700974
