module
public import P.M62837
public import P.M93467
public import P.M69799
public import P.M02695
public import P.M43925

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace w009483
open Polynomial NumberField

section Dom
variable {L : Type} [Field L] [NumberField L]

def v441415 (H : ℝ) (N : ℕ) (p : L[X]) : Prop := ∀ n, house (p.coeff n) ≤ H ^ N * (N.choose n : ℝ)

theorem w732444 : house (1 : L) = 1 := by
  calc house (1 : L) = house ((1 : L) ^ 0) := by rw [pow_zero]
    _ = 1 := by rw [house_pow, pow_zero]

theorem w995605 : house (0 : L) = 0 := by
  have := house_nat_mul (0 : L) 0
  simpa using this

theorem w017584 (H : ℝ) : v441415 H 0 (1 : L[X]) := by
  intro n
  rcases n with _ | n
  · simp [w732444]
  · simp [coeff_one, w995605]

theorem w292453 {H : ℝ} (hH : 0 ≤ H) {a b : ℕ} {p q : L[X]} (hp : v441415 H a p) (hq : v441415 H b q) :
    v441415 H (a + b) (p * q) := by
  intro n
  rw [coeff_mul]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, house (p.coeff x.1 * q.coeff x.2)
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (H ^ a * (a.choose x.1 : ℝ)) * (H ^ b * (b.choose x.2 : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => (house_mul_le _ _).trans ?_
        exact mul_le_mul (hp _) (hq _) (house_nonneg _) (by positivity)
    _ = H ^ (a + b) * ((a + b).choose n : ℝ) := by
        rw [Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum, pow_add]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast
        ring

theorem w053486 {H : ℝ} (hH : 0 ≤ H) {a : ℕ} {p : L[X]} (m : ℕ) (hp : v441415 H a p) : v441415 H (m * a) (p ^ m) := by
  induction m with
  | zero => simpa using w017584 (L := L) H
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w292453 hH ih hp

theorem w969419 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (a : ι → ℕ) (f : ι → L[X])
    (hf : ∀ i ∈ s, v441415 H (a i) (f i)) : v441415 H (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w017584 (L := L) H
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w292453 hH (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem w374377 {H : ℝ} {x : L × L} (h1 : house x.1 ≤ H) (h2 : house x.2 ≤ H) : v441415 H 1 (w883580.w206463 x) := by
  intro n
  rcases n with _ | _ | n
  · simpa [w883580.w206463, coeff_C] using h2
  · simpa [w883580.w206463, coeff_C, coeff_X] using h1
  · simp [w883580.w206463, coeff_C, coeff_X, w995605, Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]

theorem w195527 {H : ℝ} (hH : 0 ≤ H) {N : ℕ} {p : L[X]} (hp : v441415 H N p) (n : ℕ) :
    house (p.coeff n) ≤ (2 * H) ^ N := by
  refine (hp n).trans ?_
  rw [mul_pow, mul_comm ((2 : ℝ) ^ N)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH N)
  exact_mod_cast Nat.choose_le_two_pow N n

end Dom

section w769482
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

def w420566 (E : h.w555175 k) (v : Fin k) (a : Fin 2) : 𝓞 L × 𝓞 L := (E.w858857 v a 0, E.w858857 v a 1)

def w609941 (E : h.w555175 k) (s : Fin k → ℕ) (e : ℕ) :
    Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L) := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, w883580.w206463 (w420566 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (w883580.w668045.w429289 s e (w420566 E) p).coeff r) c

theorem w254167 (E : h.w555175 k) (v : Fin k) (a b : Fin 2) : E.g v a b = algebraMap (𝓞 L) L (E.w858857 v a b) := by
  rw [E.cast v]
  rfl

theorem w936353 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R × R) :
    (w883580.w206463 x).map f = w883580.w206463 (f x.1, f x.2) := by
  simp [w883580.w206463]

theorem w843449 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Fin k → ℕ) (e : ℕ)
    (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) :
    (w883580.w668045.w429289 s e q p).map f = w883580.w668045.w429289 s e (fun v a => (f (q v a).1, f (q v a).2)) p := by
  simp only [w883580.w668045.w429289, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, w936353]

theorem w332874 (E : h.w555175 k) :
    w569962.w842134.w390915 E = fun v a => (algebraMap (𝓞 L) L (w420566 E v a).1, algebraMap (𝓞 L) L (w420566 E v a).2) := by
  funext v a
  simp only [w569962.w842134.w390915, w420566, w254167]

theorem w267522 (E : h.w555175 k) (s : Fin k → ℕ) (e : ℕ) :
    toF (w609941 E s e) = w569962.w842134.w375952 E s e := by
  ext r c
  rcases c with j | p
  · show algebraMap (𝓞 L) L (((∏ v, w883580.w206463 (w420566 E v 0) ^ s v) * X ^ (j : ℕ)).coeff r) =
      (w569962.w842134.w882052 E s * X ^ (j : ℕ)).coeff r
    rw [← Polynomial.coeff_map, w569962.w842134.w798856, w332874]
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, w936353, Polynomial.map_X]
  · show algebraMap (𝓞 L) L ((w883580.w668045.w429289 s e (w420566 E) p).coeff r) =
      (w883580.w668045.w429289 s e (w569962.w842134.w390915 E) p).coeff r
    rw [← Polynomial.coeff_map, w843449, w332874]

theorem w193991 (E : h.w555175 k) {s : Fin k → ℕ} {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (r : Fin (e + ∑ v, s v)) (c : Fin e ⊕ (Σ v, Fin (s v))) :
    house (w569962.w842134.w375952 E s e r c) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
  have w152520 : (0 : ℝ) ≤ E.H := Nat.cast_nonneg _
  have w021917 : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have w745081 : ∀ v a, v441415 (E.H : ℝ) 1 (w883580.w206463 (w569962.w842134.w390915 E v a)) := by
    intro v a
    refine w374377 ?_ ?_
    · show house (E.g v a 0) ≤ E.H
      rw [w254167]
      exact E.bound v a 0
    · show house (E.g v a 1) ≤ E.H
      rw [w254167]
      exact E.bound v a 1
  rcases c with j | p
  · show house ((w569962.w842134.w882052 E s * X ^ (j : ℕ)).coeff r) ≤ _
    have hπ : v441415 (E.H : ℝ) (∑ v, s v) (w569962.w842134.w882052 E s) := by
      rw [w569962.w842134.w798856]
      have := w969419 w152520 Finset.univ (fun v => s v * 1)
        (fun v => w883580.w206463 (w569962.w842134.w390915 E v 0) ^ s v) (fun v _ => w053486 w152520 (s v) (w745081 v 0))
      simpa using this
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (w195527 w152520 hπ _).trans (pow_le_pow_right₀ w021917 (by omega))
    · rw [w995605]
      positivity
  · show house ((w883580.w668045.w429289 s e (w569962.w842134.w390915 E) p).coeff r) ≤ _
    have hc := w292453 w152520 (w292453 w152520 (w053486 w152520 (p.2 : ℕ) (w745081 p.1 0))
      (w053486 w152520 (w883580.w668045.w003187 s e p.1 - p.2) (w745081 p.1 1)))
      (w969419 w152520 (Finset.univ.erase p.1) (fun u => 3 * s u * 1)
        (fun u => w883580.w206463 (w569962.w842134.w390915 E u 0) ^ (3 * s u)) fun u _ => w053486 w152520 _ (w745081 u 0))
    simp only [mul_one] at hc
    rw [w883580.w668045.w740780 he p] at hc
    exact w195527 w152520 hc _

theorem w982451 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ} {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) : Function.Injective (w609941 E s e).mulVec := by
  intro x y hxy
  have hd : (w609941 E s e).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hL : (w569962.w842134.w375952 E s e).mulVec (fun i => algebraMap (𝓞 L) L ((x - y) i)) = 0 := by
    rw [← w267522]
    funext r
    have := RingHom.map_mulVec (algebraMap (𝓞 L) L) (w609941 E s e) (x - y) r
    rw [hd] at this
    simpa [toF, Function.comp_def] using this.symm
  have h0 := w569962.w842134.w228380 E h₀ he hL
  funext i
  have hi : algebraMap (𝓞 L) L ((x - y) i) = algebraMap (𝓞 L) L 0 := by
    simpa using congrFun h0 i
  have := FaithfulSMul.algebraMap_injective (𝓞 L) L hi
  exact sub_eq_zero.1 (by simpa using this)

end w769482

end w009483

namespace w569962
open w009483 NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w840021 : ∃ C : ℕ, 1 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.w555175 k), E.w932892 (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.w081161 E s W → ∀ (n : ℤ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      ∃ w141995 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L),
        Function.Injective (v675756 h.ω w141995).mulVec ∧
        w027489 (w837720 ℚ (v675756 h.ω w141995)) ((C * (2 * E.H) ^ (e + ∑ v, s v - 1) : ℕ) : ℝ) ∧
        ((w868010 E s n e).w530411 (w904492.w264436 fun p : (Σ v, Fin (s v)) =>
            (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))).map (toF w141995) =
          w868010 E s (n + 1) (e + ∑ v, s v) := by
  obtain ⟨c0, hc0, w721131⟩ := w110590 h.ω
  set S : ℝ := ∑ d, house ((h.ω d : 𝓞 L) : L) with hS
  refine ⟨⌈c0 * S⌉₊ + 1, by omega, ?_⟩
  intro k _ E h₀ s W hW n e he
  refine ⟨w609941 E s e, w245114 h.ω (w982451 E h₀ he), ?_, ?_⟩
  · intro p q
    show |(((h.ω.repr (w609941 E s e p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_intCast]
    refine (w721131 _ _).trans ?_
    have hg : house ((w609941 E s e p.1 q.1 : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
      have := congrFun (congrFun (w267522 E s e) p.1) q.1
      simp only [toF, Matrix.map_apply] at this
      have hx : ((w609941 E s e p.1 q.1 : 𝓞 L) : L) = algebraMap (𝓞 L) L (w609941 E s e p.1 q.1) := rfl
      rw [hx, this]
      exact w193991 E he p.1 q.1
    have hw : house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
      Finset.single_le_sum (f := fun d => house ((h.ω d : 𝓞 L) : L)) (fun d _ => house_nonneg _)
        (Finset.mem_univ q.2)
    have hm : house (((w609941 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S := by
      have hmul : (((w609941 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) =
          ((w609941 E s e p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by push_cast; rfl
      rw [hmul]
      exact (house_mul_le _ _).trans (mul_le_mul hg hw (house_nonneg _) (by positivity))
    have hceil : c0 * S ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (c0 * S)]
    calc c0 * house (((w609941 E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L)
        ≤ c0 * ((2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S) := mul_le_mul_of_nonneg_left hm hc0
      _ = (c0 * S) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by ring
      _ ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = _ := by push_cast; ring
  · rw [w267522]
    have w424931 : ∀ p : Σ v, Fin (s v),
        ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) = ((n + 1 : ℤ) : ℝ) * s p.1 - p.2 := fun p => by
      push_cast
      ring
    simp only [w424931]
    exact w569962.w842134.w943095 E h₀ hW n he

end w569962

namespace w670120

alias w840021 := w569962.w840021

end w670120
end w883580.Field
