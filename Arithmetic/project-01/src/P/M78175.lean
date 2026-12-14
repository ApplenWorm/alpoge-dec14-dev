module
public import P.M95733

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix w439130.One w439130.V.w564828

namespace w638648

section Norms
variable {q : ℕ} [Fact q.Prime]

theorem w194420 (r : ℚ) : 0 ≤ padicValRat q r ↔ padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    have hq : (1 : ℚ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
    rw [zpow_le_one_iff_right₀ hq]
    omega

theorem w626976 {a b : ℚ} (ha : padicNorm q a ≤ 1) (hb : padicNorm q b ≤ 1) :
    padicNorm q (a + b) ≤ 1 :=
  padicNorm.nonarchimedean.trans (max_le ha hb)

theorem w881178 {a b : ℚ} (ha : padicNorm q a ≤ 1) (hb : padicNorm q b ≤ 1) :
    padicNorm q (a - b) ≤ 1 :=
  padicNorm.sub.trans (max_le ha hb)

theorem w914966 {a b : ℚ} (ha : padicNorm q a ≤ 1) (hb : padicNorm q b ≤ 1) :
    padicNorm q (a * b) ≤ 1 := by
  rw [padicNorm.mul]
  nlinarith [padicNorm.nonneg (p := q) a, padicNorm.nonneg (p := q) b]

theorem w995896 {ι : Type} (x u : ι → ℚ) : w868657 q x u ↔ ∃ c : ℚ, padicNorm q (q * c) ≤ 1 ∧
    ∀ l, padicNorm q (u l / x l - c * padicValRat q (x l)) ≤ 1 := by
  simp only [w868657, w194420]

theorem w174249 {c : ℚ} (hc : padicNorm q (q * c) ≤ 1) : padicNorm q c ≤ q := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime] at hc
  have hq : (0 : ℚ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  rwa [inv_mul_le_iff₀ hq, mul_one] at hc

theorem w438257 (r : ℚ) : (r : ℝ) ≤ 1 ↔ r ≤ 1 :=
  ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

end Norms

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def w050066 (x : ι → ℚ) (s : ℚ) (a : ι → ℚ) (k : ι) : Matrix ι ι ℚ :=
  Matrix.of fun j l => if l = k then (if j = k then s / x k else 0)
    else (if j = l then 1 / x l else 0) - (if j = k then a l / x k else 0)

theorem w471073 (x : ι → ℚ) (s : ℚ) (a : ι → ℚ) (k : ι) (u : ι → ℚ) (l : ι) :
    (u ᵥ* w050066 x s a k) l = if l = k then s * (u k / x k) else u l / x l - a l * (u k / x k) := by
  simp only [vecMul, dotProduct, w050066, of_apply]
  split_ifs with h
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

theorem w496334 {x : ι → ℚ} (hx : ∀ l, x l ≠ 0) {s : ℚ} (hs : s ≠ 0) (a : ι → ℚ) (k : ι) :
    (w050066 x s a k).det ≠ 0 := by
  intro h
  obtain ⟨u, hu, h0⟩ := exists_vecMul_eq_zero_iff.mpr h
  have hk : u k = 0 := by
    have := congrFun h0 k
    rw [w471073] at this
    simp only [↓reduceIte] at this
    simpa [hs, hx k] using this
  refine hu (funext fun l => ?_)
  have := congrFun h0 l
  rw [w471073] at this
  split_ifs at this with hl
  · rw [hl, hk]; rfl
  · simpa [hk, hx l] using this

def w340148 (x : ι → ℚ) : Option Nat.Primes → Matrix ι ι ℚ
  | none => diagonal fun l => 1 / x l
  | some q => if h : ∃ k, ¬ ((q : ℕ) : ℤ) ∣ padicValRat q (x k) then
      w050066 x q (fun l => (padicValRat q (x l) : ℚ) / padicValRat q (x h.choose)) h.choose
    else diagonal fun l => 1 / x l

theorem w901797 {x : ι → ℚ} (hx : ∀ l, x l ≠ 0) (w : Option Nat.Primes) : (w340148 x w).det ≠ 0 := by
  have hd : (diagonal fun l => 1 / x l).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => one_div_ne_zero (hx l)
  cases w with
  | none => exact hd
  | some q =>
    simp only [w340148]
    split_ifs
    · exact w496334 hx (by exact_mod_cast q.2.ne_zero) _ _
    · exact hd

theorem w016840 {r : ℚ} (hr : r ≠ 0) {q : Nat.Primes} (h : padicValRat q r ≠ 0) :
    (q : ℕ) ∈ (r.num.natAbs * r.den).primeFactors := by
  have hn : r.num.natAbs ≠ 0 := by simpa using hr
  rw [Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hn r.den_ne_zero)]
  refine ⟨q.2, ?_⟩
  by_contra hq
  apply h
  have h1 : ¬ (q : ℕ) ∣ r.num.natAbs := fun h' => hq (h'.mul_right _)
  have h2 : ¬ (q : ℕ) ∣ r.den := fun h' => hq (h'.mul_left _)
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd (by rwa [Int.natCast_dvd]),
    padicValNat.eq_zero_of_not_dvd h2]
  rfl

theorem w976914 {x : ι → ℚ} (hx : ∀ l, x l ≠ 0) : (Set.range (w340148 x)).Finite := by
  set S : Set Nat.Primes := {q | ∃ k, padicValRat q (x k) ≠ 0}
  have hS : S.Finite := by
    simp only [S, Set.ofPred_exists]
    refine Set.finite_iUnion fun k => ?_
    refine ((Finset.finite_toSet ((x k).num.natAbs * (x k).den).primeFactors).preimage
      Subtype.coe_injective.injOn).subset fun q hq => ?_
    exact w016840 (hx k) hq
  refine ((hS.image fun q => w340148 x (some q)).insert (diagonal fun l => 1 / x l)).subset ?_
  rintro _ ⟨w, rfl⟩
  cases w with
  | none => exact Set.mem_insert _ _
  | some q =>
    by_cases hq : q ∈ S
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
    · refine Set.mem_insert_iff.mpr (Or.inl ?_)
      simp only [S, Set.mem_ofPred_eq, not_exists, not_not] at hq
      simp [w340148, hq]

theorem w491967 (x : ι → ℚ) (q : Nat.Primes) (u : ι → ℚ) :
    w868657 q x u ↔ ∀ l, padicNorm q ((u ᵥ* w340148 x (some q)) l) ≤ 1 := by
  have := Fact.mk q.2
  rw [w995896]
  simp only [w340148]
  split_ifs with h
  · set k := h.choose
    have hk : padicNorm q (padicValRat q (x k) : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr h.choose_spec
    have w532320 : (padicValRat q (x k) : ℚ) ≠ 0 := fun h0 => by simp [h0] at hk
    have hpq : padicNorm q (q : ℚ) ≤ 1 := by
      rw [padicNorm.padicNorm_p_of_prime]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast q.2.one_lt.le)
    have w502249 (l : ι) : padicNorm q ((padicValRat q (x l) : ℚ) / padicValRat q (x k)) ≤ 1 := by
      rw [padicNorm.div, hk, div_one]
      exact padicNorm.of_int _
    simp_rw [w471073]
    constructor
    · rintro ⟨c, hc, hl⟩ l
      split_ifs with hlk
      · have e : (q : ℚ) * (u k / x k) = q * (u k / x k - c * padicValRat q (x k)) +
            q * c * padicValRat q (x k) := by ring
        rw [e]
        exact w626976 (w914966 hpq (hl k)) (w914966 hc (padicNorm.of_int _))
      · have e : u l / x l - (padicValRat q (x l) : ℚ) / padicValRat q (x k) * (u k / x k) =
            (u l / x l - c * padicValRat q (x l)) -
              (padicValRat q (x l) : ℚ) / padicValRat q (x k) * (u k / x k - c * padicValRat q (x k)) := by
          field_simp
          ring
        rw [e]
        exact w881178 (hl l) (w914966 (w502249 l) (hl k))
    · intro H
      refine ⟨u k / x k / padicValRat q (x k), ?_, fun l => ?_⟩
      · have := H k
        simp only [↓reduceIte] at this
        rw [← mul_div_assoc, padicNorm.div, hk, div_one]
        exact this
      · by_cases hlk : l = k
        · rw [hlk, div_mul_cancel₀ _ w532320, sub_self]
          simp
        · have := H l
          simp only [hlk, ↓reduceIte] at this
          rwa [show u k / x k / padicValRat q (x k) * padicValRat q (x l) =
            (padicValRat q (x l) : ℚ) / padicValRat q (x k) * (u k / x k) by ring]
  · simp only [not_exists, not_not] at h
    simp_rw [vecMul_diagonal, mul_one_div]
    constructor
    · rintro ⟨c, hc, hl⟩ l
      obtain ⟨m, hm⟩ := h l
      have e : u l / x l = (u l / x l - c * padicValRat q (x l)) + q * c * m := by
        rw [hm]
        push_cast
        ring
      rw [e]
      exact w626976 (hl l) (w914966 hc (padicNorm.of_int _))
    · intro H
      exact ⟨0, by simp, fun l => by simpa using H l⟩

omit [Fintype ι] [DecidableEq ι] in
theorem w943542 {x : ι → ℚ} (hx : ∀ l, x l ≠ 0) (q : Nat.Primes) {u : ι → ℚ} (hu : w868657 q x u)
    (l : ι) : (padicNorm q (x l) ≤ 1 → padicNorm q (u l) ≤ 1) ∧ padicNorm q (u l / x l) ≤ q := by
  have := Fact.mk q.2
  obtain ⟨c, hc, hl⟩ := (w995896 x u).mp hu
  have w094685 : (1 : ℚ) ≤ q := by exact_mod_cast q.2.one_lt.le
  refine ⟨fun hxl => ?_, ?_⟩
  · have w190203 : (q : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    have e : u l = (u l / x l - c     * padicValRat q (x l)) * x l +
        q * c * padicValRat q (x l)   * (x l / q) := by
      field_simp [hx l]
      ring
    rw [e]
    refine w626976 (w914966           (hl l) hxl) ?_
    by_cases w573381 : padicValRat q (x l) = 0
    · simp [w573381]
    · refine w914966 (w914966         hc (padicNorm.of_int _)) ?_
      have h0 := (w194420             (x l)).mpr hxl
      rw [← w194420,                  padicValRat.div (hx l) w190203, padicValRat.self q.2.one_lt]
      omega
  · have e : u l / x l = (u l / x l - c * padicValRat q (x l)) + c * padicValRat q (x l) := by ring
    rw [e]
    refine padicNorm.nonarchimedean.trans (max_le ((hl l).trans w094685) ?_)
    rw [padicNorm.mul]
    calc padicNorm q c * padicNorm q (padicValRat q (x l) : ℚ) ≤ q * 1 :=
          mul_le_mul (w174249 hc) (padicNorm.of_int _) (padicNorm.nonneg _) (by                 positivity)
      _ = q := mul_one _

end w638648

open w638648 in
theorem w956106 : w638648 := by
  intro ι _ _ x hx
  refine ⟨⟨w340148 x, w976914 hx, fun w => ⟨w901797 hx w, fun u => ?_⟩⟩,
    fun w ε u => ⟨fun hu l => ?_, fun h => ?_⟩⟩
  · cases w with
    | none =>
      show (∀ l, w440787 none (u l / x l) ≤ 1) ↔ _
      simp only [w340148, vecMul_diagonal, mul_one_div]
    | some q =>
      show w868657 q x u ↔ _
      rw [w491967 x]
      simp only [w440787, Option.elim, w438257]
  · cases w with
    | none =>
      have hl : w440787 none (u l / x l) ≤ ε := hu l
      refine ⟨fun hxl => ?_, hl⟩
      simp only [w440787, Option.elim] at hl hxl ⊢
      have e : (u l : ℝ) = ((u l / x l : ℚ) : ℝ) * x l := by
        push_cast
        field_simp [hx l]
      rw [e, abs_mul]
      calc |((u l / x l : ℚ) : ℝ)| * |(x l : ℝ)| ≤ ε * 1 :=
            mul_le_mul hl hxl (abs_nonneg _) ((abs_nonneg _).trans hl)
        _ = ε := mul_one ε
    | some q =>
      obtain ⟨h1, h2⟩ := w943542 hx q hu l
      simp only [w440787, Option.elim, w438257]
      exact ⟨h1, by exact_mod_cast h2⟩
  · cases w with
    | none => exact h
    | some q =>
      show w868657 q x u
      have := Fact.mk q.2
      refine (w995896 x u).mpr ⟨0, by simp, fun l => ?_⟩
      have := h l
      simp only [w440787, Option.elim, w438257] at this
      simpa using this

end w439130.V.w121505
