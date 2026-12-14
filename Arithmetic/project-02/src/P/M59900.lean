module
public import P.M95733

@[expose] public section

noncomputable section
namespace w439130.V.w121505
namespace w283703
open Matrix Height Real w439130.V.w564828 w439130.V.w564828.v131027
open Fintype (card)

theorem w307759 (hP : w110534) (w : Option Nat.Primes) (r s : ℚ) :
    w440787 w (r * s) = w440787 w r * w440787 w s := by
  simp only [← hP.1]
  exact map_mul _ _ _

theorem w371258 (hP : w110534) (w : Option Nat.Primes) (r : ℚ) : 0 ≤ w440787 w r := by
  rw [← hP.1]
  exact (v485645 w).nonneg r

theorem w997271 (hP : w110534) (w : Option Nat.Primes) {r : ℚ} (hr : r ≠ 0) : 0 < w440787 w r := by
  rw [← hP.1]
  exact (v485645 w).pos hr

theorem w894325 (hP : w110534) (w : Option Nat.Primes) (r : ℚ) : w440787 w (-r) = w440787 w r := by
  rw [← hP.1, ← hP.1, map_neg_eq_map]

theorem w233267 (hP : w110534) (w : Option Nat.Primes) : w440787 w 0 = 0 := by
  rw [← hP.1]
  exact map_zero _

theorem w615171 {ι : Type} [Fintype ι] (w : Option Nat.Primes) (x : ι → ℚ) (a : ι) :
    w440787 w (x a) ≤ ⨆ b, w440787 w (x b) :=
  le_ciSup (f := fun b => w440787 w (x b)) (Set.finite_range fun b => w440787 w (x b)).bddAbove a

theorem w531196 (hP : w110534) {ι : Type} [Fintype ι] (w : Option Nat.Primes) (c : ℚ) (x : ι → ℚ) :
    ⨆ a, w440787 w (c * x a) = w440787 w c * ⨆ a, w440787 w (x a) := by
  simp_rw [w307759 hP]
  exact (Real.mul_iSup_of_nonneg (w371258 hP w c) _).symm

theorem w788943 (hP : w110534) {ι : Type} [Fintype ι] (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) :
    0 < ⨆ a, w440787 w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (w997271 hP w ha).trans_le (w615171 w x a)

theorem w983674 {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with w134855
  have hD : (D : ℚ) ≠ 0 := by
    rw [w134855]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have w229887 : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp

theorem w132386 {ι : Type} [Fintype ι] [Nonempty ι] (q : Nat.Primes) {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ⨆ a, w440787 (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, w440787 (some q) (y a : ℚ) ≤ 1 := fun a => by
    show ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle) ((le_of_eq ?_).trans (w615171 (some q) (fun b => (y b : ℚ)) a))
  show (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp

theorem w071306 {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, w440787 w (y a : ℚ)) = log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    show |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [w132386 q hy, log_one]

theorem w472103 (hP : w110534) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => log (⨆ a, w440787 w (x a))).Finite := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, w924030, hy⟩ := w983674 hx
  have hfin := (hP.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, w440787 (some q) (c * x a) = 1 := by
    rw [← w132386 q hy]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, w924030]
    rfl
  rw [w531196 hP] at h1
  have hpos := w997271 hP (some q) hc
  have hc1 : w440787 (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (w440787 (some q) c) 1 with h | h | h
    · exact absurd this (log_neg hpos h).ne
    · exact h
    · exact absurd this (log_pos h).ne'
  rw [hc1, one_mul] at h1
  show log (⨆ a, w440787 (some q) (x a)) = 0
  rw [h1, log_one]

theorem w083331 (hP : w110534) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, w440787 w (x a)) = logHeight x := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, w924030, hy⟩ := w983674 hx
  obtain ⟨hfin, hsum, -⟩ := hP.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [w924030]; rfl
  have w167635 : ∀ w : Option Nat.Primes,
      log (⨆ a, w440787 w (x a)) = log (⨆ a, w440787 w (y a : ℚ)) - log (w440787 w c) := by
    intro w
    have : ⨆ a, w440787 w (y a : ℚ) = w440787 w c * ⨆ a, w440787 w (x a) := by
      rw [← w531196 hP]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, log_mul (w997271 hP w hc).ne' (w788943 hP w hx).ne']
    ring
  have w865456 : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [w167635]
  rw [finsum_sub_distrib (w472103 hP w865456) hfin, hsum, sub_zero, w071306 hy,
    ← logHeight_smul_eq_logHeight x hc, w924030, Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]

theorem w085047 {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) {s : ℝ}
    (hs : ∀ (f : Equiv.Perm n → ℚ) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ s * M)
    (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ s * ∏ j, m j := by
  rw [Matrix.det_apply]
  refine hs _ _ (Finset.prod_nonneg fun j _ => hm j) fun σ => ?_
  have : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ∏ i, v (A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]
  rw [this]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hA _ _

theorem w149555 {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) (A : Matrix n n ℚ)
    (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ (card n).factorial * ∏ j, m j := by
  refine w085047 v (fun f M _ hf => ?_) A m hm hA
  calc v (∑ σ, f σ) ≤ ∑ σ, v (f σ) := AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _σ : Equiv.Perm n, M := Finset.sum_le_sum fun σ _ => hf σ
    _ = (card n).factorial * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem w265020 {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ)
    (w573381 : IsNonarchimedean v) (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ ∏ j, m j := by
  have := w085047 v (s := 1) (fun f M hM hf => by
    rw [one_mul]
    exact Finset.sum_induction f (fun y => v y ≤ M) (fun a b ha hb => (w573381 a b).trans (max_le ha hb))
      (by simpa using hM) fun σ _ => hf σ) A m hm hA
  rwa [one_mul] at this

theorem w542740 (q : Nat.Primes) {r : ℚ} (h : 0 ≤ padicValRat q r) : padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast q.2.one_lt.le) (by omega)

theorem w584915 (q : Nat.Primes) {c : ℚ} (h : 0 ≤ padicValRat q (q * c)) :
    padicNorm q c ≤ q := by
  have := Fact.mk q.2
  have h1 := w542740 q h
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime] at h1
  have hq : (0 : ℚ) < q := by exact_mod_cast q.2.pos
  rwa [inv_mul_le_iff₀ hq, mul_one] at h1

theorem w088197 (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : w440787 (some q) r ≠ 1) :
    log (q : ℕ) ≤ |log (w440787 (some q) r)| := by
  have w573381 : padicValRat q r ≠ 0 := by
    intro h0
    apply h1
    show ((padicNorm q r : ℚ) : ℝ) = 1
    rw [padicNorm.eq_zpow_of_nonzero hr, h0]
    simp
  have habs : w440787 (some q) r = ((q : ℕ) : ℝ) ^ (-padicValRat q r) := by
    show ((padicNorm q r : ℚ) : ℝ) = _
    rw [padicNorm.eq_zpow_of_nonzero hr]
    push_cast
    rfl
  have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hlq : 0 ≤ log (q : ℕ) := log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [habs, Real.log_zpow, abs_mul, abs_of_nonneg hlq]
  have : (1 : ℝ) ≤ |((-padicValRat q r : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (neg_ne_zero.mpr w573381)
  nlinarith

theorem w012375 (q : Nat.Primes) (r : ℚ) : w440787 (some q) r = ((padicNorm q r : ℚ) : ℝ) := rfl

theorem w660115 (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : w440787 (some q) r = 1) :
    padicValRat q r = 0 := by
  by_contra w573381
  have := w088197 q hr (fun h => ?_)
  · rw [h1, log_one, abs_zero] at this
    exact absurd this (not_le.mpr (log_pos (by exact_mod_cast q.2.one_lt)))
  · rw [w012375, padicNorm.eq_zpow_of_nonzero hr] at h
    have hq : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
    push_cast at h
    exact w573381 (neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (by positivity) hq.ne').mp h))

def w630835 (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ) (w : Option Nat.Primes) : ℝ :=
  w.elim (log (card κ).factorial + Λ) (fun _ => 0) + ∑ l, |log (w440787 w (x l))|

theorem w724481 (hP : w110534) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {x : ι → ℚ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hx : ∀ l, x l ≠ 0) (I : κ → ι) (w : Option Nat.Primes) (R : Matrix κ ι ℚ)
    (hR : ∀ a, w403795 w 1 x (R a)) (b : Option κ) (A : Matrix κ κ ℚ)
    (w119982 : ∀ a j, b ≠ some j → A a j = R a (I j) / x (I j))
    (w968821 : ∀ a j, b = some j → w440787 w (A a j) ≤ w.elim (exp Λ) fun _ => 1) :
    w440787 w A.det ≤ exp (w630835 κ x Λ w) := by
  have w262360 : 0 ≤ ∑ l, |log (w440787 w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases w with _ | q
  · rw [← hP.1]
    have w557112 := w149555 (v485645 none) A (fun j => if b = some j then exp Λ else 1)
      (fun j => by split_ifs <;> positivity) fun a j => by
        rw [hP.1]
        split_ifs with h
        · exact w968821 a j h
        · rw [w119982 a j h]
          exact hR a (I j)
    have w728137 : ∏ j, (if b = some j then exp Λ else 1) ≤ exp Λ := by
      rcases b with _ | w271445
      · simp [one_le_exp hΛ]
      · simp [Finset.prod_ite_eq]
    calc v485645 none A.det ≤ _ := w557112
      _ ≤ (card κ).factorial * exp Λ := mul_le_mul_of_nonneg_left w728137 (by positivity)
      _ = exp (log (card κ).factorial + Λ) := by rw [exp_add, exp_log (by positivity)]
      _ ≤ exp (w630835 κ x Λ none) := exp_le_exp.mpr (by simp only [w630835, Option.elim]; linarith)
  · have := Fact.mk q.2
    have hR' : ∀ a, w439130.One.w868657 q x (R a) := hR
    choose c hc using hR'
    have w094685 : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
    by_cases w926297 : ∀ l, w440787 (some q) (x l) = 1
    · have w961853 : ∀ l, padicValRat q (x l) = 0 := fun l => w660115 q (hx l) (w926297 l)
      rw [← hP.1]
      have w557112 := w265020 (v485645 (some q)) (hP.2.1 q) A (fun _ => 1) (fun _ => zero_le_one)
        fun a j => by
          rw [hP.1]
          by_cases h : b = some j
          · simpa using w968821 a j h
          · rw [w119982 a j h, w012375]
            have := w542740 q ((hc a).2 (I j))
            rw [w961853, Int.cast_zero, mul_zero, sub_zero] at this
            exact_mod_cast this
      calc v485645 (some q) A.det ≤ _ := w557112
        _ = 1 := Finset.prod_const_one
        _ ≤ exp (w630835 κ x Λ (some q)) := one_le_exp (by simp only [w630835, Option.elim]; linarith)
    · push Not at w926297
      obtain ⟨w702372, w308160⟩ := w926297
      set n : κ → ℚ := fun j => if b = some j then 0 else (padicValRat q (x (I j)) : ℚ) with hn
      set Z : Matrix κ κ ℚ := Matrix.of fun a j => A a j - c a * n j with w512847
      have hA : A = Z - replicateCol Unit c * -(replicateRow Unit n) := by
        ext a j
        simp [w512847, Matrix.mul_apply]
      have w557112 : A.det = (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z).det := by
        rw [det_fromBlocks_one₁₁, ← hA]
      have hn1 : ∀ j, w440787 (some q) (n j) ≤ 1 := fun j => by
        by_cases h : b = some j
        · simp [hn, h, w233267 hP]
        · simp only [hn, h, ite_false]
          rw [w012375]
          exact_mod_cast padicNorm.of_int _
      have w081952 : ∀ a j, w440787 (some q) (Z a j) ≤ 1 := fun a j => by
        by_cases h : b = some j
        · have : Z a j = A a j := by simp [w512847, hn, h]
          rw [this]
          simpa using w968821 a j h
        · have : Z a j = R a (I j) / x (I j) - c a * padicValRat q (x (I j)) := by simp [w512847, hn, h, w119982 a j h]
          rw [this, w012375]
          exact_mod_cast w542740 q ((hc a).2 (I j))
      have hc1 : ∀ a, w440787 (some q) (c a) ≤ (q : ℕ) := fun a => by
        rw [w012375]
        exact_mod_cast w584915 q (hc a).1
      rw [w557112, ← hP.1]
      have hb := w265020 (v485645 (some q)) (hP.2.1 q)
        (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z) (Sum.elim (fun _ => ((q : ℕ) : ℝ)) fun _ => 1)
        (by rintro (_ | _) <;> simp) fun a j => by
          rw [hP.1]
          rcases a with ⟨⟩ | a <;> rcases j with ⟨⟩ | j
          · simpa [w012375] using w094685
          · simpa [w894325 hP] using hn1 j
          · simpa using hc1 a
          · simpa using w081952 a j
      calc _ ≤ _ := hb
        _ = ((q : ℕ) : ℝ) := by simp [Fintype.prod_sum_type]
        _ = exp (log (q : ℕ)) := (exp_log (by linarith)).symm
        _ ≤ exp (w630835 κ x Λ (some q)) := by
          refine exp_le_exp.mpr ((w088197 q (hx w702372) w308160).trans ?_)
          simp only [w630835, Option.elim, zero_add]
          exact Finset.single_le_sum (f := fun l => |log (w440787 (some q) (x l))|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ w702372)

theorem w346276 (hP : w110534) (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ)
    (hx : ∀ l, x l ≠ 0) : (Function.support (w630835 κ x Λ)).Finite ∧
      ∑ᶠ w, w630835 κ x Λ w ≤ log (card κ).factorial + Λ + 2 * ∑ l, logHeight₁ (x l) := by
  set f : Option Nat.Primes → ℝ := fun w => w.elim (log (card κ).factorial + Λ) (fun _ => 0) with hf
  have w596599 : (Function.support f).Finite := (Set.finite_singleton none).subset fun w hw => by
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have hg : ∀ l, (Function.support fun w => |log (w440787 w (x l))|).Finite := fun l =>
    (hP.2.2 _ (hx l)).1.subset fun w hw => by simpa using hw
  have hgs : (Function.support fun w => ∑ l, |log (w440787 w (x l))|).Finite :=
    (Set.finite_iUnion hg).subset fun w hw => by
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hL : w630835 κ x Λ = fun w => f w + ∑ l, |log (w440787 w (x l))| := rfl
  refine ⟨hL ▸ (w596599.union hgs).subset (Function.support_add _ _), ?_⟩
  rw [hL, finsum_add_distrib w596599 hgs, finsum_eq_single f none fun w hw => ?_, finsum_sum_comm _ _ fun l _ => hg l]
  · have : ∀ l, ∑ᶠ w, |log (w440787 w (x l))| ≤ 2 * logHeight₁ (x l) := fun l => by
      simpa [w351061.ht, Module.finrank_self] using (hP.2.2 _ (hx l)).2.2
    rw [Finset.mul_sum]
    simp only [hf, Option.elim]
    linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => this l]
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl

theorem w355891 (n : ℕ) : log (n.factorial : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc log (n.factorial : ℝ) ≤ log ((n : ℝ) ^ n) := log_le_log (by positivity) h1
    _ = n * log n := by rw [log_pow]
    _ ≤ n * n := mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 := by ring

theorem w485762 (hP : w110534) : w919668 := by
  intro ι κ _ _ _ x V θ G Λ hx hΛ hθ hG I hI
  set M := w544777 x V I with hM
  set y := M⁻¹ *ᵥ θ with hy
  have w967500 : M *ᵥ y = θ := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hI), one_mulVec]
  have w908846 : ∀ (C : Matrix κ κ ℚ) a, (C * V) a = C a ᵥ* V := fun C a => by
    ext l
    simp [Matrix.mul_apply, vecMul, dotProduct]
  have w624850 : ∀ C : Matrix κ κ ℚ, C * M = w544777 x (C * V) I := fun C => by
    ext a j
    simp [hM, w544777, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
  have w934817 : ∀ (C : Matrix κ κ ℚ) j, C.det * M.det * y j = ((C * M).updateCol j (C *ᵥ θ)).det := by
    intro C j
    have : C *ᵥ θ = (C * M) *ᵥ y := by rw [← mulVec_mulVec, w967500]
    rw [this, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      Pi.smul_apply, smul_eq_mul, det_mul]
  have hloc : ∀ w (C : Matrix κ κ ℚ), (∀ a, w403795 w 1 x ((C * V) a)) → ∀ b : Option κ,
      w440787 w (C.det * M.det * b.elim 1 y) ≤ exp (w630835 κ x Λ w) := by
    intro w C hC b
    rcases b with _ | j
    · rw [Option.elim, mul_one, ← det_mul]
      exact w724481 hP hΛ hx I w (C * V) hC none (C * M) (fun a j _ => by rw [w624850]; rfl)
        fun a j h => absurd h (by simp)
    · rw [Option.elim, w934817]
      refine w724481 hP hΛ hx I w (C * V) hC (some j) _ (fun a j' h => ?_) fun a j' h => ?_
      · rw [updateCol_ne fun e => h (by rw [e]), w624850]
        rfl
      · obtain rfl := Option.some.inj h
        rw [updateCol_self]
        exact hθ w (C a) (w908846 C a ▸ hC a)
  obtain ⟨w950324, w109900⟩ := w346276 hP κ x Λ hx
  obtain ⟨w479530, w051224, -⟩ := hP.2.2 _ hI
  have hd := fun w => w997271 hP w hI
  have key : ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧
      ∑ᶠ w, o w = logHeight y - ∑ᶠ w, w630835 κ x Λ w ∧ ∀ w (C' : Matrix κ Empty ℚ) (C : Matrix κ κ ℚ),
        (∀ a, w403795 w 1 x ((C' * w217348 ι + C * V) a)) → w440787 w C.det ≤ exp (-o w) := by
    by_cases hy0 : y = 0
    · refine ⟨fun w => log (w440787 w M.det) - w630835 κ x Λ w, (w479530.union w950324).subset (Function.support_sub _ _),
        ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib w479530 w950324, w051224, hy0, logHeight_zero]
      · simp only [w217348, Matrix.mul_zero, zero_add] at hC
        have h := hloc w C hC none
        simp only [Option.elim, mul_one, w307759 hP] at h
        rw [neg_sub, exp_sub, exp_log (hd w), le_div_iff₀ (hd w)]
        exact h
    · have hs := fun w => w788943 hP w hy0
      have w713276 : Nonempty κ := by
        obtain ⟨j, -⟩ := Function.ne_iff.mp hy0
        exact ⟨j⟩
      have hsfin := w472103 hP hy0
      refine ⟨fun w => log (w440787 w M.det) + log (⨆ j, w440787 w (y j)) - w630835 κ x Λ w,
        ((w479530.union hsfin).union w950324).subset ((Function.support_sub _ _).trans
          (Set.union_subset_union_left _ (Function.support_add _ _))), ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib ((w479530.union hsfin).subset (Function.support_add _ _)) w950324,
          finsum_add_distrib w479530 hsfin, w051224, zero_add, w083331 hP hy0]
      · simp only [w217348, Matrix.mul_zero, zero_add] at hC
        have hpos := mul_pos (hd w) (hs w)
        rw [neg_sub, ← log_mul (hd w).ne' (hs w).ne', exp_sub, exp_log hpos, le_div_iff₀ hpos, ← mul_assoc,
          Real.mul_iSup_of_nonneg (mul_nonneg (w371258 hP w _) (w371258 hP w _))]
        refine ciSup_le fun j => ?_
        have := hloc w C hC (some j)
        simpa [Option.elim, w307759 hP] using this
  obtain ⟨o, w503016, w897888, w994911⟩ := key
  have hlt : ∑ᶠ w, o w < G := lt_of_not_ge fun h => hG ⟨o, w503016, h, w994911⟩
  have w618006 := w355891 (card κ)
  linarith

end w283703

theorem w197015 : w283703 := fun hP _ => w283703.w485762 hP

end w439130.V.w121505
