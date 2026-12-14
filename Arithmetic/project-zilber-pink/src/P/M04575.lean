module

public import P.M69642
public import P.M28661
public import P.M17767
public import P.M78089

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

open Polynomial in
def w067366 {A : v746865} (q : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub (Fin (r - q)) :=
  v747052.Sub.v663963 (w837720 ℚ (w904492.w165934 (X ^ q : ℤ[X]) (r - q) r)) G

def w888118 {A : v746865} (i : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub Unit :=
  v746865.w373349 (w904492.v724479 ℤ (r - i) 0) (w067366 i G)

variable {A : v746865}

def w909110 (q : ℕ) {r : ℕ} (x : Fin (r - q) → A.M.W) : Fin r → A.M.W :=
  fun j => if h : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

theorem w481021 (q r : ℕ) (x : Fin (r - q) → A.M.W) :
    w357961.v089970 A.M.W (w837720 ℚ (w904492.w165934 (Polynomial.X ^ q : Polynomial ℤ) (r - q) r)) x = w909110 q x := by
  funext j
  rw [w357961.w830422]
  simp only [w837720, Matrix.map_apply, w904492.w165934, ← pow_add, Polynomial.coeff_X_pow]
  unfold w909110
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem w573074 {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    w357961.v089970 A.M.W (w837720 ℚ (w904492.v724479 ℤ e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [w357961.w830422]
  simp only [w837720, Matrix.map_apply, w904492.v724479]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem w686935 {q r : ℕ} {G : A.M.Sub (Fin r)} {x : Fin (r - q) → A.M.W} :
    x ∈ (w067366 q G).1 ↔ w909110 q x ∈ G.1 := by
  unfold w067366
  rw [v747052.Sub.v205885, w481021]

theorem w920570 {i r : ℕ} (hi : i < r) {G : A.M.Sub (Fin r)} {c : Unit → A.M.W} :
    c ∈ (w888118 i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold w888118 v746865.w373349
  rw [v747052.Sub.v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [w686935] at hx
    refine ⟨w909110 i x, hx, fun j hj => ?_, ?_⟩
    · simp [w909110, not_le.mpr hj]
    · rw [w573074 (by omega)]
      simp [w909110]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [w686935]
      convert hg using 1
      funext j
      unfold w909110
      split_ifs with h
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [w573074 (by omega)]
      funext u
      simpa using hc

def v813967 (a r : ℕ) (h : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem w916247 {a r : ℕ} (h : a ≤ r) (i : Fin a) :
    v813967 a r h (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [v813967]

theorem w033606 {a r : ℕ} (h : a ≤ r) (k : Fin (r - a)) :
    v813967 a r h (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [v813967]

theorem w240411 {a r : ℕ} (h : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (v813967 a r h).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, w916247]

theorem w924480 {a r : ℕ} (h : a ≤ r) (G : A.M.Sub (Fin r)) :
    v746865.flat (v746865.v639631 (v813967 a r h).symm G) = w067366 a G := by
  refine v746865.w901829.w208474 fun x => ?_
  rw [v746865.w901829.w799330, v746865.w901829.w805911, w686935]
  suffices e : (Sum.elim (0 : Fin a → A.M.W) x ∘ (v813967 a r h).symm) = w909110 a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (v813967 a r h).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [w916247, w909110]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [w033606, w909110]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem w918311 {a r i : ℕ} (h : a ≤ r) (hi : i < a) (G : A.M.Sub (Fin r)) :
    w888118 i (v746865.w771921 (v746865.v639631 (v813967 a r h).symm G)) = w888118 i G := by
  refine v746865.w901829.w208474 fun c => ?_
  rw [w920570 hi, w920570 (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [v746865.w901829.w113936] at hg
    obtain ⟨z, hz⟩ := hg
    rw [v746865.w901829.w805911] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, w240411 h j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, w240411 h ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ v813967 a r h ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [v746865.w901829.w113936]
      refine ⟨g ∘ v813967 a r h ∘ Sum.inr, ?_⟩
      rw [v746865.w901829.w805911]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (v813967 a r h).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, w916247]
      exact h0 _ hj
    · simp only [Function.comp_apply, w916247]
      exact hc

theorem w294657 {a r j : ℕ} (h : a ≤ r) (hj : j < r - a) (G : A.M.Sub (Fin r)) :
    w888118 j (w067366 a G) = w888118 (a + j) G := by
  refine v746865.w901829.w208474 fun c => ?_
  rw [w920570 hj, w920570 (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [w686935] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold w909110
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold w909110
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [w686935]
      convert hg using 1
      funext t
      unfold w909110
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem w941519 (G : A.M.Sub (Fin 1)) : w888118 0 G = v746865.v639631 finOneEquiv G := by
  refine v746865.w901829.w208474 fun c => ?_
  rw [w920570 (by norm_num), v746865.w901829.w805911]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem w741084 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.v918804 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem w600281 {A : v746865} (d : v622112 A) {r : ℕ} {G : A.M.Sub (Fin r)} (hG : A.v968609 G) :
    d.deg G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, d.deg (w888118 i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using d.nonpos G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [w941519, d.reindex _ _ hG]
  · set a := (r + 1) / 2 with ha
    have w870350 : a ≤ r := by omega
    have w350689 : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : A.v968609 (v746865.v639631 (v813967 a r w870350).symm G) := v746865.w807091 _ hG
    have w795580 : d.deg (v746865.v639631 (v813967 a r w870350).symm G) = d.deg G := d.reindex _ _ hG
    have w469651 := d.cut _ hG'
    have w240723 := w741084 (A := A) (w179921 (Fin a) (Fin (r - a))) (v746865.v639631 (v813967 a r w870350).symm G)
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' w870350]
    rw [w924480, w795580, hcard] at w469651
    have h1 := ih a w350689 (G := v746865.w771921 (v746865.v639631 (v813967 a r w870350).symm G))
      (v746865.w807091 (w837720 ℚ (w179921 (Fin a) (Fin (r - a)))) hG')
    have h2 := ih (r - a) hb1 (G := w067366 a G) (v746865.w258868 _ hG)
    have hs1 : ∑ i ∈ Finset.range a, d.deg (w888118 i (v746865.w771921 (v746865.v639631 (v813967 a r w870350).symm G))) =
        ∑ i ∈ Finset.range a, d.deg (w888118 i G) :=
      Finset.sum_congr rfl fun i hi => by rw [w918311 w870350 (Finset.mem_range.1 hi)]
    have w344415 : ∑ j ∈ Finset.range (r - a), d.deg (w888118 j (w067366 a G)) =
        ∑ j ∈ Finset.range (r - a), d.deg (w888118 (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [w294657 w870350 (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => d.deg (w888118 i G)) a (r - a)
    rw [Nat.add_sub_cancel' w870350] at hsplit
    rw [hs1] at h1
    rw [w344415] at h2
    rw [hsplit]
    have w013583 : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have w438901 : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have w727946 : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub w870350]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast w438901
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have w354342 : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [w013583]
      push_cast
      rw [w727946]
      ring
    linarith

theorem w283110 {A : v746865} (d : v622112 A) {r q : ℕ} (hq : q ≤ r) {G : A.M.Sub (Fin r)}
    (hG : A.v968609 G) :
    d.deg G - r * (1 + Nat.clog 2 r) * Real.log 2 ≤
      ∑ i ∈ Finset.range q, d.deg (w888118 i G) + d.deg (w067366 q G) := by
  have hG' : A.v968609 (v746865.v639631 (v813967 q r hq).symm G) := v746865.w807091 _ hG
  have w795580 : d.deg (v746865.v639631 (v813967 q r hq).symm G) = d.deg G := d.reindex _ _ hG
  have w469651 := d.cut _ hG'
  have w240723 := w741084 (A := A) (w179921 (Fin q) (Fin (r - q))) (v746865.v639631 (v813967 q r hq).symm G)
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [w924480, w795580, hcard] at w469651
  have h1 := w600281 d (v746865.w807091 (w837720 ℚ (w179921 (Fin q) (Fin (r - q)))) hG')
  have hs1 : ∑ i ∈ Finset.range q, d.deg (w888118 i (v746865.w771921 (v746865.v639631 (v813967 q r hq).symm G))) =
      ∑ i ∈ Finset.range q, d.deg (w888118 i G) :=
    Finset.sum_congr rfl fun i hi => by rw [w918311 hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w013583 : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have w918091 : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr w013583 w918091 (Nat.cast_nonneg _)) hL.le
  have w354342 : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end w883580
