module
public import P.M62837

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w569962
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

namespace w043402

def w909110 (h : v166225 L) (q : ℕ) {r : ℕ} (x : Fin (r - q) → h.W.M.W) : Fin r → h.W.M.W :=
  fun j => if hj : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

open Polynomial in
theorem w481021 (q r : ℕ) (x : Fin (r - q) → h.W.M.W) :
    w357961.v089970 h.W.M.W (toF (𝔽 := L) (w904492.w165934 (X ^ q : (𝓞 L)[X]) (r - q) r)) x = w909110 h q x := by
  funext j
  rw [w357961.w830422]
  simp only [toF, Matrix.map_apply, w904492.w165934, ← pow_add, Polynomial.coeff_X_pow]
  unfold w909110
  split_ifs with hj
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

theorem w573074 {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    w357961.v089970 h.W.M.W (toF (𝔽 := L) (w904492.v724479 (𝓞 L) e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [w357961.w830422]
  simp only [toF, Matrix.map_apply, w904492.v724479]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem w686935 {q r : ℕ} {G : h.W.M.Sub (Fin r)} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (w067366 h q G).1 ↔ w909110 h q x ∈ G.1 := by
  unfold w067366
  rw [v747052.Sub.v205885, w481021]

theorem w920570 {i r : ℕ} (hi : i < r) {G : h.W.M.Sub (Fin r)} {c : Unit → h.W.M.W} :
    c ∈ (w888118 h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold w888118
  rw [v747052.Sub.v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [w686935] at hx
    refine ⟨w909110 h i x, hx, fun j hj => ?_, ?_⟩
    · simp [w909110, not_le.mpr hj]
    · rw [w573074 (by omega)]
      simp [w909110]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [w686935]
      convert hg using 1
      funext j
      unfold w909110
      split_ifs with hj
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [w573074 (by omega)]
      funext u
      simpa using hc

theorem w536719 {κ κ' : Type} [Fintype κ] [DecidableEq κ'] (σ : κ ≃ κ') (x : κ → h.W.M.W) :
    w357961.v089970 h.W.M.W (w223589 L σ) x = x ∘ σ.symm := by
  funext k'
  rw [w357961.w830422, Finset.sum_eq_single (σ.symm k')]
  · simp [w223589]
  · intro b _ hb
    have : σ b ≠ k' := fun e => hb (by rw [← e]; simp)
    simp [w223589, this]
  · simp

theorem w805911 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ'] (σ : κ ≃ κ') {S : h.W.M.Sub κ}
    {y : κ' → h.W.M.W} : y ∈ (S.map (w223589 L σ)).1 ↔ y ∘ σ ∈ S.1 := by
  rw [v747052.Sub.v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [w536719]
    convert hx using 1
    funext i
    simp
  · intro hy
    refine ⟨y ∘ σ, hy, ?_⟩
    rw [w536719]
    funext k'
    simp

theorem w830084 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ' → h.W.M.W) :
    w357961.v089970 h.W.M.W ((w788089 κ κ').map (Int.castRingHom L)) x = Sum.elim (0 : κ → h.W.M.W) x := by
  funext j
  rw [w357961.w830422]
  rcases j with i | k'
  · simp [w788089]
  · simp [w788089]

theorem w655294 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ ⊕ κ' → h.W.M.W) :
    w357961.v089970 h.W.M.W ((w179921 κ κ').map (Int.castRingHom L)) x = x ∘ Sum.inl := by
  funext i
  rw [w357961.w830422, Fintype.sum_sum_type]
  simp [w179921]

theorem w799330 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {x : κ' → h.W.M.W} : x ∈ (S.v663963 ((w788089 κ κ').map (Int.castRingHom L))).1 ↔ Sum.elim (0 : κ → h.W.M.W) x ∈ S.1 := by
  rw [v747052.Sub.v205885, w830084]

theorem w113936 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {y : κ → h.W.M.W} : y ∈ (S.map ((w179921 κ κ').map (Int.castRingHom L))).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [v747052.Sub.v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Sum.inr, ?_⟩
    rw [w655294, Sum.elim_comp_inl_inr]
    exact hx
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [w655294]; rfl⟩

def v813967 (a r : ℕ) (ha : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem w916247 {a r : ℕ} (ha : a ≤ r) (i : Fin a) :
    v813967 a r ha (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [v813967]

theorem w033606 {a r : ℕ} (ha : a ≤ r) (k : Fin (r - a)) :
    v813967 a r ha (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [v813967]

theorem w240411 {a r : ℕ} (ha : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (v813967 a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, w916247]

theorem w924480 {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (w223589 L (v813967 a r ha).symm)).v663963 ((w788089 (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      w067366 h a G := by
  refine v747052.Sub.ext fun x => ?_
  rw [w799330, w805911, w686935]
  suffices e : (Sum.elim (0 : Fin a → h.W.M.W) x ∘ (v813967 a r ha).symm) = w909110 h a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (v813967 a r ha).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [w916247, w909110]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [w033606, w909110]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem w918311 {a r i : ℕ} (ha : a ≤ r) (hi : i < a) (G : h.W.M.Sub (Fin r)) :
    w888118 h i ((G.map (w223589 L (v813967 a r ha).symm)).map ((w179921 (Fin a) (Fin (r - a))).map
      (Int.castRingHom L))) = w888118 h i G := by
  refine v747052.Sub.ext fun c => ?_
  rw [w920570 hi, w920570 (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [w113936] at hg
    obtain ⟨z, hz⟩ := hg
    rw [w805911] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, w240411 ha j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, w240411 ha ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ v813967 a r ha ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [w113936]
      refine ⟨g ∘ v813967 a r ha ∘ Sum.inr, ?_⟩
      rw [w805911]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (v813967 a r ha).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, w916247]
      exact h0 _ hj
    · simp only [Function.comp_apply, w916247]
      exact hc

theorem w294657 {a r j : ℕ} (ha : a ≤ r) (hj : j < r - a) (G : h.W.M.Sub (Fin r)) :
    w888118 h j (w067366 h a G) = w888118 h (a + j) G := by
  refine v747052.Sub.ext fun c => ?_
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

theorem w941519 (G : h.W.M.Sub (Fin 1)) : w888118 h 0 G = G.map (w223589 L finOneEquiv) := by
  refine v747052.Sub.ext fun c => ?_
  rw [w920570 (by norm_num), w805911]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem w642086 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.v968609 S) :
    h.w445346 S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.w445346 (S.v663963 ((w788089 κ κ').map (Int.castRingHom L))) +
        h.w445346 (S.map ((w179921 κ κ').map (Int.castRingHom L))) := by
  have hc := h.w759444 S hS
  have key : ∀ X : ℝ, 0 ≤ X → h.w445346 S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.w445346 S + X - Fintype.card (κ ⊕ κ') * Real.log 2 := fun X hX => by linarith
  refine le_trans (key _ (div_nonneg ?_ (Nat.cast_nonneg _))) hc
  exact tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem w819496 {r : ℕ} {G : h.W.M.Sub (Fin r)} (hG : h.W.v968609 G) :
    h.w445346 G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.w445346 (w888118 h i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using h.w587097 G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [w941519, h.w756016 _ _            hG]
  · set a := (r + 1) / 2 with ha
    have w870350 : a ≤ r := by omega
    have w350689 : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : h.W.v968609 (G.map (w223589 L (v813967 a r w870350).symm)) := v747052.v968609.map _ hG
    have w795580 : h.w445346 (G.map (w223589 L (v813967 a r w870350).symm)) = h.w445346 G := h.w756016 _ _ hG
    have w469651 := w642086 _ hG'
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' w870350]
    rw [w924480, w795580, hcard] at w469651
    have h1 := ih a w350689 (G := (G.map (w223589 L (v813967 a r w870350).symm)).map
      ((w179921 (Fin a) (Fin (r - a))).map (Int.castRingHom L))) (v747052.v968609.map _ hG')
    have h2 := ih (r - a) hb1 (G := w067366 h a G) (v747052.v968609.comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, h.w445346 (w888118 h i ((G.map (w223589 L (v813967 a r w870350).symm)).map
        ((w179921 (Fin a) (Fin (r - a))).map (Int.castRingHom L)))) =
        ∑ i ∈ Finset.range a, h.w445346 (w888118 h i G) :=
      Finset.sum_congr rfl fun i hi => by rw [w918311 w870350 (Finset.mem_range.1 hi)]
    have w344415 : ∑ j ∈ Finset.range (r - a), h.w445346 (w888118 h j (w067366 h a G)) =
        ∑ j ∈ Finset.range (r - a), h.w445346 (w888118 h (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [w294657 w870350 (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => h.w445346 (w888118 h i G)) a (r - a)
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

end w043402

open w043402 in
theorem w871342 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.v968609 G →
    h.w445346 G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range q, h.w445346 (w888118 h i G) + h.w445346 (w067366 h q G) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro r q hq G hG
  rw [one_mul]
  have hG' : h.W.v968609 (G.map (w223589 L (v813967 q r hq).symm)) := v747052.v968609.map _ hG
  have w795580 : h.w445346 (G.map (w223589 L (v813967 q r hq).symm)) = h.w445346 G := h.w756016 _ _ hG
  have w469651 := w642086 _ hG'
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [w924480, w795580, hcard] at w469651
  have h1 := w819496 (v747052.v968609.map ((w179921 (Fin q) (Fin (r - q))).map (Int.castRingHom L)) hG')
  have hs1 : ∑ i ∈ Finset.range q, h.w445346 (w888118 h i ((G.map (w223589 L (v813967 q r hq).symm)).map
      ((w179921 (Fin q) (Fin (r - q))).map (Int.castRingHom L)))) =
      ∑ i ∈ Finset.range q, h.w445346 (w888118 h i G) :=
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

end w569962
end w883580.Field
