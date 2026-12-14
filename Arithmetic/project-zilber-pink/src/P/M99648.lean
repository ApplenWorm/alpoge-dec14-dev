module
public import P.M49943
public import P.M25000
import P.M92413
import P.M05123
import P.M64431
import P.M46911
import P.M70893
import P.M17797
import P.M64211

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem w178017.w463243.drop {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ}
    {V' : σ' → w131897 → ℤ} (ht : w733139 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V')) (ha : w733139 ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (E' : σ' → w131897 → ZMod ((P : ℕ) ^ n)),
      w098394 (v918804 S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (v908891 (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.w463243 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.w463243 ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨hS0, w417284, w005050, w037486, w578794, w523494, w729139, w927028⟩ := w582419 hreg
  have hS : 100 ≤ S := hreg.1
  obtain ⟨y, f, hy, w029106, hfe, hfy⟩ := h
  have w455506 : Loc (fun o α => V α o) := Loc.v361912 ha.1
  have w190075 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have w595136 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have w997707 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, -, w892596⟩ := w.w260139 ω (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) w005050 w037486
    (by linarith) (R := S ^ 3) (B := B) w578794 (by linarith) w455506 hy w595136 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) w927028
  choose! E E' w004449 using hind
  have hu' : IsRat w.d u (S ^ 3 + S⁻¹ ^ 9 / 2) (B + S ^ 30) :=
    hu.mono le_rfl (by have := w844923 hS w417284 hreg.2.2.1 hN2; linarith)
  have w551961 : 0 ≤ v918804 S := by unfold v918804; positivity
  have w829611 : S ^ 3 + S⁻¹ ^ 9 / 2 ≤ S ^ 7 := by
    have h1 : S ^ 3 * 2 ≤ S ^ 7 := by
      have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
      rw [this]
      have : (2 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ S by linarith) 4]
      nlinarith [pow_pos hS0 3]
    have h2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine w.w890109 hreg ha hu' w829611 E (fun P hP => ?_) w029106 (by linarith) hfe ?_
  · obtain ⟨hH, -⟩ := w004449 P hP
    exact ⟨(w985965 hH.1).1, fun α => (hH.2 (Sum.inl α)).trans (by linarith)⟩
  · have hε : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2 ≤ S⁻¹ ^ 9 := by ring_nf; exact le_rfl
    refine v052466.w953472.mono ω w892596 hε fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
    obtain ⟨hH, hi⟩ := w004449 P hP
    obtain ⟨hst, w700477, hnl, -⟩ := ha.2.2 P hP
    have hst' : ∀ α, w849085 n (a' P α) := fun α => (ht.2.2 P hP).1 (Sum.inr α)
    have w627908 : w098394 (v918804 S) (E P) V := ⟨(w985965 hH.1).1, fun α => hH.2 (Sum.inl α)⟩
    have w041845 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
      (Real.le_toNNReal_iff_coe_le (by linarith)).2 (w700477 α i μ)
    have hτ1 : v918804 S ≤ 1 / 4 := by
      have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have : v918804 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      linarith
    set w268597 : w131897 → σ → ℤ := fun o α => V α o with w026434
    set xa := Cone.v896483 (w.sys P h7) n (a P) fun o α => E P α o with hxa
    set xj := Cone.v896483 (w.sys P h7) n (Sum.elim (a P) (a' P)) fun o α => Sum.elim (E P) (E' P) α o with hxj
    have h2 : w831599 w268597 xj = w831599 w268597 xa := w882530 (w.sys P h7) hst hst' hH.1 hi
    have h3 : dist xa (w831599 w268597 xa) ≤ 4 * (S.toNNReal : ℝ) * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log P) :=
      w627890 (w.sys P h7) hst w041845 ha.1 w551961 hτ1 w627908
    have h1 := hQ xj
    have h4 := hfy P hP (Sum.elim (E P) (E' P)) hH
    beta_reduce at h4
    rw [w.w076911 h7] at h4
    have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      have w336326 : 0 ≤ w001460 (2 * v918804 S) (n * Real.log P) := Real.sqrt_nonneg _
      have w143865 : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      calc 4 * S * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log P)
          ≤ 4 * S * S * w001460 (2 * v918804 S) (n * Real.log P) := by gcongr; exact ha.2.1
        _ ≤ S⁻¹ ^ 4 := w265178 hS (by positivity) (by linarith) w143865 hnl
    have hE := w012983 hS w190075 hk
    rw [w.w076911 h7]
    calc dist (w.A.w420401 P u) ((w.core P).v133105 xa)
        ≤ dist (w.A.w420401 P u) ((w.core P).v133105 (w831599 w268597 xa)) +
            dist ((w.core P).v133105 (w831599 w268597 xa)) ((w.core P).v133105 xa) := dist_triangle _ _ _
      _ = dist (w.A.w420401 P u) ((w.core P).v133105 (w831599 w268597 xj)) + dist xa (w831599 w268597 xa) := by
          rw [h2, (w.core P).w188693.dist_eq, dist_comm xa]
      _ ≤ f P + S⁻¹ ^ 2 := by linarith

theorem w178017.w463243.w800648 {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ} (ha : w733139 ω S n a V) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.w463243 ω S n a V B e) :
    ∃ (y : w.A.M.F) (f : Nat.Primes → ℝ), IsRat w.d y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (w831599 (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V →
        dist (w.A.w420401 P y) (w.v896483 P n (a P) E) ≤ f P := by
  classical
  obtain ⟨hS0, w417284, w005050, w037486, w578794, w523494, w729139, w927028⟩ := w582419 hreg
  have hS : 100 ≤ S := hreg.1
  obtain ⟨y, f, hy, w029106, hfe, hfy⟩ := h
  have w455506 : Loc (fun o α => V α o) := Loc.v361912 ha.1
  have w190075 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have w595136 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have w997707 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, hdu, w892596⟩ := w.w260139 ω (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) w005050 w037486
    (by linarith) (R := S ^ 3) (B := B) w578794 (by linarith) w455506 hy w595136 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) w927028
  set w268597 : w131897 → σ → ℤ := fun o α => V α o with w026434
  set Q : Nat.Primes → Prop := fun P => ∀ x : (w.core P).W'.M.F,
    dist (w.A.w420401 P u) ((w.core P).v133105 (w831599 w268597 x)) ≤
      dist (w.A.w420401 P y) ((w.core P).v133105 x) + (S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (⌈S ^ 20⌉₊ * (S⁻¹ ^ 9 / 2)))
    with w880091
  have hC : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P => f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.mono (by linarith) (by have := w844923 hS w417284 hreg.2.2.1 hN2; linarith)
  · have hK := w140289 (X := w.A.M.F) w268597
    calc dist u (w831599 w268597 u) ≤ dist u (w831599 w268597 y) :=
          v767560.w655158 (hK.1.w014900 hK.2) u (w304560 hK.1 hK.2 y).1
      _ ≤ 1 / S := le_trans hdu (w646850 hS w190075)
  · intro P
    have := w029106 P
    beta_reduce
    split_ifs <;> positivity
  · beta_reduce
    have hm := w060777 ω (f := f) (c := S⁻¹ ^ 2) hC w892596
    have w373821 : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 ≤ 1 / S := by
      have e : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 =
          S⁻¹ ^ 6 + S⁻¹ ^ 9 + S⁻¹ ^ 7 + S⁻¹ ^ 2 := by field_simp; ring
      rw [e]
      have w846707 : 0 < S⁻¹ := inv_pos.2 hS0
      have w038255 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have p2 : S⁻¹ ^ 2 ≤ S⁻¹ * (1 / 100) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left w038255 w846707.le
      have w734003 : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one w846707.le (by linarith) (by norm_num)
      have w868376 : S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one w846707.le (by linarith) (by norm_num)
      have w268965 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one w846707.le (by linarith) (by norm_num)
      rw [one_div]; linarith
    linarith
  · intro P hP E hE
    beta_reduce
    have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
    obtain ⟨hst, w700477, hnl, -⟩ := ha.2.2 P hP
    have h4 := hfy P hP E hE
    by_cases hq : Q P
    · rw [if_pos hq, add_zero]
      have w041845 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
        (Real.le_toNNReal_iff_coe_le (by linarith)).2 (w700477 α i μ)
      have w551961 : 0 ≤ v918804 S := by unfold v918804; positivity
      have hτ1 : v918804 S ≤ 1 / 4 := by
        have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
        have : v918804 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
        linarith
      set xa := Cone.v896483 (w.sys P h7) n (a P) fun o α => E α o with hxa
      have h3 : dist xa (w831599 w268597 xa) ≤ 4 * (S.toNNReal : ℝ) * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log P) :=
        w627890 (w.sys P h7) hst w041845 ha.1 w551961 hτ1 hE
      have h1 := hq xa
      rw [w.w076911 h7] at h4
      have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]
        have w336326 : 0 ≤ w001460 (2 * v918804 S) (n * Real.log P) := Real.sqrt_nonneg _
        have w143865 : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
        calc 4 * S * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log P)
            ≤ 4 * S * S * w001460 (2 * v918804 S) (n * Real.log P) := by gcongr; exact ha.2.1
          _ ≤ S⁻¹ ^ 4 := w265178 hS (by positivity) (by linarith) w143865 hnl
      have w238992 := w012983 hS w190075 hk
      rw [w.w076911 h7]
      calc dist (w.A.w420401 P u) ((w.core P).v133105 xa)
          ≤ dist (w.A.w420401 P u) ((w.core P).v133105 (w831599 w268597 xa)) +
              dist ((w.core P).v133105 (w831599 w268597 xa)) ((w.core P).v133105 xa) := dist_triangle _ _ _
        _ = dist (w.A.w420401 P u) ((w.core P).v133105 (w831599 w268597 xa)) + dist xa (w831599 w268597 xa) := by
            rw [(w.core P).w188693.dist_eq, dist_comm xa]
        _ ≤ f P + S⁻¹ ^ 2 := by linarith
    · rw [if_neg hq]
      have hu1 : w225675 (w.A.w420401 P u) ≤ S ^ 3 + 1 := by
        rw [(w194888 P u).2]
        exact le_trans (hu.range.w847700 (w280452 w.A)).1 (by linarith)
      have hm := w.w826831 ha hP hE.1
      have hd : dist (w.A.w420401 P u) (w.v896483 P n (a P) E) ≤ w225675 (w.A.w420401 P u) + w225675 (w.v896483 P n (a P) E) := by
        unfold w225675
        exact le_trans (dist_triangle _ 0 _) (by rw [dist_comm 0])
      have := w029106 P
      have : 0 ≤ S⁻¹ ^ 2 := by positivity
      linarith

theorem w178017.v753664.drop {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : w263960 ω S n fun P => Sum.elim (a P) (a' P)) {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w323743 ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.v753664 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim q q') B e) :
    w.v753664 ω S n a q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1
  obtain ⟨hst, hcard, hnl⟩ := hs
  have w301569 : (Fintype.card σ : ℝ) ≤ S := by
    refine le_trans ?_ hcard
    rw [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
  have w325942 : w263960 ω S n a :=
    ⟨fun P hP => ⟨fun α => (hst P hP).1 (Sum.inl α), fun α m μ => (hst P hP).2 (Sum.inl α) m μ⟩, w301569, hnl⟩
  have w004919 : w323743 ω S n q := fun α => hq (Sum.inl α)
  obtain ⟨Y, hY, hYX⟩ := w264918 ((α : σ') → ZMod (q' α)) hX.1
  set w269815 : (β : σ ⊕ σ') → w131897 → ZMod (Sum.elim q q' β) := fun β =>
    Sum.rec (motive := fun β => w131897 → ZMod (Sum.elim q q' β)) (fun α => X α) (fun α o => Y o α) β with w404303
  have hU : w369767 fun o β => w269815 β o := by
    have := w063112.w523873 (w250976.2 ⟨hX, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun β => ZMod (Sum.elim q q' β)).symm
    convert this using 1
    funext o β
    cases β <;> rfl
  have w513829 := h w269815 hU
  set V : σ → w131897 → ℤ := fun α => w136914 (X α) with hV
  set V' : σ' → w131897 → ℤ := fun α => w136914 fun o => Y o α with hV'
  have w528567 : (fun β => w136914 (w269815 β)) = Sum.elim V V' := by
    funext β
    cases β <;> rfl
  rw [w528567] at w513829
  have htJ : w733139 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') := by
    have := w990789 (by linarith) ⟨hst, hcard, hnl⟩ hq hU
    rwa [w528567] at this
  have htA : w733139 ω S n a V := w990789 (by linarith) w325942 w004919 hX
  refine w178017.w463243.drop hreg htJ htA ?_ hB he w513829
  intro P hP
  have w604799 : ∀ β, 4 * ((((P : ℕ) ^ n : ℕ)) : ℝ) * S ^ 20 ≤ Sum.elim q q' β := fun β => by
    push_cast; exact (hq β).2 P hP
  have hm : ∀ β, (P : ℕ) ^ n ≤ Sum.elim q q' β := fun β => by
    have h1 := w604799 β
    have w739633 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show ((((P : ℕ) ^ n : ℕ)) : ℝ) ≤ Sum.elim q q' β by nlinarith)
  obtain ⟨E, Q, w089491, w759975, w774699⟩ := w327327 hX hY.1 hYX.symm (m := (P : ℕ) ^ n) fun α => hm (Sum.inl α)
  have w074646 : w369767 fun o α => E α o := w572606 w089491
  have w495644 : Indep (fun o α => Y o α) (v908891 (fun o α => X α o) (fun o α => E α o)) :=
    w759975.symm.mono (fun ω ω' h => h) fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  obtain ⟨E', Q', w950780, w336288, w582792⟩ := w327327 (X := fun α o => Y o α) hY (hX.1.v908891 w074646.1) w495644
    (m := (P : ℕ) ^ n) fun α => hm (Sum.inr α)
  have w030778 : w369767 fun o α => E' α o := w572606 w950780
  have w846615 : w704569 (fun o α => E' α o)
      (fun o => ((fun α => Y o α), (fun α => E' α o), (fun α => Q' α o))) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have w711157 : Indep (fun o α => E α o) (fun o α => E' α o) :=
    (w336288.mono w846615 fun ω ω' h => congrArg Prod.snd h).symm
  refine ⟨E, E', ⟨w695882 w074646 w030778 w711157, ?_⟩, ?_⟩
  · rintro (α | α)
    · exact le_trans (w836355 (Q := fun o => (Q α o : ℕ)) (w774699 α)) (w808357 hS (w604799 (Sum.inl α)))
    · exact le_trans (w836355 (Q := fun o => (Q' α o : ℕ)) (w582792 α)) (w808357 hS (w604799 (Sum.inr α)))
  · refine w336288.mono w846615 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    funext α
    simp only [hV, w136914, congrFun h.1 α]

end w883580
