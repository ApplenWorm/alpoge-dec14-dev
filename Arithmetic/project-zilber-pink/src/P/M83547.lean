module
public import P.M95510
public import P.M49943
public import P.M25000
import P.M53246
import P.M43166
import P.M80217
import P.M73993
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
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem w178017.w463243.drop {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L}
    {V' : σ' → w131897 → 𝓞 L} (ht : w.w733139 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V'))
    (ha : w.w733139 ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (E' : σ' → w131897 → ZMod ((P : ℕ) ^ n)),
      w.w098394 P n (v918804 S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (v908891 (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.w463243 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.w463243 ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨hS0, w417284, w005050, w037486, w578794, w523494, w729139, w927028⟩ := w582419 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.w809109 ≤ S := le_trans (le_self_pow₀ (by linarith [w.w949725.hundred]) (by norm_num)) hreg.2.2
  have w344235 : w.w809109 ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, w029106, hfe, hfy⟩ := h
  have w455506 : Loc (fun o α => V α o) := Loc.v361912 ha.1
  have w190075 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have w595136 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have w997707 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, -, w892596⟩ := w.w260139 ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) w005050 w344235 w037486
    (by linarith) (R := S ^ 3) (B := B) w578794 (by linarith) w455506 hy w595136 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) w927028
  choose! E E' w004449 using hind
  have hu' : w.IsRat u (S ^ 3 + S⁻¹ ^ 9 / 2) (B + S ^ 30) :=
    hu.mono le_rfl (by have := w883580.Field.v690086.w844923 w hS hc w417284 hreg.1.2.2.1 hN2; linarith)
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
    have w627908 : w.w098394 P n (v918804 S) (E P) V := ⟨(w985965 hH.1).1, fun α => hH.2 (Sum.inl α)⟩
    have w041845 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
      (Real.le_toNNReal_iff_coe_le (by linarith)).2 (w700477 α i μ)
    have hτ1 : v918804 S ≤ 1 / 4 := by
      have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have : v918804 S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      linarith
    have w171211 : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (m : τ → ℕ → ℝ → ℝ≥0) (F : τ → w131897 → ZMod ((P : ℕ) ^ n)),
        w.v886128.v896483 P n m F = (w.core P).v133105 (Cone.v896483 (w.sys P h7) n m fun o α => F α o) :=
      fun m F => w.v886128.w076911 h7 n m F
    set w268597 : w131897 → σ → 𝓞 L := fun o α => V α o with w026434
    set xa := Cone.v896483 (w.sys P h7) n (a P) fun o α => E P α o with hxa
    set xj := Cone.v896483 (w.sys P h7) n (Sum.elim (a P) (a' P)) fun o α => Sum.elim (E P) (E' P) α o with hxj
    have h2 : w831599 w268597 xj = w831599 w268597 xa := w882530 (w.sys P h7) hst hst' hH.1 hi
    have h3 : dist xa (w831599 w268597 xa) ≤
        4 * (S.toNNReal : ℝ) * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ)) :=
      w883580.Field.v690086.w627890 (w.sys P h7) w hst w041845 ha.1 w551961 hτ1 w627908
    have h1 := hQ xj
    have h4 := hfy P hP (Sum.elim (E P) (E' P)) hH
    beta_reduce at h4
    rw [w171211] at h4
    have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ)) ≤
        S⁻¹ ^ 4 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      have w336326 : 0 ≤ w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
      have w143865 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      calc 4 * S * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ))
          ≤ 4 * S * S * w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
        _ ≤ S⁻¹ ^ 4 := w265178 hS (by positivity) (by linarith) w143865 hnl
    have hE := w012983 hS w190075 hk
    rw [w171211]
    calc dist (w.v040221 P u) ((w.core P).v133105 xa)
        ≤ dist (w.v040221 P u) ((w.core P).v133105 (w831599 w268597 xa)) +
            dist ((w.core P).v133105 (w831599 w268597 xa)) ((w.core P).v133105 xa) := dist_triangle _ _ _
      _ = dist (w.v040221 P u) ((w.core P).v133105 (w831599 w268597 xj)) + dist xa (w831599 w268597 xa) := by
          rw [h2, (w.core P).w188693.dist_eq, dist_comm xa]
      _ ≤ f P + S⁻¹ ^ 2 := by linarith

theorem w178017.w463243.w800648 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} (ha : w.w733139 ω S n a V) {B e : ℝ}
    (hB : B ≤ 4 * G) (he : e ≤ 3) (h : w.w463243 ω S n a V B e) :
    ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (w831599 (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w.w098394 P n (v918804 S) E V →
        dist (w.v040221 P y) (w.v886128.v896483 P n (a P) E) ≤ f P := by
  classical
  obtain ⟨hS0, w417284, w005050, w037486, w578794, w523494, w729139, w927028⟩ := w582419 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.w809109 ≤ S := le_trans (le_self_pow₀ (by linarith [w.w949725.hundred]) (by norm_num)) hreg.2.2
  have w344235 : w.w809109 ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, w029106, hfe, hfy⟩ := h
  have w455506 : Loc (fun o α => V α o) := Loc.v361912 ha.1
  have w190075 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have w595136 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have w997707 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, hdu, w892596⟩ := w.w260139 ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) w005050 w344235 w037486
    (by linarith) (R := S ^ 3) (B := B) w578794 (by linarith) w455506 hy w595136 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) w927028
  set w268597 : w131897 → σ → 𝓞 L := fun o α => V α o with w026434
  set Q : Nat.Primes → Prop := fun P => ∀ x : (w.core P).W'.M.F,
    dist (w.v040221 P u) ((w.core P).v133105 (w831599 w268597 x)) ≤
      dist (w.v040221 P y) ((w.core P).v133105 x) + (S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (⌈S ^ 20⌉₊ * (S⁻¹ ^ 9 / 2)))
    with w880091
  have hC : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P => f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.mono (by linarith)
      (by have := w883580.Field.v690086.w844923 w hS hc w417284 hreg.1.2.2.1 hN2; linarith)
  · have hK := w140289 (X := w.W.M.F) w268597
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
    have hSp : P ∈ w.w467740 := hreg.2.1 hP
    obtain ⟨hst, w700477, hnl, -⟩ := ha.2.2 P hP
    have h4 := hfy P hP E hE
    have w171211 : w.v886128.v896483 P n (a P) E = (w.core P).v133105 (Cone.v896483 (w.sys P h7) n (a P) fun o α => E α o) :=
      w.v886128.w076911 h7 n (a P) E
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
      have h3 : dist xa (w831599 w268597 xa) ≤
          4 * (S.toNNReal : ℝ) * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ)) :=
        w883580.Field.v690086.w627890 (w.sys P h7) w hst w041845 ha.1 w551961 hτ1 hE
      have h1 := hq xa
      rw [w171211] at h4
      have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ)) ≤
          S⁻¹ ^ 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]
        have w336326 : 0 ≤ w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have w143865 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
        calc 4 * S * Fintype.card σ * w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ))
            ≤ 4 * S * S * w001460 (2 * v918804 S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
          _ ≤ S⁻¹ ^ 4 := w265178 hS (by positivity) (by linarith) w143865 hnl
      have w238992 := w012983 hS w190075 hk
      rw [w171211]
      calc dist (w.v040221 P u) ((w.core P).v133105 xa)
          ≤ dist (w.v040221 P u) ((w.core P).v133105 (w831599 w268597 xa)) +
              dist ((w.core P).v133105 (w831599 w268597 xa)) ((w.core P).v133105 xa) := dist_triangle _ _ _
        _ = dist (w.v040221 P u) ((w.core P).v133105 (w831599 w268597 xa)) + dist xa (w831599 w268597 xa) := by
            rw [(w.core P).w188693.dist_eq, dist_comm xa]
        _ ≤ f P + S⁻¹ ^ 2 := by linarith
    · rw [if_neg hq]
      have hu1 : w225675 (w.v040221 P u) ≤ S ^ 3 + 1 := by
        unfold w178017.v040221
        rw [dif_pos hSp, (w.tov166225.w194888 _ u).2]
        exact le_trans (hu.range.w847700 w.W.mass).1 (by linarith)
      have hm := w.w826831 ha hP hE.1
      have hd : dist (w.v040221 P u) (w.v886128.v896483 P n (a P) E) ≤ w225675 (w.v040221 P u) + w225675 (w.v886128.v896483 P n (a P) E) := by
        have key : ∀ x z : (w.A.res P).M.F, dist x z ≤ w225675 x + w225675 z := fun x z => by
          unfold w225675
          exact le_trans (dist_triangle _ 0 _) (by rw [dist_comm (0 : (w.A.res P).M.F) z])
        exact key _ _
      have := w029106 P
      have : 0 ≤ S⁻¹ ^ 2 := by positivity
      linarith

theorem w178017.v753664.drop {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : w263960 ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.w323743 ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.v753664 ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.v753664 ω S n a β q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1.1
  obtain ⟨hst, hcard, hnl⟩ := hs
  have w301569 : (Fintype.card σ : ℝ) ≤ S := by
    refine le_trans ?_ hcard
    rw [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
  have w325942 : w263960 ω S n a :=
    ⟨fun P hP => ⟨fun α => (hst P hP).1 (Sum.inl α), fun α m μ => (hst P hP).2 (Sum.inl α) m μ⟩, w301569, hnl⟩
  have w004919 : w.w323743 ω S n q := fun α => hq (Sum.inl α)
  obtain ⟨Y, hY, hYX⟩ := w264918 ((α : σ') → w778835 w.D (q' α)) hX.1
  set w269815 : (γ : σ ⊕ σ') → w131897 → w778835 w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => w131897 → w778835 w.D (Sum.elim q q' γ)) (fun α => X α) (fun α o => Y o α) γ with w404303
  have hU : w369767 fun o γ => w269815 γ o := by
    have := w063112.w523873 (w250976.2 ⟨hX, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => w778835 w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have w513829 := h w269815 hU
  set V : σ → w131897 → 𝓞 L := fun α o => w136914 (w.v072991 β) (X α o) with hV
  set V' : σ' → w131897 → 𝓞 L := fun α o => w136914 (w.v072991 β) (Y o α) with hV'
  have w528567 : (fun γ o => w136914 (w.v072991 β) (w269815 γ o)) = Sum.elim V V' := by
    funext γ
    cases γ <;> rfl
  have w260862 : (fun γ => w.w623945 β (w269815 γ)) = Sum.elim V V' := w528567
  rw [w528567] at w513829
  have htJ : w.w733139 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') := by
    have := w883580.Field.v690086.w990789 w (β := β) (by linarith) hreg.2.1 ⟨hst, hcard, hnl⟩ hq hU
    rwa [w260862] at this
  have htA : w.w733139 ω S n a V := w883580.Field.v690086.w990789 w (β := β) (by linarith) hreg.2.1 w325942 w004919 hX
  refine w178017.w463243.drop hreg htJ htA ?_ hB he w513829
  intro P hP
  have hSp : P ∈ w.w467740 := hreg.2.1 hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have w604799 : ∀ γ, 4 * ((((P : ℕ) ^ n : ℕ)) : ℝ) * S ^ 20 ≤ Sum.elim q q' γ := fun γ => by
    push_cast; exact (hq γ).2 P hP
  have hm : ∀ γ, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ => by
    have h1 := w604799 γ
    have w739633 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show ((((P : ℕ) ^ n : ℕ)) : ℝ) ≤ Sum.elim q q' γ by nlinarith)
  obtain ⟨Θ, w105389, w183049, w257762, E, Q, dec, -, w554030, w089491, w759975, w774699⟩ :=
    w883580.Field.v690086.w327327 w (β := β) hX hY.1 hYX.symm hSp (n := n) fun α => hm (Sum.inl α)
  letI := w105389
  letI := w183049
  letI := w257762
  have w074646 : w369767 fun o α => E α o := w572606 w089491
  have w495644 : Indep (fun o α => Y o α) (v908891 (fun o α => X α o) (fun o α => E α o)) :=
    w759975.symm.mono (fun o o' h => h) fun o o' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  obtain ⟨w223361, w747018, w068523, w557828, E', Q', w952105, -, w813456, w950780, w336288, w582792⟩ :=
    w883580.Field.v690086.w327327 w (β := β) (X := fun α o => Y o α) hY (hX.1.v908891 w074646.1) w495644 hSp (n := n)
      fun α => hm (Sum.inr α)
  letI := w747018
  letI := w068523
  letI := w557828
  have w030778 : w369767 fun o α => E' α o := w572606 w950780
  have w846615 : w704569 (fun o α => E' α o)
      (fun o => ((fun α => Y o α), (fun α => E' α o), (fun α => Q' α o))) := fun o o' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have w711157 : Indep (fun o α => E α o) (fun o α => E' α o) :=
    (w336288.mono w846615 fun o o' h => congrArg Prod.snd h).symm
  refine ⟨E, E', ⟨w695882 w074646 w030778 w711157, ?_⟩, ?_⟩
  · rintro (α | α)
    · refine le_trans (v724198.w344807 (B := fun o => X α o ≠ dec α (E α o, Q α o)) fun o ho heq => ho ?_)
        ((w774699 α).trans (w808357 hS (w604799 (Sum.inl α))))
      show E α o = w.w293067 P n (w136914 (w.v072991 β) (X α o))
      rw [heq, w554030]
    · refine le_trans (v724198.w344807 (B := fun o => Y o α ≠ w952105 α (E' α o, Q' α o)) fun o ho heq => ho ?_)
        ((w582792 α).trans (w808357 hS (w604799 (Sum.inr α))))
      show E' α o = w.w293067 P n (w136914 (w.v072991 β) (Y o α))
      rw [heq, w813456]
  · refine w336288.mono w846615 fun o o' h => ?_
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    funext α
    show w136914 (w.v072991 β) (X α o) = w136914 (w.v072991 β) (X α o')
    rw [congrFun h.1 α]

end w883580.Field.v690086
