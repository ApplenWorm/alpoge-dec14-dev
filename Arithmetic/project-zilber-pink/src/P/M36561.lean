import P.M74246
import P.M66878
import P.M49428
import P.M26108

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

namespace w661382

theorem w540759 {σ : Type} [DecidableEq σ] (Z : σ → v936915) (α γ : σ) : w519805 Z α γ 1 0 = Z := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [w519805]
  · simp [w519805, Function.update_of_ne hx]

theorem w829166 {σ : Type} [DecidableEq σ] (Z : σ → v936915) (α γ : σ) (β χ : ℤ) :
    w519805 Z α γ β χ = fun x ω =>
      (fun (x : σ) (v : σ → ℤ) => if x = α then β * v α + χ * v γ else v x) x fun y => Z y ω := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [w519805]
  · simp [w519805, hx, Function.update_of_ne hx]

theorem w774405 {σ : Type} (g : w354531) (Z : σ → v936915) : w060389 g⁻¹ (w060389 g Z) = Z := by
  funext α
  exact w357961.w080701.w046331.w455801 g (Z α)

theorem w819358 {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : w036615 dep, G.w036615.v153197 b₀ = l ∧ G.w036615.v879376 b₀ = 0 ∧ ∀ β : w036615 dep, G.w036615.v153197 β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by show 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

theorem w783825 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : w536022 dep → v936915) (z : ι → ℤ) (l : ι)
    (b₀ : w036615 dep) (hb₀ : G.w036615.v153197 b₀ = l) (huniq : ∀ β : w036615 dep, G.w036615.v153197 β = l → β = b₀) :
    w519805 (G.v099498 dep z F) (b₀, false) (b₀, true) 1 (-z l) = G.v099498 dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [w519805, G.v099498]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp [w519805, G.v099498, hb₀]
    · have hl : G.w036615.v153197 β ≠ l := fun h => hβ (huniq β h)
      simp [w519805, G.v099498, hβ, hl]

end w661382

theorem w443730 : w818701 := by
  intro w763812 w850199 w514295 w223887 w806775 w257786 w343190 w678402 w855470 w791201
  intro A d n ι _ _ K dep τ a w739279 shape V z l u g b s hz w578199 w147078 hu hg0 w298011 hs
  have hN : K.w306008 := w739279.num
  obtain ⟨b₀, w464050, w745716, w785404⟩ := w661382.w819358 w578199
  have w718680 : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [w464050]
    · have w061750 : G.w036615.v153197 β ≠ l := fun h => hβ (w785404 β h)
      simp [hβ, w061750]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : w036615 dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [w718680 β]
    constructor
    · split_ifs <;> simp
    · simp
  have w600210 : w660530 s (0 : w036615 dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [w718680 b₀, if_pos rfl]; norm_num)⟩
  have mk := w223887 K hN
  have rk := w806775 K hN (w536022 dep)
  have w072722 := w850199 K dep τ hN shape
  have w733344 := w514295 K dep τ hN shape
  obtain ⟨-, -, w357695, -, w802614, -⟩ := w763812.var
  obtain ⟨e1, e2, -⟩ := w763812.steps
  have w673434 := w763812.exact.w673434
  obtain ⟨w181829, hrp, hD, -, -⟩ := V.rep s 0 hwk
  have w425870 : w004246 (fun j : Fin n => G.wt dep s 0 ((b₀, false), j))
      (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) := by
    have e₁ : (fun j : Fin n => G.wt dep s 0 ((b₀, false), j)) = w544844 (G.w036615.v879376 b₀) (0 + 1) := by
      funext j
      simp [G.wt, w544844, w745716, w718680]
    have e₀ : (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) = w544844 (G.w036615.v879376 b₀) 0 := by
      funext j
      simp [G.wt, w544844, w745716]
    rw [e₁, e₀]
    exact w072722.w903596 b₀ 0
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (w733344.w443029 1 s 0 hwk).2
    have h₂ := hN.w189020 (i := 1) (j := 28) (by norm_num)
    have h₃ := hN.w955518
    rw [pow_one] at h₂
    linarith
  have w459568 : K.w895110 (w060389 (a.mv z) a.F) a.w975828 (b₀, false) (b₀, true) (G.wt dep s 0) (a.mv z • V.x s 0) :=
    { w024166 := w357695 a.F a.w975828 0 a.w024166 (a.mv z)
      w641148 := fun δ => (a.size δ).2
      card := w072722.card.2.2
      ne := by simp
      w938749 := a.w938749 b₀
      w456294 := (mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).2.2.2.1 w181829
      w460362 := rk.mv a.F _ _ _ _ _ (a.mv z) a.w024166.1 hrp
      w281353 := w425870
      sum := hsum }
  obtain ⟨h, hrep, hcon⟩ := w739279.con _ _ _ _ _ _ w459568
  have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have w436055 : ((z l : ℤ) : ℝ) ≤ Real.exp (3 * K.J) := by
    have h₁ := hz l
    have h₂ : ((a.q : ℕ) : ℝ) ^ a.w892880 l = Real.exp (a.w892880 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₃ : a.w892880 l * Real.log (a.q : ℕ) ≤ 2 * K.J := (a.w382937 l).2
    have h₄ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.w705503.le (hN.v523752 12)
    calc ((z l : ℤ) : ℝ) ≤ |((z l : ℤ) : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := h₁
      _ = Real.exp (a.w892880 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by rw [h₂, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg w147078.le⟩
  have w657051 : 0 < s₀ := by omega
  have w326349 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact Int.natCast_dvd_natCast.mp hu
  have w242310 : (s₀ : ℝ) = ((z l : ℤ) : ℝ) := by
    rw [← hs₀]
    simp
  have w024330 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := w242310 ▸ w436055
  have w749088 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have w225177 : Real.log u ≤ 3 * K.J := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rw [hu0, Nat.cast_zero, Real.log_zero]
      linarith [hN.w705503]
    · have hle : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd w657051 w326349
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hu0)]
      linarith
  have w053627 : 2 ≤ K.k := hN.nodes.1
  have w306636 : 0 < K.k := by omega
  have w942730 : (0 : ℝ) < K.k := by exact_mod_cast w306636
  obtain ⟨hC₁, hC₂, w163632, -⟩ := hN.w317795
  have w018247 : 0 ≤ g * K.sig := mul_nonneg hg0 hN.w815583.le
  have w857813 : 1 ≤ K.w485201 4 := hN.w829988 (by norm_num)
  have w251242 : (K.k : ℝ) * (2 * K.w485201 60) ≤ K.k * K.w485201 52 := by
    have h₁ := hN.w059576 (i := 59) (j := 60) (by norm_num)
    have h₂ := hN.w841343 (i := 52) (j := 59) (by norm_num)
    have h₃ := hN.w317451 60
    exact mul_le_mul_of_nonneg_left (by linarith) w942730.le
  have w634409 : (K.k : ℝ) * (2 * K.w485201 60) ≤ K.k * K.w485201 50 := by
    have h₁ := hN.w841343 (i := 50) (j := 52) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ w942730.le
    linarith
  have w586426 : 2 ≤ K.Q ^ 10 := by
    have := hN.w695891 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have w987972 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.w695891 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  obtain ⟨c, hc₁, hc₂, w916902⟩ := hcon s₀ u ⌈g * K.sig⌉₊ (K.k * ⌈K.w485201 4⌉₊)
    ((K.k : ℤ) * V.w499190 s 0 b - ((K.k * ⌈K.w485201 4⌉₊ : ℕ) : ℤ)) w657051 w326349 (Nat.mul_pos w306636 w163632)
  have w431313 : (K.k : ℤ) * V.w499190 s 0 b - (K.k : ℤ) * (⌈K.w485201 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have w398000 : c ≤ (K.k : ℤ) * V.w499190 s 0 b := by
    push_cast at hc₂
    linarith
  have w865293 : (K.k : ℝ) * (V.w499190 s 0 b : ℝ) - (K.k : ℝ) * (⌈K.w485201 4⌉₊ : ℝ) < c := by exact_mod_cast w431313
  have w783691 : (c : ℝ) ≤ (K.k : ℝ) * (V.w499190 s 0 b : ℝ) := by exact_mod_cast w398000
  have w695075 : -(⌈K.w485201 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.w499190 s 0 b ∧ (c : ℝ) / K.k - V.w499190 s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.w499190 s 0 b = ((c : ℝ) - K.k * V.w499190 s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ w942730]
      linarith
    · rw [div_le_iff₀ w942730]
      linarith
  have w190968 : |(c : ℝ) / K.k - V.w499190 s 0 b| ≤ 2 * K.w485201 4 := by
    rw [abs_le]
    constructor <;> linarith [w695075.1, w695075.2]
  have hw₁ := V.w247121 s 0 b
  have hw₂ := V.w247121 s 0 (b - g)
  have hG₁ : g * K.sig ≤ (⌈g * K.sig⌉₊ : ℝ) := Nat.le_ceil _
  have hG₂ : (⌈g * K.sig⌉₊ : ℝ) < g * K.sig + 1 := Nat.ceil_lt_add_one w018247
  have w302935 : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - (⌈g * K.sig⌉₊ : ℝ) * (K.k : ℝ) := by
    push_cast
    ring
  have w967783 : |(((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.w499190 s 0 (b - g)| ≤ 5 * K.w485201 4 := by
    have e : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - ⌈g * K.sig⌉₊ := by
      rw [w302935]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    constructor <;> linarith [w695075.1, w695075.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  have w041105 := hrep 0 (by rw [Nat.cast_zero]; exact (Real.exp_pos _).le)
  rw [Nat.cast_zero, neg_zero, w661382.w540759] at w041105
  have w253253 : K.w765278 (G.v099498 dep z a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h 0) (K.k * K.w485201 52) 90 2 :=
    rk.mono _ _ _ _ _ _ _ _ _ (rk.off _ _ _ _ _ 97 _ (a.w616100 z hz) w041105) w251242 (by norm_num) le_rfl
  have w266882 := rk.mv _ _ _ _ _ _ (a.mv z)⁻¹ w459568.w024166.1 w041105
  rw [w661382.w774405] at w266882
  have hHL := w343190 a hN shape K.k s 0 ((a.mv z)⁻¹ • h 0) w306636 hwk
    (rk.mono _ _ _ _ _ _ _ _ _ w266882 w634409 (by norm_num) w586426)
  rw [(mk.mv (a.mv z)⁻¹ (h 0) w041105.1.1).1] at hHL
  rw [(mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).1] at w916902
  have w511373 : w932892 (w519805 (w060389 (a.mv z) a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ)))
      (w519805 (G.v099498 dep z a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ))) K.π := by
    rw [w661382.w829166, w661382.w829166]
    exact w802614 _ _ _ (a.w616100 z hz)
      (fun x v => if x = (b₀, false) then 1 * v (b₀, false) + -(s₀ : ℤ) * v (b₀, true) else v x)
  have w267843 := rk.off _ _ _ _ _ 97 _ w511373 (hrep s₀ w024330)
  rw [hs₀, w661382.w783825 a.F z l b₀ w464050 w785404] at w267843
  have w500537 : ∀ β, s β ≤ (0 : w036615 dep → ℝ≥0) β ∨ Function.update z l 0 (G.w036615.v153197 β) = 0 := by
    intro β
    by_cases hβ : G.w036615.v153197 β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β, if_neg hβ]
      simp
  have w230692 : K.w765278 (G.v099498 dep (0 : ι → ℤ) a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h s₀) (K.k * (2 * K.w485201 60)) 97 2 := by
    rw [w257786 K a.F (0 : ι → ℤ) s 0 _ _ _ _ _ (fun _ => Or.inr rfl)]
    rwa [w257786 K a.F (Function.update z l 0) s 0 _ _ _ _ _ w500537] at w267843
  have ts₁ := w678402 a hN shape K.k 2 z s 0 (h 0) c (V.w499190 s 0 b) (2 * K.w485201 4) w306636 w600210 w253253 w190968
  have ts₂ := w678402 a hN shape K.k 2 0 s 0 (h s₀) (c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ)) (V.w499190 s 0 (b - g))
    (5 * K.w485201 4) w306636 w600210 (rk.mono _ _ _ _ _ _ _ _ _ w230692 w251242 (by norm_num) le_rfl) w967783
  rw [w302935] at ts₂
  have w824459 : a.w668408 0 := fun l' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have w674005 := ((w791201 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, w600210⟩).1
  have w389710 := ((w791201 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨w824459, w600210⟩).1
  have dA := (w855470 a hN shape).2 _ _ (a.w411932 z s 0 (V.w499190 s 0 b)) _ _ _ _ w674005 ts₁ w987972.1
  have w187344 := (w855470 a hN shape).2 _ _ (a.w411932 0 s 0 (V.w499190 s 0 (b - g))) _ _ _ _ ts₂ w389710 w987972.2
  have w646646 := (e1 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
    ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (Nat.cast_nonneg _)).1
  have hmid : w175802.w862484 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
      ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ 5 * K.w485201 5 * K.J := by
    have w728137 : K.w485201 4 * K.w485201 5 = K.w485201 9 * K.lam := by
      rw [v479324.w306008.w418016]
    have w077346 : K.J ≤ K.k * K.w485201 9 * K.lam * K.J := by
      have h₁ : (1 : ℝ) ≤ K.k := by exact_mod_cast w306636
      have h₂ : (1 : ℝ) ≤ K.k * K.w485201 9 * K.lam :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (hN.w829988 (by norm_num)))
          hN.w582702
      exact le_mul_of_one_le_left hN.w705503.le h₂
    have w264636 : (K.k : ℝ) * (K.w485201 60 * K.lam * K.J) ≤ K.k * (K.w485201 9 * K.lam * K.J) := by
      have h₁ := hN.w841343 (i := 9) (j := 60) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.w885716.le) hN.w705503.le
      exact mul_le_mul_of_nonneg_left h₂ w942730.le
    have w732115 := mul_le_mul_of_nonneg_left hD w942730.le
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ w942730.le) w646646
    push_cast at w916902
    have key : (K.k : ℝ) * K.w485201 4 * w175802.w862484 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
        ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ (K.k : ℝ) * K.w485201 4 * (5 * K.w485201 5 * K.J) := by
      have e : (K.k : ℝ) * K.w485201 4 * (5 * K.w485201 5 * K.J) = 5 * (K.k * K.w485201 9 * K.lam * K.J) := by
        rw [show (K.k : ℝ) * K.w485201 4 * (5 * K.w485201 5 * K.J) = 5 * (K.k * (K.w485201 4 * K.w485201 5) * K.J) by ring, w728137]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left key (mul_pos w942730 (hN.w317451 4))
  have hmono := (w673434 A d a.q _ _ ts₁.1 ts₂.1).1 u (g * K.sig) _ w018247 hG₁
  have w131380 : K.sig ≤ K.lam := by linarith [hN.w861241.2, hN.w885716]
  have w985744 : g * K.sig ≤ K.Q * K.lam := mul_le_mul w298011 w131380 hN.w815583.le hN.w955518.le
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.v170258 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.v170258 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have w308160 := hN.w885716.ne'
  have hq4 := (hN.w654653 4).ne'
  have hq3 := (hN.w654653 3).ne'
  have hr₁ : 2 * (2 * K.w485201 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [v479324.w306008.w759747]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.w485201 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [v479324.w306008.w759747]
    field_simp
    ring
  have hd : w919496.v560712 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + w919496.v560712 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [hr₁] at dA
    rw [hr₂] at w187344
    refine (add_le_add dA w187344).trans ?_
    have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hd₁ : w919496.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) ≤ w919496.v560712 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) := by
    rw [w919496.w189959]
    linarith [w919496.w858848 ((h 0).step c) (V.val ⟨z, s, 0, b⟩)]
  have hd₂ : w919496.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ w919496.v560712 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) := by
    rw [w919496.w189959]
    linarith [w919496.w858848 (V.val ⟨0, s, 0, b - g⟩) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k))]
  have hrel : w919496.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + w919496.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    linarith
  have w499321 : 0 ≤ w919496.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + w919496.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) :=
    add_nonneg (w919496.w858848 _ _) (w919496.w858848 _ _)
  have w234761 : Real.log u * (g * K.sig) * (w919496.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + w919496.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) ≤
      90 * K.w485201 3 * K.J := by
    have h₁ : Real.log u * (g * K.sig) ≤ 3 * K.J * (K.Q * K.lam) :=
      mul_le_mul w225177 w985744 w018247 (by linarith [hN.w705503])
    have h₂ := mul_le_mul h₁ hrel w499321
      (by have := hN.w705503; have := hN.w955518; have := hN.w885716; positivity)
    have e : 3 * K.J * (K.Q * K.lam) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.w485201 3 * K.J := by
      rw [v479324.w306008.w759747]
      field_simp
      ring
    linarith
  have hfin : 90 * K.w485201 3 * K.J + 5 * K.w485201 5 * K.J ≤ 3 * K.w485201 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.w059576 (i := 2) (j := 3) (by norm_num)) hN.w705503.le
    have h₂ := mul_le_mul_of_nonneg_right (hN.w059576 (i := 2) (j := 5) (by norm_num)) hN.w705503.le
    have h₃ := mul_pos (hN.w317451 2) hN.w705503
    linarith
  calc w175802.w862484 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩)
      ≤ w175802.w862484 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + w175802.w862484 A u (g * K.sig) ((h 0).step c) (V.val ⟨0, s, 0, b - g⟩) :=
        e2 A u (g * K.sig) _ _ _ w018247
    _ ≤ w175802.w862484 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (w175802.w862484 A u (g * K.sig) ((h 0).step c) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) + w175802.w862484 A u (g * K.sig) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add le_rfl (e2 A u (g * K.sig) _ _ _ w018247)
    _ ≤ Real.log u * (g * K.sig) * w919496.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (5 * K.w485201 5 * K.J + Real.log u * (g * K.sig) * w919496.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add (e1 A u (g * K.sig) _ _ w018247).2
          (add_le_add (hmono.trans hmid) (e1 A u (g * K.sig) _ _ w018247).2)
    _ = Real.log u * (g * K.sig) * (w919496.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + w919496.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) +
        5 * K.w485201 5 * K.J := by ring
    _ ≤ 90 * K.w485201 3 * K.J + 5 * K.w485201 5 * K.J := by linarith
    _ ≤ 3 * K.w485201 2 * K.J := hfin

end w439130.E.w816080
