module
public import P.M25208
public import P.M63914
public import P.M52190
public import P.M26297
public import P.M37703

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

namespace w169977
variable (L : w169977)

def w023968 (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def w504901 {g : w566519} {Lp : ℕ} (t : v298554 g Lp) (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ → ℝ → ℝ≥0 :=
  fun α => (t.trunc (L.n - L.w023968 k α)).w321324

def w555287 (k : ℕ) (v : w131897 → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → w131897 → ℤ :=
  fun α => α.elim v fun β => L.w299127 k (L.w023968 k (some β))

def w431787 (c : ℤ) (k : ℕ) (v : w131897 → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → w131897 → ℤ :=
  fun α => α.elim v fun β => L.w143513 c k (L.w023968 k (some β))


private theorem w401194 (k : ℕ) (hk : k < L.n) (v : w131897 → ℤ) :
    L.w555287 k v = fun α => α.elim v fun β => w136914 (w667124.w038799 L k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (w667124.w935623 L k hk (.inl a)).symm
  · exact (w667124.w935623 L k hk (.inr b)).symm

private theorem w767137 {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (v : w131897 → ℤ) :
    L.w431787 c k v = fun α => α.elim v fun β => w136914 (w667124.w947571 L c k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (w667124.w920887 L hc k hk (.inl a)).symm
  · exact (w667124.w920887 L hc k hk (.inr b)).symm

theorem w811660 (hR : w327258) : ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519) (Lp : ℕ) (t : v298554 g Lp)
    (L : w169977) (G₀ e₀ ε₀ : ℝ), L.w077896 c sc g t G₀ e₀ ε₀ → ∀ k < L.n,
    (∀ x x' : w.A.M.F, w.w937997 sc (L.w504901 t k) (L.w555287 k (w136914 (L.X k))) x →
      w.w937997 sc (L.w504901 t k) (L.w555287 k (L.w641148 k)) x' →
      dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • x')) ((w.A.pl L.q₀).v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.A.M.F, w.w937997 sc (L.w504901 t k) (L.w431787 c' k (w136914 (L.X k))) x →
      w.w937997 sc (L.w504901 t k) (L.w431787 c' k (L.small (L.w603930 c') k)) x' →
      dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • x')) ((w.A.pl L.q₀).v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g Lp t L G₀ e₀ ε₀ hF k hk => ?_⟩
  have hq : ∀ e, NeZero ((L.q₀ : ℕ) ^ e) := w667124.w741703 L
  have hτ := sc.w282656
  have hT := sc.w487912
  obtain ⟨w271445, hj0⟩ : ∃ j : Fin (L.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨l, w239942, w667311⟩ := t.w025007 (r := L.n - k) (by omega) (by rw [hF.n_eq]; omega)
  have e1 : L.n - L.w023968 k (some (.inr w271445)) = L.n - k - 1 := by simp only [w023968, hj0]; omega
  have hw1 : ∀ i, l ≤ i → i < l + Lp → (t.trunc (L.n - L.w023968 k none)).f i =
      (t.trunc (L.n - L.w023968 k (some (.inr w271445)))).f i + 1 := by
    rw [e1]
    exact w239942
  have w503105 : ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc (L.n - L.w023968 k none)).f i =
      (t.trunc (L.n - L.w023968 k (some (.inr w271445)))).f i := by
    rw [e1]
    exact w667311
  have hf : ∀ (α : Option (Fin k ⊕ Fin (L.n - k))) i, (t.trunc (L.n - L.w023968 k α)).f i ≤ sc.n :=
    fun α i => (t.w440580 _ i).trans ((Nat.sub_le _ _).trans hF.w804391)
  have hcard : (Fintype.card (Option (Fin k ⊕ Fin (L.n - k))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (L.n - k) + 1 = L.n + 1 by omega]
    push_cast
    linarith [hF.card_le]
  have w800715 : (Fintype.card ((w667124.w502714 L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (w667124.w060026 L k)).trans (w667124.w561247 L hF (by nlinarith))
  have w539582 : (Fintype.card ((w667124.w884313 L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (w667124.w605858 L k)).trans (w667124.w561247 L hF (by nlinarith))
  have hN : ((L.w990750 k : ℕ) : ℝ) ≤ Real.exp sc.T := by
    have : 2 * L.b * (L.n - k - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact (w667124.w004840 L hF (e := L.b + 2 * L.b * (L.n - k - 1) + L.b₀) (by have := L.w903563; omega)
      (by omega)).2
  have w265392 : 1 / (L.u : ℝ) ≤ sc.τ / 4 := by
    have h := hF.w432583
    have hu : (0 : ℝ) < L.u := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
    have hn : (0 : ℝ) ≤ L.n := by positivity
    rw [div_le_iff₀ hu] at h ⊢
    nlinarith
  have w423175 : (2 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.two_le
  have w823810 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
  have w966046 : ∀ Y : w131897 → ℤ, v780494 (fun ω => w136914 (L.X k) ω ≠ w136914 (L.X k) ω + (0 : ℤ) * Y ω) ≤ sc.τ / 4 := by
    intro Y
    rw [w063112.w030168 fun ω h => h (by simp)]
    linarith
  have w918428 : ∀ a : Fin k, w704569 (L.X a) ((w667124.low L k)) := fun a ω ω' e =>
    congrFun e ⟨⟨a, by have := a.2; omega⟩, a.2⟩
  have w965036 : ∀ a : Fin k, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ ((L.w990750 a : ℕ) : ℝ) ∧
      ((L.w990750 a : ℕ) : ℝ) ≤ Real.exp sc.T := fun a => by
    have := a.2
    have : 2 * L.b * (L.n - a - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact w667124.w004840 L hF (by have := L.w903563; omega) (by omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have := w667124.w923587 L k
    rw [dist_comm]
    refine H w sc g hF.w654594 L.q₀ hF.w993878 (Fin k) (Fin (L.n - k)) w271445 hcard
      (fun α => t.trunc (L.n - L.w023968 k α)) (fun _ _ => rfl) hf l Lp hw1 w503105 hF.w599225
      (L.w990750 k) ((w667124.w502714 L k)) ((w667124.w884313 L k)) (L.X k) ((w667124.low L k)) ((w667124.high L k)) w800715 w539582 ((w667124.w044136 L k hk))
      ((w667124.w456020 L k)) ((w667124.w038799 L k)) ?_ w918428 ?_ ?_ ?_ ?_ hN 0 (L.s : ℤ) ?_ w823810 ?_ (w136914 (L.X k)) (L.w641148 k)
      (w667124.w950697 (w667124.w790065 L hk)) ?_ (w966046 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact w667124.w790065 L (by have := a.2; omega)
      · exact L.w792467 (by have := b.2; omega)
    · intro b ω ω' e
      have := b.2
      refine w667124.w713388 (L.w148365 (k := k + 1 + b) (by omega)) ω ω' ?_
      simp only [w667124.high, Prod.mk.injEq] at e
      exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.1
    · rintro (a | b)
      · exact w965036 a
      · have : 2 * L.b * (L.n - (k + 1 + b)) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
        exact w667124.w004840 L hF (by have := L.w903563; omega) (by omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.w162468 hk.le ((P : ℕ) ^ sc.n)
      refine w667124.w358492 L k hk ((w667124.w038799 L k)) (L.w299127 k) ((w667124.w935623 L k hk)) _ E hE (hpr.trans ?_)
      have := w667124.w951542 L hF hP
      have : (0 : ℝ) ≤ 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
      linarith
    · refine w667124.w754888 L hF ?_
      rw [hj0, add_zero, Nat.sub_sub]
      omega
    · refine Int.modEq_iff_dvd.mpr ?_
      simp only [s]
      push_cast
      rw [sub_zero]
      exact dvd_pow_self _ (by have := L.w773154; omega)
    · rw [Int.cast_abs]
      have hs : (1 : ℝ) + |((L.s : ℤ) : ℝ)| ≤ (((L.q₀ : ℕ) ^ (2 * L.b + 1) : ℕ) : ℝ) := by
        simp only [s]
        push_cast
        rw [abs_of_nonneg (by positivity), pow_succ]
        have : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ (2 * L.b) := one_le_pow₀ (by linarith)
        nlinarith
      have hE : 2 * L.b + 1 ≤ 2 * L.b * L.n + L.b + L.b₀ + L.b₁ := by
        have := L.w142979
        have := L.w773154
        omega
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact hs.trans (w667124.w561247 L hF (hE.trans (Nat.le_mul_of_pos_left _ (by omega))))
    · rw [← L.w058114 hk.le]
      exact w667124.w950697 (L.w792467 hk.le)
    · have e : w136914 ((w667124.w038799 L k) (.inr w271445)) = L.w641148 (k + 1) := by
        rw [w667124.w935623 L k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [e]
      exact (L.w622658 hk).trans w265392
    · rw [L.w401194 k hk] at hx
      exact hx
    · rw [L.w401194 k hk] at hx'
      exact hx'
  · have := w667124.w218709 L k
    rw [dist_comm]
    refine H w sc g hF.w654594 L.q₀ hF.w993878 (Fin k) (Fin (L.n - k)) w271445 hcard
      (fun α => t.trunc (L.n - L.w023968 k α)) (fun _ _ => rfl) hf l Lp hw1 w503105 hF.w599225
      (L.w990750 k) ((w667124.w502714 L k)) ((w667124.w884313 L k)) (L.X k) ((w667124.low L k)) ((w667124.high L k)) w800715 w539582 ((w667124.w044136 L k hk))
      ((w667124.w786284 L k)) ((w667124.w947571 L c' k)) ?_ w918428 ?_ ?_ ?_ ?_ hN 0
      (if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c') ?_ w823810 ?_ (w136914 (L.X k))
      (L.small (L.w603930 c') k) (w667124.w950697 (w667124.w790065 L hk)) ?_ (w966046 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact w667124.w790065 L (by have := a.2; omega)
      · have := b.2
        show w369767 (w398963 _ (L.w143513 c' k (k + 1 + b)))
        by_cases h : k + 1 + (b : ℕ) < L.n
        · refine w667124.w319394 (m := L.w990750 (k + 1 + b)) (by simp [w667124.w786284, h]) ?_
          rw [w667124.w931669 L c' (by omega) h]
          exact L.w125368 hc' h
        · refine w667124.w319394 (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [w667124.w786284, h]) ?_
          rw [show k + 1 + (b : ℕ) = L.n by omega, w667124.w471260 L c' hk, w667124.w528443 L]
          exact w667124.w706261 L
    · intro b ω ω' e
      have := b.2
      show w398963 _ (L.w143513 c' k (k + 1 + b)) ω = w398963 _ (L.w143513 c' k (k + 1 + b)) ω'
      simp only [w667124.high, Prod.mk.injEq] at e
      by_cases h : k + 1 + (b : ℕ) < L.n
      · rw [w667124.w931669 L c' (by omega) h]
        refine w667124.w713388 (L.w162941 c' (k := k + 1 + b) (by omega)) ω ω' ?_
        exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.2
      · rw [show k + 1 + (b : ℕ) = L.n by omega, w667124.w471260 L c' hk]
        simp only [w398963, w136914, e.2.2]
    · rintro (a | b)
      · exact w965036 a
      · have := b.2
        simp only [w667124.w786284, Sum.elim_inr]
        split_ifs with h
        · have : 2 * L.b * (L.n - (k + 1 + b) - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
          exact w667124.w004840 L hF (by have := L.w903563; omega) (by omega)
        · exact w667124.w004840 L hF le_rfl (by have := L.w903563; omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.w286444 hc' hk.le ((P : ℕ) ^ sc.n)
      exact w667124.w358492 L k hk ((w667124.w947571 L c' k)) (L.w143513 c' k) ((w667124.w920887 L hc' k hk)) _ E hE
        (hpr.trans (w667124.w951542 L hF hP))
    · simp only [w667124.w786284, Sum.elim_inr]
      rw [hj0, add_zero]
      split_ifs with h
      · refine w667124.w754888 L hF ?_
        have : 2 * L.b * (L.n - k - 1) = 2 * L.b * (L.n - (k + 1) - 1) + 2 * L.b := by
          rw [show L.n - k - 1 = L.n - (k + 1) - 1 + 1 by omega, mul_add, mul_one]
        omega
      · refine w667124.w754888 L hF ?_
        have := L.w903563
        rw [show L.n - k - 1 = 0 by omega]
        omega
    · refine Int.modEq_iff_dvd.mpr ?_
      split_ifs <;> simp
    · have hab : |((if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c' : ℤ) : ℝ)| ≤ (L.q₀ : ℕ) := by
        split_ifs
        · simp
        · rcases hc' with rfl | rfl <;> simp
      rw [Int.cast_abs, Real.log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ (w667124.w561247 L hF (e := 2) ?_)
      · rw [Nat.cast_pow]
        nlinarith
      · exact le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by have := L.w773154; omega))
    · rw [← L.w554645 hc' hk]
      exact w667124.w950697 (L.w125368 hc' hk)
    · have e : w136914 ((w667124.w947571 L c' k) (.inr w271445)) = L.w143513 c' k (k + 1) := by
        rw [w667124.w920887 L hc' k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (w667124.w301328 fun ω h => ?_) ((L.w518655 hc' hk).trans w265392)
      split_ifs at h with h1
      · rwa [w667124.w931669 L c' (by omega) h1] at h
      · have h2 : k + 1 = L.n := by omega
        have e2 : L.small (L.w603930 c') L.n = L.w603930 c' := by
          simp only [small, Nat.sub_self]
          rfl
        rw [h2, w667124.w471260      L c' hk] at h
        rw [h2, e2]
        intro h'
        apply h
        rw [h']
        simp only [w603930]
        ring
    · rw [L.w767137 hc' k hk] at hx
      exact hx
    · rw [L.w767137 hc' k hk] at hx'
      exact hx'

end w169977
end w883580
