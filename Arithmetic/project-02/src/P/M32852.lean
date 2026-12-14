import P.M98376
import P.M89658
import P.M40766
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w932892 w060389)
open w439130.E.w816080 (v987712 v405171)
open w439130.G (w036615 w536022)

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w726475 (hN : K.w306008) (hS : v088177 K dep τ) (hR : w240415 K dep τ)
    {R : v162585 K dep τ} {q : Nat.Primes} {m : ℕ} (hg : w767388 R q m) (l : ι) :
    τ l * K.J ≤ (m * v153280 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * v153280 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.w825512 l
  have hcast : ((m * v153280 K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (v153280 K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have w663348 := hN.w846178.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.w189020 (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.w085039
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.w628091 K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.v170258 hN.w705503.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.w705503.le (hN.w654653 60).le
  have w262360 : 0 ≤ K.L := hN.w848826.le
  have w846707 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have w038255 : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have w942115 : (0 : ℝ) ≤ v153280 K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (v153280 K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have w055743 : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have w364312 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo w942115, mul_le_mul_of_nonneg_right h3 w364312,
      mul_le_of_le_one_left w055743 w038255]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) w038255
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL w942115,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) w262360,
      mul_le_mul_of_nonneg_right hp w262360]

omit [DecidableEq ι] in
private theorem w820838 (hR : w240415 K dep τ) :
    v405171 (fun β : w036615 dep => v929462 K dep τ (β, false)) fun β => (Sum.inr (β, true) : w529675 K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.w999859 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.w999859
    (show v929462 K dep τ (β, false) = v929462 K dep τ (β', true) from h))).2

private theorem w282390 (hN : K.w306008) (hR : w240415 K dep τ) {R : v162585 K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : w767388 R q m) {z : ι → K.C → ℤ}
    (hz : w878527 K q (fun l => m * v153280 K τ l) 2 z) (β : w036615 dep) (I : K.C) :
    |(z (G.w036615.v153197 β) I : ℝ)| * Real.exp (v115716 K dep τ (Sum.inr (β, true)) + K.w922789) ≤
      Real.exp (v115716 K dep τ (v929462 K dep τ (β, false)) - K.v187697 I) := by
  have hX : v115716 K dep τ (Sum.inr (β, true)) = K.w922789 := rfl
  have hW : v115716 K dep τ (v929462 K dep τ (β, false)) = K.w085161 + (top K τ (G.w036615.v153197 β) : ℕ) * K.L :=
    hR.w839370 β _ le_rfl
  have htop := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (hR.top_mem (G.w036615.v153197 β)).1) hN.w848826.le
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have w663348 := hN.w846178.1
  have hzs := hN.w846178.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (v153280 K τ (G.w036615.v153197 β) : ℕ) := Nat.cast_nonneg _
  have w462571 : ((q : ℕ) : ℝ) ^ (m * v153280 K τ (G.w036615.v153197 β)) ≤
      Real.exp ((v153280 K τ (G.w036615.v153197 β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (v153280 K τ (G.w036615.v153197 β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (v153280 K τ (G.w036615.v153197 β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.w036615.v153197 β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * v153280 K τ (G.w036615.v153197 β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.v187697 I)) :=
    (hz (G.w036615.v153197 β) I).trans (mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (hN.w479782 _ I)) (by positivity)) (by positivity) (by norm_num))
  have h2 : (2 : ℝ) ≤ Real.exp K.w922789 := by linarith [Real.add_one_le_exp K.w922789]
  calc |(z (G.w036615.v153197 β) I : ℝ)| * Real.exp (K.w922789 + K.w922789)
      ≤ Real.exp K.w922789 * (Real.exp ((v153280 K τ (G.w036615.v153197 β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.v187697 I)) * Real.exp (K.w922789 + K.w922789) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right w462571 (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.w922789 + (v153280 K τ (G.w036615.v153197 β) : ℕ) * K.L + (K.J / (K.Q : ℝ) ^ 12 - K.v187697 I) +
          (K.w922789 + K.w922789)) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

private theorem w080112 (hN : K.w306008) (Z : w529675 K dep × K.C → v936915) :
    w932892 (w060389 1 Z) (v987712 (w642389 K dep τ 0) Z) K.π := by
  have e1 : w060389 1 Z = Z := rfl
  have e2 : v987712 (w642389 K dep τ 0) Z = Z := by
    funext x ω
    simp [v987712, w642389, w759218]
  rw [e1, e2]
  simp [w932892, w357961.w080701.v780494, hN.w987722.1.le]

private theorem w869390 (w965514 : w390995 K dep τ) {R : v162585 K dep τ} {g : w354531}
    {z : ι → K.C → ℤ} {p : ℝ} (h : w932892 (w060389 g R.Z) (v987712 (w642389 K dep τ z) R.Z) p) :
    w932892 (w060389 g R.F) (v987712 (w093002 K dep z) R.F) p := by
  have w428092 := w439130.E.w730737.2.2.2.2.1 _ _ _ h
    (fun (α : w536022 dep × K.C) v => v (Prod.map (v929462 K dep τ) id α))
  have e : v987712 (w093002 K dep z) R.F =
      fun α ω => v987712 (w642389 K dep τ z) R.Z (Prod.map (v929462 K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (w965514.w727057 z fun x => R.Z x ω) α).symm
  rw [e]
  exact w428092

theorem w220075 : w041107 := by
  intro w845738 w045178 w332441 A n ι _ _ K dep τ hN hS R q m hg
  have hR := w845738 K dep τ hN hS
  have w965514 := w045178 K dep τ hN hS
  refine ⟨fun l => w726475 hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : w354531, w878527 K q (fun l => m * v153280 K τ l) 2 z →
      w932892 (w060389 g R.Z) (v987712 (w642389 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : w878527 K q (fun l => m * v153280 K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((w332441 K hN).2 R.Z (v115716 K dep τ) R.w024166 hR.card.1).2.2
        (fun β : w036615 dep => v929462 K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.w036615.v153197 β)) (w820838 hR) (fun _ => le_rfl) (w282390 hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold w932892 at hg' ⊢
      exact hg'.trans (by linarith [hN.w987722.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : w932892 (w060389 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (v987712 (w642389 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact w080112 hN R.Z
    · exact Classical.choose_spec (hex z) hz
  refine ⟨fun l hl => funext fun I => hN.w579607 (c := (2 : ℕ)) (I := I) (w617458 hN hR hg hl)
    (by norm_num) ?_, key, w869390 w965514 key⟩
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 q.2.pos)]
  exact hz l I

end w439130.w906888.w682013.v992012
