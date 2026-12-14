import P.M89658
import P.M40766
import P.M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712 v405171 w544844)
open w439130.G (w036615 w536022)

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem w005373 (hR : w240415 K dep τ) :
    v405171 (fun β : w036615 dep => v929462 K dep τ (β, false)) fun β => (Sum.inr (β, true) : w529675 K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.w999859 h), fun β β' => ?_⟩
  change w473205 K dep β (v153280 K τ (G.w036615.v153197 β)) ≠ _
  exact hR.w799081 β β' _

omit [DecidableEq ι] in
private theorem w695656 (hR : w240415 K dep τ) (ω : ι → ℝ≥0) (β : w036615 dep)
    (h : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)) :
    (fun j => (v604374 K dep τ + w767357 K dep τ ω) (v929462 K dep τ (β, false), j)) =
      fun j => (v604374 K dep τ + w767357 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : w767357 K dep τ ω (v929462 K dep τ (β, false), j) = 0 := (hR.w806920 ω).1 (β, false) j
  change v604374 K dep τ (v929462 K dep τ (β, false), j) + w767357 K dep τ ω (v929462 K dep τ (β, false), j) =
    0 + w456816 K dep τ ω ((β, true), j)
  rw [h₁, hR.w005769 β j]
  simp [w456816, h]

theorem w118893 : w549199 := by
  intro w850199 w806775 w889512 w676694 w400779 A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := w850199 K dep τ hK hS
  have L := w806775 K hK R.Z (K.w581994 (w529675 K dep))
  have w908846 := (w889512 K).1 (w529675 K dep)
  have hloc := R.w024166.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.w118401 (Nat.le_self_pow (by norm_num) _))
  have w911673 : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.w118401 (Nat.le_self_pow (by norm_num) _))
  set top : w036615 dep → w529675 K dep := fun β => v929462 K dep τ (β, false)
  set bot : w036615 dep → w529675 K dep := fun β => Sum.inr (β, true)
  have hsep : v405171 top bot := w005373 hR
  have w799798 : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have w278189 : K.w765278 R.Z (K.w581994 _) (v604374 K dep τ + w767357 K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.w485201 60 + K.w485201 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.w595336 (R.w801304 ω) h2
  have w110218 : K.w765278 R.Z (w025540 top bot (fun _ => (0 : A.v129527)) (K.w581994 _)) (v604374 K dep τ + w767357 K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.w485201 60 + K.w485201 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.w381272 top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 w278189
  have w275348 := (w908846.w381272 top bot (fun β => z (G.w036615.v153197 β)) hsep).2.2 w799798 fun _ => 0
  have w325487 : w932892 (w060389 g R.Z) (v987712 (w642389 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := w806775 K hK R.Z (w025540 top bot (fun _ => (0 : A.v129527)) (K.w581994 (w529675 K dep)))
  have w398963 := L₀.carry R.Z (w642389 K dep τ z) _ g _ _ _ 99 1 _ hloc w325487 w275348 w110218
  have w744206 : K.w765278 R.Z (K.w581994 _) (v604374 K dep τ + w767357 K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.w485201 60 + K.w485201 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.w381272 top bot _ _ _ _ _ _ hsep fun β => ?_).1 w398963
    by_cases h : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => w499190 f l) (w695656 hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, v479324.val]
  have w002935 : K.S.w889322 R.Z ((10 : ℕ) * K.π) :=
    ((w676694 K hK).2 R.Z (v115716 K dep) R.w024166 hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := w400779 K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ w002935 w744206 w278189 (by norm_num) (by norm_num) w911673
  have one_le := hK.w829988 (i := 60) (by norm_num)
  have w959680 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.w485201 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.w752587 q m ω) (R.w752587 q m ω) ≤ m * (7 * K.w485201 60) := by
    unfold v162585.w752587
    rw [← (A.w504797 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 v887503.o).1]
    refine ((A.v132842 q).w995829 _ _).trans ?_
    rw [w058570.w527087, ← w058570.v050755, w903466.v039638, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left w959680 (Nat.cast_nonneg m)
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have w874352 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.w846178.1])
  have hfin : K.L * (7 * K.w485201 60) ≤ K.w485201 10 * K.J := by
    have e₁ := hK.w059576 (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.w317451 73
    have e₃ := v479324.w306008.w905924 (K := K) 60
    have w513829 := hK.w705503
    calc K.L * (7 * K.w485201 60) = 7 * (K.w485201 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.w485201 73 * K.J := by nlinarith
      _ ≤ K.w485201 10 * K.J := mul_le_mul_of_nonneg_right e₁ w513829.le
  calc Real.log (q : ℕ) * dist (g • R.w752587 q m ω) (R.w752587 q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.w485201 60)) := mul_le_mul_of_nonneg_left hν w463900
    _ = (m * Real.log (q : ℕ)) * (7 * K.w485201 60) := by ring
    _ ≤ K.L * (7 * K.w485201 60) := mul_le_mul_of_nonneg_right w874352 (by linarith)
    _ ≤ K.w485201 10 * K.J := hfin

end w439130.w906888.w682013.v992012

end

end

section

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
    |(z (G.w036615.v153197 β) I : ℝ)| * Real.exp (v115716 K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.w922789) ≤
      Real.exp (v115716 K dep (v929462 K dep τ (β, false))) := by
  have hX : v115716 K dep (Sum.inr (β, true)) = K.w922789 := rfl
  have hW : v115716 K dep (v929462 K dep τ (β, false)) = K.w085161 + (v153280 K τ (G.w036615.v153197 β) : ℕ) * K.L :=
    hR.w839370 β _ (hR.w825512 _).2.1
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
      2 * (((q : ℕ) : ℝ) ^ (m * v153280 K τ (G.w036615.v153197 β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.w036615.v153197 β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.w922789 := by linarith [Real.add_one_le_exp K.w922789]
  calc |(z (G.w036615.v153197 β) I : ℝ)| * Real.exp (K.w922789 + 2 * K.x * K.r + K.w922789)
      ≤ Real.exp K.w922789 * (Real.exp ((v153280 K τ (G.w036615.v153197 β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.w922789 + 2 * K.x * K.r + K.w922789) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right w462571 (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.w922789 + (v153280 K τ (G.w036615.v153197 β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.w922789 + 2 * K.x * K.r + K.w922789)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.w085161 + (v153280 K τ (G.w036615.v153197 β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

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
    · obtain ⟨g, hg'⟩ := ((w332441 K hN).2 R.Z (v115716 K dep) R.w024166 hR.card.1).2.2
        (fun β : w036615 dep => v929462 K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.w036615.v153197 β)) (w820838 hR) (w282390 hN hR hg hz)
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
  exact ⟨key, w869390 w965514 key⟩

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)

theorem w707226 : w305207 := by
  intro w167635 w908846 A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := w167635 K.S P (w346892 K dep z) E hP (((w908846 K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.v163401 P).act.hom h).app Unit ((K.S.v749107 (w346892 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.v749107 (w346892 K dep z) (G.wt dep s t) P E).step b
    rw [← w058570.w372066, ← w058570.v050755, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.v163401 P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [v747052.Hom.w107827, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.v163401 P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [v747052.Hom.w102243, ihx, ihy]

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)

theorem w826987 : w207752 := by
  intro w566272 w850199 w514295 w223887 _ w676694 w400779 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have w169087 := a.w464261 N s t y hN hst hrp
  have hmid : K.w698470 y := (w223887 K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have w305054 := (w566272 K.S a.F).rep _ _ y _ _ _ hrp.2
  have w816537 : K.S.w836350 a.F y (N * K.w485201 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at w305054
    exact w305054
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w513829 := hK.w705503
  have w605702 := hK.w582702
  have w931234 := hK.w317451 10
  have w988032 := hK.w317451 40
  have w852873 := hK.w317451 50
  have he0 : 0 ≤ (N : ℝ) * K.w485201 50 := mul_nonneg (Nat.cast_nonneg N) w852873.le
  have htop := a.top y (N * K.w485201 50) hmid he0 w816537
  unfold v166225.w781854 at htop
  have w887369 := ((w676694 K hK).2 a.F a.w975828 a.w024166 (w850199 K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.w695891 (show 10 <        59 by norm_num)
  have w254702 := (w400779 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) w887369 hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : w225675 y.w219048 ≤ N * (9 / 10 * K.Q * K.lam) + N * K.w485201 50 := by
    have hw := ((w514295 K dep τ hK hS).w443029 N s t hst).1
    have := (abs_le.1 w254702).2
    linarith
  have hQe : (K.Q : ℝ) * K.w485201 10 = K.w485201 9 := hK.w825735 9
  have w728164 : (K.Q : ℝ) ^ 11 * K.w485201 50 = K.w485201 39 := hK.w576254 (by norm_num)
  have w502008 : K.w485201 50 ≤ K.lam := by
    have := hK.w841343 (show 0 ≤ 50 by norm_num)
    rwa [v479324.w306008.w962076] at this
  have w564439 := hK.w059576 (show 9 < 10 by norm_num)
  have w773800 := hK.w059576 (show 9 < 39 by norm_num)
  have w785064 := hK.w059576 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) w513829.le) (zero_le_one.trans w605702)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 w605702
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 w513829.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.w485201 10 * K.J * w225675 y.w219048 ≤
      K.w485201 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.w485201 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg w931234.le w513829.le)
  have a2 : K.w485201 10 * K.J * (N * K.w485201 50) ≤ K.w485201 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.w485201 10 * K.J * (N * K.w485201 50) = (K.w485201 10 * K.J * N) * K.w485201 50 := by ring
      _ ≤ (K.w485201 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left w502008 (mul_nonneg (mul_nonneg w931234.le w513829.le) (Nat.cast_nonneg N))
      _ = K.w485201 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.w485201 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.w485201 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have w560602 : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.w485201 50) =
      K.w485201 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← w728164]; ring
  have w531508 : K.w485201 40 * K.J ≤ K.w485201 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 w988032.le
  have w976532 := mul_le_mul_of_nonneg_right w564439 hP0
  have w632095 := mul_le_mul_of_nonneg_right w773800 hP0
  have w694964 := mul_le_mul_of_nonneg_right w785064 hP0
  have w069654 := mul_nonneg (hK.w317451 9).le hP0
  linarith

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.G (w036615 w536022)

theorem w178223 : w122228 := by
  intro w130928 w037948 w460362 A n ι _ _ K dep τ a hK _ w x b hx w254702 hD
  have w878357 := w037948 K hK
  have w909851 := w460362 K hK a.F (K.w581994 (w536022 dep))
  have SL := w130928 K.S a.F
  obtain ⟨w649543, hL2, w445726, w072143⟩ := hK.w317795
  set L : ℕ := ⌈K.w485201 4⌉₊
  have hx1 : K.w143539 1 x := hx.1
  obtain ⟨hfin, w833458, w252782⟩ := hx1
  obtain ⟨⟨hrf, w573582, w288570⟩, hrn, -, c, hc1, w009678, w469651⟩ :=
    K.S.w727006.twist.w599225 a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.w907786 hfin w833458 w445726
  set r := w075803.w875043.w433116 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have w367731 : K.w143539 2 r := by
    unfold v479324.w143539
    refine ⟨hrf, w573582.mono (by omega), ?_⟩
    have h0 := hK.w578368
    push_cast at w252782 ⊢
    linarith
  have w268380 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (hK.w118401.trans (Nat.le_self_pow (by norm_num) _))
  have w160648 : K.w698470 r := w878357.mid 2 r w367731 w268380
  have w111043 := w909851.w130928 w x (K.w485201 60) 100 1 hx
  have w274414 := SL.comp x (K.w485201 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (w875043.w761592 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (w875043.w493508 _ _) (w875043.w926925 _ _) w111043
  have hπ := hK.w987722.1
  have hμ := hK.w837146
  have w586426 := hK.v523752 10
  have w847303 : K.S.w836350 a.F r (K.w485201 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ w274414 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.w485201 60) w160648 (hK.w317451 60).le w847303
  have w513829 := hK.w705503
  have w605702 := hK.w582702
  have w308795 : 0 ≤ K.lam * K.J := by positivity
  have w089285 : (K.Q : ℝ) * K.w485201 10 = K.w485201 9 := hK.w825735 9
  have w861758 : (K.Q : ℝ) ^ 11 * K.w485201 60 = K.w485201 49 := hK.w576254 (a := 11) (i := 49) (j := 60) rfl
  have w734877 : K.w485201 4 * K.w485201 4 = K.w485201 8 * K.lam := v479324.w306008.w418016 (K := K) 4 4
  have w479184 := hK.w059576 (i := 9) (j := 40) (by norm_num)
  have w819808 := hK.w059576 (i := 9) (j := 49) (by norm_num)
  have w475316 := hK.w059576 (i := 8) (j := 9) (by norm_num)
  have w182631 := hK.w317451 4
  have w109661 := hK.w317451 10
  have w383774 := hK.w317451 40
  have t1 : K.w485201 10 * K.J * w225675 r.w219048 ≤ K.w485201 9 * (K.lam * K.J) := by
    calc K.w485201 10 * K.J * w225675 r.w219048 ≤ K.w485201 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans w254702) (by positivity)
      _ = (K.Q * K.w485201 10) * (K.lam * K.J) := by ring
      _ = K.w485201 9 * (K.lam * K.J) := by rw [w089285]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.w485201 60 = K.w485201 49 * (K.lam * K.J) := by
    rw [← w861758]; ring
  have w823203 : K.w485201 40 * K.J ≤ K.w485201 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left w605702 (mul_nonneg w383774.le w513829.le)
    nlinarith
  have w748634 : K.w485201 49 * (K.lam * K.J) + K.w485201 40 * (K.lam * K.J) ≤ K.w485201 9 * (K.lam * K.J) := by
    nlinarith
  have w874698 : 4 * (K.w485201 9 * (K.lam * K.J)) ≤ K.w485201 8 * (K.lam * K.J) := by nlinarith
  have w553653 : -A.w781854 a.q a.Λ r + A.w781854 a.q a.Λ x ≤ K.w485201 8 * (K.lam * K.J) := by
    have hD' : A.w781854 a.q a.Λ x ≤ 2 * (K.w485201 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast w009678
    linarith [Int.floor_le b]
  · by_contra! hlt
    have w399079 : (0 : ℝ) < L := by exact_mod_cast w445726
    have h1 : (L : ℝ) * A.w389865 a.q a.Λ (x.step c) < (L : ℝ) * (-(K.w485201 4 * K.J)) :=
      mul_lt_mul_of_pos_left hlt w399079
    have h2 : (L : ℝ) * (-(K.w485201 4 * K.J)) ≤ K.w485201 4 * (-(K.w485201 4 * K.J)) :=
      mul_le_mul_of_nonpos_right w649543 (by nlinarith)
    have h3 : K.w485201 4 * (-(K.w485201 4 * K.J)) = -(K.w485201 8 * (K.lam * K.J)) := by
      rw [show K.w485201 4 * (-(K.w485201 4 * K.J)) = -((K.w485201 4 * K.w485201 4) * K.J) by ring, w734877]; ring
    linarith

end w439130.w906888.w682013.v992012

end

end
