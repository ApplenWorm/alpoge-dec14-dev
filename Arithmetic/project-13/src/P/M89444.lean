import P.M18619
import P.M46914
import P.M86677
import P.M85138
import P.M89775

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492
  w439130.w906888.v602443

namespace w360063
variable {A : v166225}

private theorem w236813 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k}
    (h : E.w540751 π E')
    (s q : A.v129527) (e : ℕ) :
    w919496.rel ((E'.w915440 e).map (w781849 (π.v163401 s, π.v163401 q) e) : (A.v163401 π).M.Sub Unit)
      (A.v040221 π ((E.w915440 e).map (w781849 ((s : A.F), (q : A.F)) e))) ≤
          w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) := by
  have low := A.B.w026524 π (w781849 (s, q) e) (E.w915440 e)
  rw [w904492.w805920, v341367, w904492.w805920] at low
  refine (w919496.w895721 _ low).trans ?_
  rw [← w322504.w377411, ← A.B.w884336 π (E.w915440 e),
    ← w322504.w462199 (w514021.w273078.w864523 E h e)]
  exact ENNReal.toReal_mono (w322504.w306537 _ _) (w924590.w112482 _ _ _ _)

private theorem w773459 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k}
    (h : E.w540751 π E')
    {s q : A.v129527} (hs : E'.w932892 (π.v163401 s, π.v163401 q)) : E.w932892 ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.w858857 v 0 0 : A.v129527) * s + (E.w858857 v 0 1 : A.v129527) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [w904492.v999155.v957874, E.cast v, w837720] using h₀
  simpa [w904492.v999155.v957874, h.1 v, w837720] using congrArg π.v163401 int

private theorem w314736 {k : ℕ} (E : A.B.w494126 k) (π : A.w682678) (E' : w904492.v999155 (A.v163401 π).M k)
    (s q : A.v129527)
    (h : E.w540751 π E') (hs' : E'.w932892 (π.v163401 s, π.v163401 q)) :
    dist (A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))) (E'.v892529 (π.v163401 s, π.v163401 q)) ^ 2 ≤
      4 * E.w492462 * ∑ j ∈ Finset.range (2 * E.w492462),
          (w322504.w553964 (E'.w915440 (j + 1)) - w322504.w553964 (E.w915440 (j + 1))) := by
  have hp := w773459 E h hs'
  have w181890 : E'.w492462 = E.w492462 := by rw [w904492.v999155.w492462, h.2.2, w904492.v999155.w492462]
  have hx : w510657 (E'.v892529 (π.v163401 s, π.v163401 q)) 1 E.w492462 :=
    w438137.2 (w181890 ▸ E'.w775319 hs' ▸ E'.w093978 hs'.1)
  have hy : w510657 (A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))) 1 E.w492462 :=
    w438137.2 (v166225.w267651 π (E.w775319 hp ▸ E.w093978 hp.1))
  have mean : (E'.v892529 (π.v163401 s, π.v163401 q)).v463997 =
      (A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))).v463997 := by
    rw [v166225.w194888, ← E.w775319 hp, ← E'.w775319 hs', E.w818702 hp.1, E'.w818702 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact v166225.w194888 π (E.z v)
  have l1 : ∫ a, w919496.rel ((E'.v892529 (π.v163401 s, π.v163401 q)).step a)
      ((A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (E'.w915440 (j + 1)) - w322504.w553964 (E.w915440 (j + 1))) := by
    rw [w095602 one_pos (r := E.w492462) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => w919496.w644840 (by rw [hy.w694196.low a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => w919496.w644840 (by rw [hx.2.2 a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [w982506.w988747 _ fun a => w919496.rel ((E'.v892529 (π.v163401 s, π.v163401 q)).step a)
      ((A.w420401 π (E.v892529 ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [v166225.w345391, w982506.w423134 E.tov999155 hp, ← w181890,
        w982506.w423134 E' hs']
    exact w236813 E h s q _
  have law := (w560912.w542077 hx.w694196 hy.w694196).1
  rw [w560912.w349975 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.w492462.cast_nonneg (α := ℝ))]

private theorem w407761 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ}
    (D : w904492.v999155 M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.w932892 p) : D.w932892 (c • p) ∧ D.v892529 (c • p) = D.v892529 p := by
  have off : D.w932892 (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [w904492.v999155.v957874, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.w775319 off, ← D.w775319 hp]
  exact w560912.ext (funext fun a => (D.w629235 (D.v498322 a)).w407761 p hc)

end w360063
open w360063

theorem w674198 : w360063 := by
  intro A k R H N z C
  have rr : (C.E.w492462 : ℝ) = k * R := by exact_mod_cast w826909.w845736 C
  refine ⟨w826909.w481695 C.E, w826909.w369712 C.E,
    ⟨w826909.w627281 w514021.w218690 C.E,
        w826909.w450446 w514021.w218690 C.E⟩,
    ⟨w826909.w548660 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (w826909.w024210 w514021.w768958 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.w501155
    simp only [hz, C.w634693, rr, w993491]
    have w595371 : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤
        2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := w514021.w925628 A C P hP
  have hE := hex.choose_spec
  have w866590 : P.v163401 (Q : A.v129527) = (Q : w637941 P.1) := by simp [Pair.v163401]
  have hc : (Q : w637941 P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have w833175 : P.v163401 s = (Q : w637941 P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have w671084 : (Q : w637941 P.1) ^ ((P.1 : ℕ) - 2) * (Q : w637941 P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (w637941 P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (w637941 P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
          map_one]
  set s' : A.v129527 := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.v129527) * s with w849109
  have w202607 : P.v163401 s' = σ.coeff 0 := by
    rw [w849109, map_mul, map_natCast, w833175, Nat.cast_pow, ← mul_assoc, w671084, one_mul]
  have w916795 : hex.choose.w932892 (P.v163401 s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [w904492.v999155.v957874, hE.1 v, C.w858857 v, w353126.v272779, w202607, sub_eq_add_neg] using hu
  have w167635 : (P.v163401 s, P.v163401 (Q : A.v129527)) = (Q : w637941 P.1) • (P.v163401 s', (1 : w637941 P.1)) := by
    rw [w202607, w833175, w866590]
    simp [Prod.smul_mk]
  obtain ⟨w297010, w185030⟩ := w407761 hex.choose (P.v163401 s', 1) hc w916795
  rw [← w167635] at w297010 w185030
  have d := w314736 C.E P hex.choose s (Q : A.v129527) hE w297010
  have hres : w356867 σ = w356867 (P.2 s') := by
    simp only [w356867]
    rw [← w202607]
    rfl
  have w822533 := w514021.w520436 A C P hex.choose s' hE inj w916795
  rw [hres, w822533, ← w185030, w826909.w091630 C.E hex, ← rr]
  simpa [w029595] using d

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

namespace w591042
variable {A : v166225} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem w004690 (C : A.w569116 k R H N z) (v : Fin k) (a b : A.F) : C.E.v957874 v (a, b) =
    a - (N v : A.F) * b := by
  simp [w904492.v999155.v957874, C.E.cast v, C.w858857 v, w837720, w353126.v272779]
  ring

theorem v187697 (C : A.w569116 k R H N z) {s : A.v129527} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.w932892 ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [w004690, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem w885695 (C : A.w569116 k R H N z) {a b : A.F} (hp : C.E.w932892 (a, b)) : C.E.w932892 (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [w004690] at h ⊢
    linear_combination -h

theorem w712040 (C : A.w569116 k R H N z) : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]

theorem w856800 (s : A.v129527) (Q e : ℕ) :
    v341367 (w904492.w781849 (s, (Q : A.v129527)) e) = w904492.w781849 ((s : A.F), (Q : A.F)) e := by
  rw [v341367, w904492.w805920]
  simp

theorem w312333 (s : A.v129527) (Q e : ℕ) :
    v341367 (w904492.w271316 (Q : A.v129527) (-s) e) = w904492.w271316 (Q : A.F) (-(s : A.F)) e := by
  rw [v341367, w904492.w314081]
  simp

theorem fin (C : A.w569116 k R H N z) {p : A.F × A.F} (hp : C.E.w932892 p) : A.w152852 (C.E.v892529 p) := by
  rw [← C.E.w775319 hp]
  refine ⟨(C.E.w677824.image (·.v892529 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [w904492.v999155.w567093, C.E.w515711 _ hp.1]
  exact v747052.v968609.map _ (C.E.w686196 (fun v => (C.E.fin v).2) _ _).1

theorem w155751 (C : A.w569116 k R H N z) {p : A.F × A.F} (hp : C.E.w932892 p) :
    w904492.w327685 (C.E.v892529 p) (k * R) := by
  rw [← C.E.w775319 hp, ← w712040 C]
  exact C.E.w093978 hp.1

theorem v463997 (C : A.w569116 k R H N z) {p : A.F × A.F} (hp : C.E.w932892 p) : (C.E.v892529 p).v463997 = ∑ v,
    (z v).v463997 := by
  rw [← C.E.w775319 hp, C.E.w818702 hp.1]
  simp [C.w501155]

theorem v933488 (C : A.w569116 k R H N z) {s : A.v129527} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    C.E.w915440 (j + 1) ⊓ v747052.Sub.v663963 (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.w915440 j).map (v341367 (w904492.w271316 (Q : A.v129527) (-s) j)) := by
  have hp := v187697 C hs hQ
  rw [w856800, w312333, w904492.w599708 hp.1, ← C.E.w933833 (w885695 C hp) j,
      v747052.Sub.v116500,
    inf_comm]

theorem w715016 (C : A.w569116 k R H N z) {s : A.v129527} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    (C.E.w915440 (j + 1)).map (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1))) =
      (w029595 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := v187697 C hs hQ
  have idx : C.E.v498322 ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [w904492.v999155.v498322, w712040, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [w029595, C.E.w542641 hp, w856800]
  exact congrArg (fun e => (C.E.w915440 e).map (w904492.w781849 ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem w747182 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem w612945 (C : A.w569116 k R H N z) {p : A.F × A.F} (hp : C.E.w932892 p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (w322504.w553964 (C.E.w915440 j) - j * w322504.w553964
        ((C.E.v892529 p).step ((k * R : ℕ) - (j : ℝ)))) =
      w225675 (C.E.v892529 p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.w933723 hp.1, C.E.w775319 hp, w712040 C]
  rw [(w155751 C hp).w803044, A.v296260, mul_one, Finset.sum_sub_distrib, w747182,
      ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end w591042

theorem w112574 : w591042 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := w591042.v187697 C hs hQ
  ⟨w591042.fin C hp, w591042.w155751 C hp, w591042.v463997 C hp,
    fun j => ⟨w591042.v933488 C hs hQ j, w591042.w715016 C hs hQ j⟩, w591042.w612945 C hp⟩

end w439130.w906888.w682013.v992012

end

end

section

open Polynomial Matrix

namespace w439130.w906888.w682013.v992012

open w357961.w904492

private theorem w489628 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (α β : R) (e : ℕ) :
    w741098 g (e + 1) * w271316 α β e =
      w271316 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * w741098 g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) =
      C α * w881701 g 0 + C β * w881701 g 1 := by
    simp only [w881701, map_add, map_mul]
    ring
  ext i j
  have hc : (w165934 (C α * w881701 g 0 + C β * w881701 g 1) e (e + 1) * w741098 g e) i j =
      (w165934 (C α * w881701 g 0 + C β * w881701 g 1) e (e + 1) *ᵥ
        w175413.v325187 e (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [w132857 (α * g 0 0 + β * g 1 0), hl, hc,
    w175413.w414260 _ (w175413.w087731 g j), w267981]
  simp only [w741098, w175413.v325187, Fin.val_succ, Fin.val_castSucc, h₁, h₂,
      ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem w844898 : w218066 := by
  intro R _ s Q w034466
  obtain ⟨u, v, huv⟩ := w034466
  refine ⟨fun e => w741098 !![v, s; -u, Q] e, fun e => w741098 !![Q, -s; u, v] e, fun e =>
      ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← w582074, hg, w593872]
  · rw [w911748]
    simp
  · rw [w489628]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end w439130.w906888.w682013.v992012

end

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w903466 w439130.w906888 w439130.w906888.w682013

namespace w567400

theorem w740316 (A : v166225) (q : Nat.Primes) (n : A.X q) : A.B.w689796 q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [w585747.w689796, A.B.w922226, (A.v132842 q).w422231, v556251.w753899 n.pt.2]

theorem w349116 (A : v166225) (q : Nat.Primes) {n : A.X q} (hn : (A.v132842 q).w907786 n = 0) :
    A.B.w689796 q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := v556251.w034898 (ι := Unit) n.pt.2
  rw [v556251.w972527] at top
  rw [w585747.w689796, A.B.w922226, (A.v132842 q).w557385, top]
  exact mul_eq_zero_of_right _ hn

theorem w723922 (A : v166225) (q : Nat.Primes) (n : A.X q) :
    w653858 A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [w653858, w740316 A q n, mul_zero, add_zero]
  exact A.w978364

theorem w521193 (A : v166225) (q : Nat.Primes) {n : A.X q} (hn : (A.v132842 q).w907786 n = 0) :
    w653858 A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [w653858, w349116 A q hn, mul_zero, add_zero]
  exact A.w379882

theorem w395773 (A : v166225) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.v132842 q).w907786 n = 0)
    (hy : A.w152852 y) : A.w781854 q n y = -∫ a, w653858 A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.w689796 q (y.step a) n :=
    (w560912.w517048 hy.1 (fun S => A.B.w689796 q S n) (w740316 A q n)
        (w349116 A q hn)).const_mul _
  have w741401 : (A.v132842 q).b y n = ∫ a, A.B.w689796 q (y.step a) n := by
    simp only [(A.v132842 q).w832949 y hy.1 n hn, w585747.w689796, A.B.w922226]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.w788067 hy
  simp only [v166225.w781854, v166225.D, w653858, w741401]
  rw [integral_add hd hb, integral_const_mul]
  simp only [v166225.v957260]
  ring

theorem w954041 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end w567400

open w567400 in
theorem w783720 : w567400 := by
  intro A q n y R hn hy hR
  rw [w395773 A q hn hy,
    hR.w266065 (w653858 A q n) (w723922 A q n) (w521193 A q hn),
    w954041 R fun a => w653858 A q n (y.step a)]

end w439130.w906888.w682013.v992012

end

end
