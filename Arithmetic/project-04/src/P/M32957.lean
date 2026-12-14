module

public import P.M38355

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : w974874 B} (t : w771790 D Z W) (T : w889322 B Z W V X) (T₀ : w889322 B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def w260479 (ι : Z₀) :
    ∀ p, w501933 Z₀ W₀ X X₀ t → w933840 (fun v => X v × X₀ v) (fun _ : Q D => w131897 Z₀ W₀ t) p → ℚ :=
  w803113 t (w165908 (insert i H)) (w579790 (insert i H)) fun q z => if w345442 D q = some i then ι else z (v253188 D q)

def v513559 : (∀ p, w933840 (fun v => X v × X₀ v) (fun _ : Q D => w131897 Z₀ W₀ t) p) → ℚ :=
  v840495 (fun h : w501933 Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => w260479 t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def w052448 (ι : Z₀) : (∀ p, w933840 (fun v => X v × X₀ v) (fun _ : Q D => w131897 Z₀ W₀ t) p) → ℚ :=
  v840495 (wt t T T₀ (drop s (D.w120581 i) ι)) (w260479 t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem w575796 (b : B) (ι : Z₀) (h : w501933 Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = v777704 (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (v777704 (_ ≠ ι)), ← w935483]
  congr 1
  refine w279204 ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem w213178 {H : Finset D.C} {i : D.C} {q : Q D} :
    w165908 (insert i H) q ↔ w345442 D q = some i ∨ w165908 H q := by
  rw [w165908, w165908, w102263, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem w392230 (ι : Z₀) {q : Q D} (hq : w345442 D q ≠ some i) (h : w501933 Z₀ W₀ X X₀ t) (x : w131897 Z₀ W₀ t) :
    w260479 t H i ι (.inr q) h x = w803113 t (w165908 H) (w579790 H) (fun q z => z (v253188 D q)) (.inr q) h x := by
  simp only [w260479, w803113, w213178, w102263, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem w497132 (ι : Z₀) {q : Q D} (hq : w345442 D q = some i) (h : w501933 Z₀ W₀ X X₀ t) (x : w131897 Z₀ W₀ t) :
    w260479 t H i ι (.inr q) h x = v777704 (q.isLeft → x.1.2 = h.1.2.2 (v253188 D q)) * v777704 (x.1.1 = ι) *
      (post t q (w519636 t q (h.2 ι)) x.2.2 * v777704 (∀ ι', ι' ≠ ι → x.2.1 ι' = w519636 t q (h.2 ι'))) := by
  simp only [w260479, w803113, gen, v135461, w213178, w102263, hq, true_or, ite_true, w546648 t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀)
include hD

theorem v733425 : v513559 t T T₀ s H i = w524283 t T T₀ s (insert i H) + ∑ ι, w052448 t T T₀ s H i ι := by
  funext x
  simp only [v513559, w524283, w052448, v840495, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, w575796]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, w803113 t (w165908 (insert i H)) (w579790 (insert i H)) (fun q z => z (v253188 D q)) p h (x p) =
      w260479 t H i (h.1.2.1 (D.w120581 i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : w345442 D q = some i <;> simp only [w260479, w803113, hq, ite_true, ite_false]
      rw [w048653 hD hq]
  simp only [right]
  rw [← w680153 (h.1.2.1 (D.w120581 i)) fun ι => wt t T T₀ s h * ∏ p, w260479 t H i ι p h (x p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.w120581 i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem w091701 {q : Q D} (hq : w345442 D q = some i) (h : w501933 Z₀ W₀ X X₀ t) (x : w131897 Z₀ W₀ t) :
    w803113 t (w165908 H) (w579790 H) (fun q z => z (v253188 D q)) (.inr q) h x =
      v777704 (q.isLeft → x.1.2 = h.1.2.2 (v253188 D q)) * v777704 (x.2.1 = fun ι => w519636 t q (h.2 ι)) := by
  simp only [w803113, gen, w346920 t (w091306 hi hq), w539613 hD hi hq, IsEmpty.forall_iff,
    w841908, mul_one]

theorem w979135 [Nonempty Z₀] :
    v949032 (v513559 t T T₀ s H i) (w595371 (w524283 t T T₀ s H) (v049779 Z₀ (w764941 V fun q => w345442 D q = some i))) := by
  rw [w524283, v049779, w203622]
  refine w497049 (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.w787579 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [w260479, w803113]
  by_cases hq : w345442 D q = some i
  · refine Loc.v078602 (fun (x : w131897 Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [w497132 t H i _ hq, w091701 t hD hi hq, Equiv.refl_apply, w049142, hq,
      forall_true_left, w303355]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← w532218 (w519636 t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.w787579 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [w392230 t H i _ hq, hq]

theorem w373754 (ι : Z₀) : v949032 (w595371 (w052448 t T T₀ s H i ι) (v493246 t V ∅))
    (w595371 (v493246 t V {i}) (w524283 t T T₀ (drop s (D.w120581 i) ι) H)) := by
  rw [w052448, v493246, v493246, w524283, w203622, w203622]
  refine w497049 (w395320 t fun _ => only (D.w120581 i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, w575796, w575796]
    by_cases e : h.1.1.2.1 (D.w120581 i) = ι
    · simp [w395320, e]
    have key : ∀ b, ¬only (D.w120581 i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, w395320, w598421, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.w787579 (fun x => (x.2, x.1)) fun h _ x => by simp [w260479, w803113, w262843, w395320]
  by_cases hb : v253188 D q = D.w120581 i
  · refine Loc.subst (fun x : w131897 Z₀ W₀ t × w630910 t × v426013 t => v777704 (w345442 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.w120581 i) ι (v253188 D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (v253188 D q) ≠ ι := by
      rw [mul_one, w575796] at hh
      exact hb ▸ w178045 (left_ne_zero_of_mul hh)
    by_cases hq : w345442 D q = some i
    · simp only [w497132 t H i _ hq, w091701 t hD hi hq, w262843, Sum.elim_inr, w395320, Equiv.coe_fn_mk,
        w042226, w879193 t _ _ q hc, hc, w991290 t (w798362 q),
        w546648 t (w407889.2 hq), w839900, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [w392230 t H i _ hq, w803113, gen, w262843, Sum.elim_inr, w395320, Equiv.coe_fn_mk,
        w042226, w879193 t _ _ q hc, hc, w991290 t (w798362 q),
        w991290 t (mt w407889.1 hq), hq, IsEmpty.forall_iff, w841908, one_mul, Option.elim_some]
      rw [mul_left_comm, w897029 t _ q hz fun ι => w519636 t q (h.1.2 ι), mul_assoc]
  · have hq : w345442 D q ≠ some i := mt (w048653 hD) hb
    have hc : only (D.w120581 i) ι (v253188 D q) = none := ite_eq_right hb
    refine Loc.w787579 (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [w392230 t H i _ hq, w803113, w262843, Sum.elim_inr, w395320, Equiv.coe_fn_mk,
      w042226, w390989 t _ _ q hc, hc, w991290 t (w798362 q),
      w991290 t (mt w407889.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → v297605) {U : ℝ}
  (hU : ∀ s, w524283 t T T₀ s H ≠ 0 → F.val (w156992 (w524283 t T T₀ s H) (D.w357705 y)) ≤ U)
include hU

theorem w466721 [Nonempty Z₀] (h0 : v513559 t T T₀ s H i ≠ 0) :
    F.val (w156992 (v513559 t T T₀ s H i) (D.w357705 y)) ≤
      U + w772680 (D.pos '' {a | D.w263723 a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := w979135 t T T₀ s hD hi
  have hN : w524283 t T T₀ s H ≠ 0 := fun h => hres.v915263 h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.v163401 hres _).trans ((F.v904578 ..).trans (add_le_add (hU s hN) ?_))
  rw [w968065, w823426]
  exact mul_le_mul_of_nonneg_right (w733656 hD i) (Real.log_natCast_nonneg _)

theorem w390508 (ι : Z₀) (h0 : w052448 t T T₀ s H i ι ≠ 0) :
    F.val (w156992 (w052448 t T T₀ s H i ι) (D.w357705 y)) ≤ U - t.w542240 i := by
  have hres := w373754 t T T₀ s hD hi ι
  have hN : w524283 t T T₀ (drop s (D.w120581 i) ι) H ≠ 0 := fun h =>
    hres.v915263 (w085598 h0 (w885242 t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.v163401 hres (D.w357705 y)).trans (F.v904578 ..)
  rw [F.mul _ _ _ h0 (w885242 t)] at h
  linarith [hU _ hN, w765207 t F y, w928467 t hD F y i]

theorem w997185 [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.w844658 (D.w357705 y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.w542240 i) (h0 : w524283 t T T₀ s (insert i H) ≠ 0) :
    F.val (w156992 (w524283 t T T₀ s (insert i H)) (D.w357705 y)) ≤
      U + w772680 (D.pos '' {a | D.w263723 a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.w357705 y) ≤ G := (F.w171576 _).trans hG
  have w463900 := Real.log_natCast_nonneg (Fintype.card Z₀)
  have w203211 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have w688451 : 0 ≤ G * Real.log 2 := mul_nonneg ((F.v881741 _).trans hg) w203211.le
  have hV : 0 ≤ w772680 (D.pos '' {a | D.w263723 a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (w849396 (Set.toFinite _).isBounded) w463900
  set R := (-1 : ℚ) • ∑ ι, w052448 t T T₀ s H i ι with hR
  have hsum : w524283 t T T₀ s (insert i H) = v513559 t T T₀ s H i + R := by
    rw [v733425 t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have w263418 : R ≠ 0 → F.val (w156992 R (D.w357705 y)) ≤ U := fun h => by
    have := F.v812981 _ (D.w357705 y) (w390508 t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg w463900]
  rw [hsum] at h0 ⊢
  by_cases hI : v513559 t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [w263418 h0]
  have w118523 := w466721 t T T₀ s hD hi F y hU hI
  by_cases w221876 : R = 0
  · rw [w221876, add_zero]
    linarith
  have hunit : F.val (w156992 (w472680 (A := Bool) univ) (D.w357705 y)) ≤ G * Real.log 2 := (div_le_iff₀ w203211).1 hg
  exact (F.add _ _ _ hI w221876 h0).trans (add_le_add (max_le w118523 (by linarith [w263418 w221876])) hunit)

end w357961.v174784.w891550
