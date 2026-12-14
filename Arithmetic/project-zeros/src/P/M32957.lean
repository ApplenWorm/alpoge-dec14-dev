module

public import P.M38355

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀] {D : w974874 B} (t : w771790 D Z W) (T : w889322 B Z W V X)
  (T₀ : w889322 B Z₀ W₀ V X₀) (s : B → Finset Z₀) (H : Finset D.C) (i : D.C)

def w260479 (ι : Z₀) :
    ∀ p, w501933 Z₀ W₀ X X₀ t → w933840 (fun v => X v × X₀ v) (fun _ : Q D => w131897 Z₀ W₀ t) p → ℚ :=
  w803113 t (w165908 (insert i H)) (w579790 (insert i H)) fun q z => if w345442 D q = some i then ι else z
    (v253188 D q)

def v513559 : (∀ p, w933840 (fun v => X v × X₀ v) (fun _ : Q D => w131897 Z₀ W₀ t) p) → ℚ :=
  v840495 (fun h : w501933 Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => w260479 t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def w052448 (ι : Z₀) : (∀ p, w933840 (fun v => X v × X₀ v) (fun _ : Q D => w131897 Z₀ W₀ t) p) → ℚ :=
  v840495 (wt t T T₀ (drop s (D.w120581 i) ι)) (w260479 t H i ι)

omit [Fintype V][DecidableEq V][∀ v, Fintype (X v)][∀ v, Fintype (X₀ v)][Fintype Z₀][Fintype W₀] in
theorem w575796 (b : B) (ι : Z₀) (h : w501933 Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = v777704 (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  simp only [wt, ← mul_assoc, ← w935483]
  congr 2
  refine w279204 ?_
  rw [drop, Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S, mem_erase]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun b' => if e : b' = b then e ▸ h2 else h3 b' e⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1, h2 b⟩, fun b' _ => h2 b'⟩⟩

omit [Fintype B] [DecidableEq B] in
theorem w213178 {H : Finset D.C} {i : D.C} {q : Q D} :
    w165908 (insert i H) q ↔ w345442 D q = some i ∨ w165908 H q := by
  rw [w165908, w165908, w102263, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem w392230 (ι : Z₀) {q : Q D} (hq : w345442 D q ≠ some i) (h : w501933 Z₀ W₀ X X₀ t)
    (x : w131897 Z₀ W₀ t) :
    w260479 t H i ι (.inr q) h x =
      w803113 t (w165908 H) (w579790 H) (fun q z => z (v253188 D q)) (.inr q) h x := by
  simp [w260479, w803113, w213178, w102263, hq]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem w497132 (ι : Z₀) {q : Q D} (hq : w345442 D q = some i) (h : w501933 Z₀ W₀ X X₀ t)
    (x : w131897 Z₀ W₀ t) :
    w260479 t H i ι (.inr q) h x = v777704 (q.isLeft → x.1.2 = h.1.2.2 (v253188 D q)) * v777704 (x.1.1 = ι) *
      (post t q (w519636 t q (h.2 ι)) x.2.2 *
        v777704 (∀ ι', ι' ≠ ι → x.2.1 ι' = w519636 t q (h.2 ι'))) := by
  simp [w260479, w803113, gen, v135461, w546648 t (w102263.2 (.inl hq)), hq, w213178]

variable {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀)
include hD

theorem v733425 : v513559 t T T₀ s H i = w524283 t T T₀ s (insert i H) + ∑ ι, w052448 t T T₀ s H i ι := by
  funext x
  simp only [v513559, w524283, w052448, v840495, Pi.add_apply, Finset.sum_apply, w575796,
    Fintype.sum_prod_type (α₁ := w501933 Z₀ W₀ X X₀ t)]
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hn : ∏ p, w260479 t H i (h.1.2.1 (D.w120581 i)) p h (x p) =
      ∏ p, w803113 t (w165908 (insert i H)) (w579790 (insert i H)) (fun q z => z (v253188 D q)) p h (x p) := by
    refine prod_congr rfl fun p _ => ?_
    rcases p with v | q
    · rfl
    simp only [w260479, w803113]
    split_ifs with hq <;> simp [w048653 hD, hq]
  rw
    [← hn, ← w680153 (h.1.2.1 (D.w120581 i)) fun ι => wt t T T₀ s h * ∏ p, w260479 t H i ι p h (x
      p),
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
  simp only [w803113, gen]
  rw [w346920 t (w091306 hi hq),
    w147641 fun h' => absurd h' (w539613 hD hi hq), mul_one]

theorem w979135 [Nonempty Z₀] :
    v949032 (v513559 t T T₀ s H i)
      (w595371 (w524283 t T T₀ s H) (v049779 Z₀ (w764941 V fun q => w345442 D q = some i))) := by
  rw [v513559, w524283, v049779, w203622]
  refine w497049 (Equiv.refl _) (fun _ => (mul_one _).symm) fun p => ?_
  rcases p with v | q
  · exact Loc.w787579 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by simp [w260479, w803113]
  by_cases hq : w345442 D q = some i
  · refine Loc.v078602 (fun y (k : w630910 t) => post t q k y.2.2)
      (fun y k => ((y.1, Function.update y.2.1 y.1.1 k, y.2.2), y.1.1)) fun h _ y => ?_
    simp only [Equiv.refl_apply, w497132 t H i _ hq, w091701 t hD hi hq, w049142, hq,
      true_implies, w303355]
    by_cases hy : y.1.1 = h.2
    · rw [Fintype.sum_eq_single (w519636 t q (h.1.2 y.1.1))]
      · simp [hy]
        ring
      · intro k hk
        simp [w689352 hk]
    · simp [w689352 hy]
  · exact Loc.w787579 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by
      simp [w392230 t H i h.2 hq, hq]

theorem w373754 (ι : Z₀) : v949032 (w595371 (w052448 t T T₀ s H i ι) (v493246 t V ∅))
    (w595371 (v493246 t V {i}) (w524283 t T T₀ (drop s (D.w120581 i) ι) H)) := by
  rw [w052448, v493246, v493246, w524283, w203622, w203622]
  refine w497049 (w395320 t fun _ => only (D.w120581 i) ι) (fun h => ?_) fun p => ?_
  · simp only [w395320, Equiv.coe_fn_mk, mul_one, one_mul, w575796]
    by_cases hz : h.1.1.2.1 (D.w120581 i) = ι
    · simp [hz]
    have hl : ∀ b, only (D.w120581 i) ι b ≠ some (h.1.1.2.1 b) := fun b => by
      unfold only; split_ifs with hb
      exacts [fun e => hz (by subst hb; exact (Option.some.inj e).symm), nofun]
    simp [wt, w598421, hl]
  rcases p with v | q
  · exact Loc.w787579 (fun x => (x.2, x.1)) fun h _ x => by simp [w260479, w803113, w262843, w395320]
  by_cases hn : v253188 D q = D.w120581 i
  · have hc : only (D.w120581 i) ι (v253188 D q) = some ι := by simp [only, hn]
    refine Loc.subst (fun x => v777704 (w345442 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), (x.1.1, Function.update   x.1.2.1 ι x.2.1, x.1.2.2)))
      fun h hS x => ?_
    by_cases hq : w345442 D q = some i
    · simp [w497132 t H i ι hq, w262843, w395320, hq, w091701    t hD hi hq, w042226, hc,
        w879193 t _ _ q hc, w839900, w991290                     t (w798362 q),
        w546648 t (w407889.2 hq)]
      ring
    have w713276 : h.1.1.2.1 (v253188 D q) ≠ ι := by
      rw [hn]; exact w178045 (left_ne_zero_of_mul (by            rwa [mul_one, w575796] at hS))
    have key := w897029 t (w579790 H q) q w713276 (fun ι' =>     w519636 t q (h.1.2 ι')) x.1.2.1 x.2.1
      (w519636 t q h.2) x.1.2.2
    beta_reduce at key
    simp [w392230 t H i ι hq, w262843, w395320, w803113, gen,    hq, w042226, hc,
      w879193 t _ _ q hc, w991290 t (w798362                     q), w991290 t
        (hq ∘ w407889.1)]
    linear_combination (-(v777704 (q.isLeft → x.1.1.2 = h.1.1.2.2 (v253188 D q)) *
      v777704 (w165908 H q → x.1.1.1 = h.1.1.2.1 (v253188 D q)))) * key
  · have hq : w345442 D q ≠ some i := fun e => hn (w048653 hD e)
    have hc : only (D.w120581 i) ι (v253188 D q) = none := by simp [only, hn]
    exact Loc.w787579 (fun x => (x.2, x.1)) fun h _ x => by
      simp [w392230 t H i ι hq, w262843, w395320, w803113, w042226, hc,
        w390989 t _ _ q hc, w991290 t (w798362 q), w991290 t
          (hq ∘ w407889.1)]
      ring

variable (F : Flat) (y : V → v297605) {U : ℝ}
  (hU : ∀ s, w524283 t T T₀ s H ≠ 0 → F.val (w156992 (w524283 t T T₀ s H) (D.w357705 y)) ≤ U)
include hU

theorem w466721 [Nonempty Z₀] (h0 : v513559 t T T₀ s H i ≠ 0) :
    F.val (w156992 (v513559 t T T₀ s H i) (D.w357705 y)) ≤
      U + w772680 (D.pos '' {a | D.w263723 a = some i}) * Real.log (Fintype.card Z₀) := by
  have hr := w979135 t T T₀ s hD hi
  have hn : w524283 t T T₀ s H ≠ 0 := fun e => hr.v915263 h0 (by rw [e]; funext; simp [w595371])
  refine (F.v163401 hr _).trans ((F.v904578 _ _ _).trans (add_le_add (hU s hn) ?_))
  rw [w968065, w823426]
  exact mul_le_mul_of_nonneg_right (w733656 hD i) (Real.log_natCast_nonneg _)

theorem w390508 (ι : Z₀) (h0 : w052448 t T T₀ s H i ι ≠ 0) :
    F.val (w156992 (w052448 t T T₀ s H i ι) (D.w357705 y)) ≤ U - t.w542240 i := by
  have hr := w373754 t T T₀ s hD hi ι
  have he := w885242 (V := V) t
  have h1 := (F.v163401 hr (D.w357705 y)).trans (F.v904578 _ _ _)
  rw [F.mul _ _ _ h0 he] at h1
  linarith [w928467 t hD F y i, w765207 t F y,
    hU _ fun e => hr.v915263 (w085598 h0 he) (by rw [e]; funext; simp [w595371])]

theorem w997185 [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.w844658 (D.w357705 y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.w542240 i) (h0 : w524283 t T T₀ s (insert i H) ≠ 0) :
    F.val (w156992 (w524283 t T T₀ s (insert i H)) (D.w357705 y)) ≤
      U + w772680 (D.pos '' {a | D.w263723 a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have w839725 : F.g (D.w357705 y) ≤ G := (F.w171576 _).trans hG
  have h2 := Real.log_nonneg one_le_two
  have hL := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hV := mul_nonneg (w849396 (Set.toFinite (D.pos '' {a | D.w263723 a = some i})).isBounded) hL
  have w688451 := mul_nonneg ((F.v881741 _).trans w839725) h2
  have hI := w466721 t T T₀ s hD hi F y hU
  have hR : ∑ ι, w052448 t T T₀ s H i ι ≠ 0 →
      F.val (w156992 (-∑ ι, w052448 t T T₀ s H i ι) (D.w357705 y)) ≤ U := fun hw => by
    rw [← neg_one_smul ℚ, F.smul (by norm_num)]
    refine (F.v812981 _ _ (w390508 t T T₀ s hD hi F y hU) hw).trans ?_
    linarith [mul_le_mul_of_nonneg_right w839725 hL]
  rw [← add_neg_cancel_right (w524283 t T T₀ s (insert i H)) (∑ ι, w052448 t T T₀ s H i ι),
    ← v733425 t T T₀ s H i hD] at h0 ⊢
  by_cases w802658 : v513559 t T T₀ s H i = 0
  · rw [w802658, zero_add] at h0 ⊢
    linarith [hR fun e => h0 (by rw [e, neg_zero])]
  by_cases hw : ∑ ι, w052448 t T T₀ s H i ι = 0
  · rw [hw, neg_zero, add_zero]
    linarith [hI w802658]
  exact (F.add _ _ _ w802658 (neg_ne_zero.2 hw) h0).trans (add_le_add (max_le (hI w802658)
    ((hR hw).trans (by linarith))) ((div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right w839725 h2)))

end w357961.v174784.w891550
