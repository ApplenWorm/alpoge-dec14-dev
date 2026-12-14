module

public import P.M59365
public import P.M87152
public import P.M67128
public import P.M07097
public import P.M19127
public import P.M88122
public import P.M07387
public import P.M99878
public import P.M59505
public import P.M10674
public import P.M89781
public import P.M52114
public import P.M09622
public import P.M00348
public import P.M35644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w121671.w477555

open w883580 w357961 w357961.w080701 w903466
open v477383

variable {w : w883580.w178017}

theorem w905817 (g : w328301) (R : ℕ) (y : w.A.M.F) : g • w904492.w381057 R y = w904492.w381057 R (g • y) := by
  have e : ∀ u : w.A.M.F, g • u = w.A.v481252 g u := fun _ => rfl
  apply w560912.ext
  funext a
  rw [e, e, w058570.w372066]
  simp only [w904492.w381057, w560912.w722726, w560912.w664324]
  split_ifs
  · exact (w.A.act.hom g).w922136
  · rw [w058570.w372066]
  · exact (w.A.act.hom g).w696044

theorem w729761 {Γ : Type} {Z : w131897 → Γ} {y : w.A.M.F} (h : v050344 Z y) (R : ℕ) : v050344 Z (w904492.w381057 R y) :=
  fun g hg => by rw [w905817, h g hg]

theorem w163945 {Γ : Type} {Z : w131897 → Γ} {y : w.A.M.F} (h : v050344 Z y) (c : ℝ≥0) : v050344 Z (c • y) :=
  (w140289 Z).1.smul c y h

theorem w235173 (x y : w.A.M.F) : (x ⊞₂ y).w219048 = x.w219048 ⊞₂ y.w219048 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  simp only [w560912.w219048]
  rw [w560912.w115079, neg_add, ← w560912.w028171, ← w560912.w861523, w661912, ← w560912.w861523,
    w661912]

theorem w637253 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) : (w381257 s u).w219048 = w381257 s fun i => (u i).w219048 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  unfold w381257
  induction s.toList with
  | nil => simpa using w560912.w598705
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w235173, ih]

theorem w544185 {k : ℕ} {w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v w => w858857 v 0 0 * w858857 w 0 1 - w858857 v 0 1 * w858857 w 0 0 ≠ 0) (R : ℕ)
    (h : ∀ v, w904492.w327685 ((fun _ => (0 : w.A.M.F)) v) R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (w348812 w858857 w557112 hap (fun _ => (0 : w.A.M.F)) R h).v565840.v892529 p = 0 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  set w109557 := w348812 w858857 w557112 hap (fun _ => (0 : w.A.M.F)) 0 (fun _ => w904492.w327685.v665726) with hD0
  have h1 := w904492.w477901 (w348812 w858857 w557112 hap (fun _ => (0 : w.A.M.F)) R h) w109557 rfl p hp
  have w860464 : dist ((w348812 w858857 w557112 hap (fun _ => (0 : w.A.M.F)) R h).v565840.v892529 p) (w109557.v565840.v892529 p) ≤ 0 := by
    refine h1.trans (le_of_eq ?_)
    simp [hD0, w348812]
  have h2 := w904492.v999155.w093978 w109557 hp
  have w181890 : w109557.w492462 = 0 := by simp [hD0, w348812, w904492.v999155.w492462]
  rw [w181890] at h2
  have h2' := w883580.w165265 h2
  rw [Nat.cast_zero] at h2'
  have h3 := w936444.w152656 hm le_rfl h2'
  have h4 : w109557.v565840.v892529 p = 0 := by
    rw [← w196176]
    exact le_antisymm (by exact_mod_cast h3) (dist_nonneg)
  have h5 := dist_le_zero.1 w860464
  rw [h5, h4]

theorem w163627 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hu : w032032 u (R / t)) :
    w032032 (t • u) R := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [w560912.w927538 (ne_of_gt ht)]
    convert h1 using 2
    field_simp
  · rw [w560912.w927538 (ne_of_gt ht)]
    apply h2
    exact (lt_div_iff₀ w846707).2 (by rw [div_mul_cancel₀ _ w846707.ne']; exact ha)

theorem w704575 {a u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ} (hu : w032032 u (R / t))
    (hd : dist u a ≤ o) : dist (t • a) (w904492.w381057 R (t • a)) ≤ 2 * (t * o) + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hc : (t • u).v311397 (R : ℝ≥0) = t • u := w032032.w630759 (by exact_mod_cast w163627 ht hu)
  have h1 : dist (t • a) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left hd t.2
  have h2 : dist (t • u) ((t • a).v311397 (R : ℝ≥0)) ≤ t * o := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • u) (t • a)
    rw [hc] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans (by rw [dist_comm]; exact h1)
  have h3 : dist ((t • a).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • a)) ≤ 1 := by
    have h := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • a).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h
    exact h
  have := dist_triangle4 (t • a) (t • u) ((t • a).v311397 (R : ℝ≥0)) (w904492.w381057 R (t • a))
  linarith

theorem w850764 {σ : Type} (s : Finset σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, w904492.w327685 (u α) R) :
    w904492.w327685 (w381257 s u) (s.card * R) := by
  unfold w381257
  rw [← Finset.length_toList]
  induction s.toList with
  | nil => simpa using w904492.w327685.v665726
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring


theorem w710737 {σ : Type} (s : Finset σ) {a u : σ → w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ}
    (w181890 : s.card * R' ≤ R) {o : ℝ} (hu : ∀ α, w032032 (u α) (R' / t))
    (hd : ∀ α, dist (u α) (a α) ≤ o) :
    dist (w904492.w381057 R (t • w381257 s a)) (w381257 s fun α => w904492.w381057 R' (t • a α)) ≤
      s.card * (2 * (t * o) + 3) := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : w904492.w381057 R (0 : w.A.M.F) = 0 := (w904492.w327685.v665726.mono (Nat.zero_le R)).w381057
    simp [w715694, w903466.v171606, h0]
  · set S := w381257 s fun α => w904492.w381057 R' (t • a α) with w677583
    set X := t • w381257 s a with hX
    have hS : w904492.w327685 S R := (w850764 s fun α => w904492.w179018 R' _).mono w181890
    have w691372 : w904492.w381057 R S = S := hS.w381057
    have e1 : dist (w904492.w381057 R X) (X.v311397 (R : ℝ≥0)) ≤ 1 := by
      have h := w560912.w756577 (δ := 1) (θ := 0) one_pos (X.v311397 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      rw [dist_comm]
      exact h
    have e2 : dist (X.v311397 (R : ℝ≥0)) (S.v311397 (R : ℝ≥0)) ≤ dist X S := by
      have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul X S
      simpa only [NNReal.coe_one, one_mul] using h
    have w694113 : dist (S.v311397 (R : ℝ≥0)) S ≤ 1 := by
      have h := w560912.w756577 (δ := 1) (θ := 0) one_pos (S.v311397 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      have h' : (S.v311397 (R : ℝ≥0)).v189190 1 0 one_pos = S := w691372
      rw [h'] at h
      exact h
    have w033666 : dist X S ≤ ∑ α ∈ s, dist (t • a α) (w904492.w381057 R' (t • a α)) := by
      rw [hX, w024786]
      exact w121177 s _ _
    have w574061 : ∑ α ∈ s, dist (t • a α) (w904492.w381057 R' (t • a α)) ≤ s.card * (2 * (t * o) + 1) := by
      calc _ ≤ ∑ _α ∈ s, (2 * ((t : ℝ) * o) + 1) :=
            Finset.sum_le_sum fun α _ => w704575 ht (hu α) (hd α)
        _ = s.card * (2 * (t * o) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have := dist_triangle4 (w904492.w381057 R X) (X.v311397 (R : ℝ≥0)) (S.v311397 (R : ℝ≥0)) S
    nlinarith

theorem w123469 {σ : Type} (l : List σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, w904492.w327685 (u α) R) :
    w904492.w327685 ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using w904492.w327685.v665726
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring

theorem w843857 {σ Γ : Type} (Z : w131897 → Γ) (l : List σ) {u : σ → w.A.M.F} (hu : ∀ α ∈ l, v050344 Z (u α)) :
    v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (w140289 Z).1.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w140289 Z).1.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

theorem w924642 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)] {X : w131897 → ∀ α, Γ' α}
    (hX : w369767 X) {w501155 : Fin k → σ → w.A.M.F} {R' : ℕ} (w833458 : ∀ v α, w904492.w327685 (w501155 v α) R')
    (hfix : ∀ v α, v050344 (fun o => X o α) (w501155 v α)) (l : List σ) (hl : l.Nodup) (w287700 : ℕ)
    (hR : ∀ v, w904492.w327685 ((l.map (w501155 v)).foldr (· ⊞₂ ·) 0) w287700) :
    dist ((w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
          (fun v => (l.map (w501155 v)).foldr (· ⊞₂ ·) 0) w287700 hR).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((l.map fun α => (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
          (fun v => w501155 v α) R' (fun v => w833458 v α)).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).foldr (· ⊞₂ ·) 0) ≤
      10 * k * l.length := by
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := w167635.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  induction l generalizing w287700 with
  | nil =>
    have h0 := w544185 (w := w) (fun v => w734484 (ν v)) (w318072 hν) w287700 hR w190203
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero]
    rw [h0, dist_self]
  | cons a l ih =>
    obtain ⟨w789970, hl'⟩ := List.nodup_cons.1 hl
    have hy' : ∀ v, w904492.w327685 ((l.map (w501155 v)).foldr (· ⊞₂ ·) 0) (l.length * R') :=
      fun v => w123469 l (w833458 v)
    have hs : ∀ v, w904492.w327685 (w501155 v a ⊞₂ (l.map (w501155 v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') :=
      fun v => (w833458 v a).box (hy' v)
    have w611673 : w369767 (v908891 (fun o => X o a) fun o => fun j : {j // j ≠ a} => X o j) := by
      have := w723595 (v477383.w546029 (Equiv.piSplitAt a Γ')) X hX
      exact this
    have hX' : ∀ v, v050344 (fun o => fun j : {j // j ≠ a} => X o j) ((l.map (w501155 v)).foldr (· ⊞₂ ·) 0) := by
      intro v
      refine w843857 _ l fun β hβ => (hfix v β).mono ?_
      have w524668 : β ≠ a := fun h => w789970 (h ▸ hβ)
      intro o o' h
      exact congrFun h ⟨β, w524668⟩
    have w081924 := w249740 hν w167635 w611673 (fun v => w833458 v a) hy' hs (fun v => hfix v a) hX'
    set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
    set F : σ → w.A.M.F := fun α => (w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v))
      (w318072 hν) (fun v => w501155 v α) R' (fun v => w833458 v α)).v565840.v892529 q with hF
    set D1 := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
      (fun v => ((a :: l).map (w501155 v)).foldr (· ⊞₂ ·) 0) w287700 hR with hD1
    set D2 := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
      (fun v => w501155 v a ⊞₂ (l.map (w501155 v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') hs with w750152
    set w033410 := w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν)
      (fun v => (l.map (w501155 v)).foldr (· ⊞₂ ·) 0) (l.length * R') hy' with w453659
    have w169179 : D1.g = D2.g := by rw [hD1, w750152]; rfl
    have w899205 : ∀ v, D1.z v = D2.z v := fun v => by rw [hD1, w750152]; rfl
    have e0 : dist (D1.v565840.v892529 q) (D2.v565840.v892529 q) ≤ 0 := by
      refine (w904492.w477901 D1 D2 w169179 q w190203).trans (le_of_eq ?_)
      simp only [w899205, dist_self, Finset.sum_const_zero]
    have e1 : dist (w033410.v565840.v892529 q) ((l.map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * l.length := ih hl' (l.length * R') hy'
    have e2 := w903466.w933315 (F a) (w033410.v565840.v892529 q) (F a) ((l.map F).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at e2
    have w183246 : dist (D2.v565840.v892529 q) (F a ⊞₂ w033410.v565840.v892529 q) ≤ 10 * k := w081924
    show dist (D1.v565840.v892529 q) (((a :: l).map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * ((a :: l).length : ℕ)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (dist_triangle4 (D1.v565840.v892529 q) (D2.v565840.v892529 q) (F a ⊞₂ w033410.v565840.v892529 q)
      (F a ⊞₂ (l.map F).foldr (· ⊞₂ ·) 0)).trans (add_le_add (add_le_add e0 w183246) (e2.trans e1))
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end w920300.w121671.w477555
