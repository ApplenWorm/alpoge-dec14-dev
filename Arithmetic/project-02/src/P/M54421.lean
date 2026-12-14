import P.M40020

noncomputable section

open Finset

namespace w439130.w705092.Order

private def w827453 {α : Type} [LinearOrder α] (a b : α) : ℝ :=
  if a < b then 1 else if b < a then -1 else 0

private lemma w645776 {α : Type} [LinearOrder α] (a b c : α) :
    |w827453 a b + w827453 b c + w827453 c a| ≤ 1 := by
  unfold w827453
  split_ifs <;> first | (exfalso; order) | norm_num

private lemma w884092 {k m : ℕ} (ι : Fin k → Fin m) (H : Fin m → ℝ)
    (b : Fin k → ℝ) : ∑ j, H (ι j) * b j = ∑ q, H q * ∑ j with ι j = q, b j := by
  rw [← Finset.sum_fiberwise Finset.univ ι (fun j => H (ι j) * b j)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

private lemma w635049 {k m : ℕ} (ι : Fin k → Fin m) (G : Fin m → Fin m → ℝ)
    (a b : Fin k → ℝ) : ∑ i, ∑ j, G (ι i) (ι j) * a i * b j =
      ∑ p, ∑ q, G p q * (∑ i with ι i = p, a i) * ∑ j with ι j = q, b j := by
  have h1 : ∀ i, ∑ j, G (ι i) (ι j) * a i * b j =
      (∑ q, G (ι i) q * ∑ j with ι j = q, b j) * a i := by
    intro i
    rw [← w884092 ι (G (ι i)) b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have h2 := w884092 ι (fun p => ∑ q, G p q * ∑ j with ι j = q, b j) a
  rw [h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

private lemma w562349 {m : ℕ} (w : Fin m → ℂ) :
    ∑ p, ∑ q, w827453 p q * (w p).re * (w q).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
  have hsplit : ∀ p q : Fin m, w827453 p q * (w p).re * (w q).im =
      (if p < q then (w p).re * (w q).im else 0) - if q < p then (w p).re * (w q).im else 0 := by
    intro p q
    unfold w827453
    split_ifs <;> first | (exfalso; order) | ring
  have w035544 : ∀ p q : Fin m, (if p < q then (star (w p) * w q).im else 0) =
      (if p < q then (w p).re * (w q).im else 0) - if p < q then (w q).re * (w p).im else 0 := by
    intro p q
    split_ifs
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · ring
  simp_rw [Finset.sum_filter, w035544, hsplit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun p q => if p < q then (w p).re * (w q).im else 0)]

private lemma w244861 (hP : v601317) {k m : ℕ} (ι : Fin k → Fin m) (v : Fin k → ℂ)
    (w573381 : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, w827453 (ι i) (ι j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  set w : Fin m → ℂ := fun p => ∑ i with ι i = p, v i
  have hw : ∑ p, w p = 0 := by
    simp only [w]
    rw [Finset.sum_fiberwise]
    exact w573381
  have hnorm : ∑ p, ‖w p‖ ≤ ∑ i, ‖v i‖ :=
    calc ∑ p, ‖w p‖ ≤ ∑ p, ∑ i with ι i = p, ‖v i‖ :=
          Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ = ∑ i, ‖v i‖ := Finset.sum_fiberwise Finset.univ ι _
  have w795422 : ∀ p, ∑ i with ι i = p, (v i).re = (w p).re := fun p => by
    simp only [w, Complex.re_sum]
  have w588651 : ∀ p, ∑ i with ι i = p, (v i).im = (w p).im := fun p => by
    simp only [w, Complex.im_sum]
  have hsum : ∑ i, ∑ j, w827453 (ι i) (ι j) * (v i).re * (v j).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
    have h := w635049 ι w827453 (fun i => (v i).re) (fun j => (v j).im)
    rw [h]
    simp_rw [w795422, w588651]
    exact w562349 w
  rw [hsum]
  calc _ ≤ (∑ p, ‖w p‖) ^ 2 := hP m w hw
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnorm 2

private lemma w137591 (hP : v601317) {α : Type} [LinearOrder α] {k : ℕ} (y : Fin k → α)
    (v : Fin k → ℂ) (w573381 : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, w827453 (y i) (y j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  classical
  set S := Finset.univ.image y
  let φ := S.orderIsoOfFin rfl
  let ι : Fin k → Fin S.card := fun i => φ.symm ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  have hι : ∀ i j, w827453 (y i) (y j) = w827453 (ι i) (ι j) := by
    intro i j
    simp only [w827453, ι, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  simp_rw [hι]
  exact w244861 hP ι v w573381

section w689187

variable {T : Type} [LinearOrder T]

private def w900068 (z : T ≃o T) (n : ℤ) (t : T) : T := (z.toEquiv ^ n) t

private lemma w793527 (z : T ≃o T) (t : T) : w900068 z 0 t = t := by
  simp [w900068]

private lemma w802592 (z : T ≃o T) (a b : ℤ) (t : T) :
    w900068 z (a + b) t = w900068 z a (w900068 z b t) := by
  simp [w900068, zpow_add, Equiv.Perm.mul_apply]

private lemma w118715 (z : T ≃o T) (t : T) : w900068 z 1 t = z t := by
  simp [w900068]

private lemma w575377 (z : T ≃o T) (n : ℕ) (t : T) : w900068 z n t = z^[n] t := by
  simp [w900068, zpow_natCast, Equiv.Perm.coe_pow]

private lemma w136604 (z : T ≃o T) (n : ℤ) (a b : T) :
    w900068 z n a ≤ w900068 z n b ↔ a ≤ b := by
  induction n using Int.induction_on with
  | zero => simp [w793527]
  | succ n ih =>
    rw [add_comm, w802592, w802592, w118715, w118715, z.le_iff_le, ih]
  | pred n ih =>
    have key : ∀ x, w900068 z (-(n : ℤ)) x = w900068 z 1 (w900068 z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← w802592]
      congr 1
      ring
    rw [← ih, key a, key b, w118715, w118715, z.le_iff_le]

private lemma w906973 (z : T ≃o T) (n : ℤ) (a b : T) :
    w900068 z n a < w900068 z n b ↔ a < b := by
  simp only [lt_iff_not_ge, w136604]

private lemma w529639 (z : T ≃o T) {g : T → T} (w101753 : ∀ t, g (z t) = z (g t)) (n : ℤ)
    (t : T) : g (w900068 z n t) = w900068 z n (g t) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp [w793527]
  | succ n ih => rw [add_comm, w802592, w802592, w118715, w118715, w101753, ih]
  | pred n ih =>
    have key : ∀ x, w900068 z (-(n : ℤ)) x = z (w900068 z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← w118715, ← w802592]
      congr 1
      ring
    apply z.injective
    rw [← w101753, ← key, ← key, ih]

variable (z : T ≃o T) (hz : ∀ s t, ∃ n : ℕ, t < z^[n] s)
include hz

private lemma w833966 (s : T) : s < z s := by
  by_contra h
  replace h := not_lt.mp h
  obtain ⟨n, hn⟩ := hz s s
  have : ∀ m : ℕ, z^[m] s ≤ s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (z.monotone ih).trans h
  exact (this n).not_gt hn

private lemma w829298 (s : T) : StrictMono fun n : ℤ => w900068 z n s := by
  refine strictMono_int_of_lt_succ fun n => ?_
  rw [add_comm, w802592, w118715]
  exact w833966 z hz _

private lemma w592155 (s t : T) :
    ∃ n : ℤ, w900068 z n s ≤ t ∧ t < w900068 z (n + 1) s := by
  obtain ⟨M, hM⟩ := hz s t
  obtain ⟨L, hL⟩ := hz t s
  rw [← w575377] at hM hL
  have w800715 : w900068 z (-(L : ℤ)) s ≤ t := by
    rw [← w136604 z L, ← w802592, add_neg_cancel, w793527]
    exact hL.le
  have hbdd : ∀ n : ℤ, w900068 z n s ≤ t → n ≤ M := fun n hn =>
    ((w829298 z hz s).lt_iff_lt.1 (hn.trans_lt hM)).le
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd ⟨M, hbdd⟩ ⟨_, w800715⟩
  exact ⟨n, hn, lt_of_not_ge fun h => by have := hmax (n + 1) h; omega⟩

private def w321886 (s t : T) : ℤ := Classical.choose (w592155 z hz s t)

private lemma w401567 (s t : T) :
    w900068 z (w321886 z hz s t) s ≤ t ∧ t < w900068 z (w321886 z hz s t + 1) s :=
  Classical.choose_spec (w592155 z hz s t)

private lemma w593133 {s t : T} {n : ℤ} (h1 : w900068 z n s ≤ t)
    (h2 : t < w900068 z (n + 1) s) : w321886 z hz s t = n := by
  obtain ⟨h3, h4⟩ := w401567 z hz s t
  have hm := w829298 z hz s
  have ha : n < w321886 z hz s t + 1 := hm.lt_iff_lt.1 (h1.trans_lt h4)
  have hb : w321886 z hz s t < n + 1 := hm.lt_iff_lt.1 (h3.trans_lt h2)
  omega

private lemma w609019 (s t : T) (a b : ℤ) :
    w321886 z hz (w900068 z a s) (w900068 z b t) = w321886 z hz s t + b - a := by
  obtain ⟨h1, h2⟩ := w401567 z hz s t
  apply w593133
  · rw [← w802592, show w321886 z hz s t + b - a + a = b + w321886 z hz s t by ring,
      w802592, w136604]
    exact h1
  · rw [← w802592, show w321886 z hz s t + b - a + 1 + a = b + (w321886 z hz s t + 1)
      by ring, w802592, w906973]
    exact h2

private lemma w135588 {g : T → T} (hg : StrictMono g) (w101753 : ∀ t, g (z t) = z (g t))
    (s t : T) : w321886 z hz (g s) (g t) = w321886 z hz s t := by
  obtain ⟨h1, h2⟩ := w401567 z hz s t
  apply w593133
  · rw [← w529639 z w101753]
    exact hg.monotone h1
  · rw [← w529639 z w101753]
    exact hg h2

private lemma w134953 {b s t : T} (hs : b ≤ s ∧ s < z b) (ht : b ≤ t ∧ t < z b) :
    w321886 z hz s t = if s ≤ t then 0 else -1 := by
  split_ifs with h
  · apply w593133
    · rwa [w793527]
    · rw [zero_add, w118715]
      exact ht.2.trans_le (z.monotone hs.1)
  · replace h := not_le.mp h
    apply w593133
    · rw [← w136604 z 1, ← w802592, add_neg_cancel, w793527,
        w118715]
      exact hs.2.le.trans (z.monotone ht.1)
    · rwa [neg_add_cancel, w793527]

private def w280650 (s t : T) : ℝ := ((w321886 z hz s t : ℝ) - w321886 z hz t s) / 2

private def reduce (b t : T) : T := w900068 z (-w321886 z hz b t) t

private lemma w930315 (b t : T) : b ≤ reduce z hz b t ∧ reduce z hz b t < z b := by
  obtain ⟨h1, h2⟩ := w401567 z hz b t
  have ht : w900068 z (w321886 z hz b t) (reduce z hz b t) = t := by
    rw [reduce, ← w802592, add_neg_cancel, w793527]
  set n := w321886 z hz b t
  rw [← ht, w136604] at h1
  rw [← ht, w802592, w906973, w118715] at h2
  exact ⟨h1, h2⟩

private lemma w653298 (b s t : T) : w280650 z hz s t =
    w827453 (reduce z hz b s) (reduce z hz b t) / 2 + w321886 z hz b t - w321886 z hz b s := by
  have hs : s = w900068 z (w321886 z hz b s) (reduce z hz b s) := by
    rw [reduce, ← w802592, add_neg_cancel, w793527]
  have ht : t = w900068 z (w321886 z hz b t) (reduce z hz b t) := by
    rw [reduce, ← w802592, add_neg_cancel, w793527]
  have hst := w609019 z hz (reduce z hz b s) (reduce z hz b t)
    (w321886 z hz b s) (w321886 z hz b t)
  have w082701 := w609019 z hz (reduce z hz b t) (reduce z hz b s)
    (w321886 z hz b t) (w321886 z hz b s)
  rw [← hs, ← ht] at hst
  rw [← hs, ← ht] at w082701
  have h1 := w134953 z hz (w930315 z hz b s) (w930315 z hz b t)
  have h2 := w134953 z hz (w930315 z hz b t) (w930315 z hz b s)
  unfold w280650
  rw [hst, w082701, h1, h2]
  unfold w827453
  push_cast
  split_ifs <;> first | (exfalso; order) | ring

end w689187

theorem w158724 : w454753 := by
  intro hP T _ z hz
  refine ⟨w280650 z hz, ⟨fun s t => ?_, fun r s t => ?_, ?_⟩, fun s t => ?_, ?_⟩
  · unfold w280650
    ring
  · unfold w938861
    rw [w653298 z hz r r s, w653298 z hz r s t, w653298 z hz r t r]
    have h := w645776 (reduce z hz r r) (reduce z hz r s) (reduce z hz r t)
    rw [show w827453 (reduce z hz r r) (reduce z hz r s) / 2 + w321886 z hz r s -
        w321886 z hz r r + (w827453 (reduce z hz r s) (reduce z hz r t) / 2 +
        w321886 z hz r t - w321886 z hz r s) + (w827453 (reduce z hz r t)
        (reduce z hz r r) / 2 + w321886 z hz r r - w321886 z hz r t) =
        (w827453 (reduce z hz r r) (reduce z hz r s) + w827453 (reduce z hz r s)
        (reduce z hz r t) + w827453 (reduce z hz r t) (reduce z hz r r)) / 2 by ring,
      abs_div, abs_two]
    linarith
  · intro k x v w573381
    cases k with
    | zero => simp
    | succ k =>
      set b := x 0
      have hR : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, w573381, Complex.zero_re]
      have hI : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, w573381, Complex.zero_im]
      have hc : ∀ i j, w280650 z hz (x i) (x j) * (v i).re * (v j).im =
          w827453 (reduce z hz b (x i)) (reduce z hz b (x j)) * (v i).re * (v j).im / 2 +
            (v i).re * ((w321886 z hz b (x j) : ℝ) * (v j).im) -
            (w321886 z hz b (x i) : ℝ) * (v i).re * (v j).im := by
        intro i j
        rw [w653298 z hz b]
        ring
      have h1 : ∑ i, ∑ j, (v i).re * ((w321886 z hz b (x j) : ℝ) * (v j).im) = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hR, zero_mul]
      have h2 : ∑ i, ∑ j, (w321886 z hz b (x i) : ℝ) * (v i).re * (v j).im = 0 := by
        simp_rw [← Finset.mul_sum, hI, mul_zero, Finset.sum_const_zero]
      simp_rw [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [h1, h2, add_zero, sub_zero, abs_div, abs_two]
      have h := w137591 hP (fun i => reduce z hz b (x i)) v w573381
      linarith
  · unfold w280650
    have h1 := w609019 z hz s t 0 1
    have h2 := w609019 z hz t s 1 0
    simp only [w793527, w118715] at h1 h2
    rw [h1, h2]
    push_cast
    ring
  · intro g hg w101753 s t
    unfold w280650
    rw [w135588 z hz hg w101753 s t, w135588 z hz hg w101753 t s]

end w439130.w705092.Order
