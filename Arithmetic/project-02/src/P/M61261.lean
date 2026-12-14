module
public import P.M03898
public import P.M43091
public import P.M34542
public import P.M60464

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K] {σ : v088177} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.w380327 → k[X][Y]}

private theorem w084879 (x : K) (P : v921748 k K) : (w269440 k x)⁻ P = max (-P.v121985 x) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, w042603]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w480974 {D : w385141 k K} (h : 0 ≤ D) (P : v921748 k K) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

omit [IsAlgClosed k] [w523590 k K] in
private theorem w624437 {n : ℕ} (hk : w368040 k n) {e : ℤ} (h0 : 0 < e) (hn : e ≤ n) :
    (e : k) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  rw [Int.cast_natCast]
  exact hk m (by omega) (by omega)

private theorem w309741.w466864 {x y : K} {G : k[X][Y]} (h : w309741 x y G)
    (hk : w368040 k G.natDegree) {P : v921748 k K} (hx : P.1 x ≤ 1) :
    0 < P.v121985 (x - algebraMap k K (P.ev x)) ∧ P.v121985 (x - algebraMap k K (P.ev x)) ≤ G.natDegree ∧
      w084503 k x P = P.v121985 (x - algebraMap k K (P.ev x)) - 1 := by
  set t := x - algebraMap k K (P.ev x)
  have w846707 : t ≠ 0 := fun e => h.transcendental (by
    rw [show x = algebraMap k K (P.ev x) by rw [← sub_eq_zero]; exact e]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.v121985 t := (P.v456744 w846707).2 (v921748.w350113 P hx)
  have hle : P.v121985 t ≤ G.natDegree := by
    rw [h.natDegree_eq]; exact w626574 h.transcendental P _
  refine ⟨hpos, hle, ?_⟩
  have hd : w093574 k P.u x = w093574 k P.u t := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  rw [w084503, hd, (w603569 P w846707 (w624437 hk hpos hle)).2]

private theorem w309741.w823939 {x y : K} {G : k[X][Y]} (h : w309741 x y G)
    (hk : w368040 k G.natDegree) {P : v921748 k K} (hx : ¬P.1 x ≤ 1) :
    0 < -P.v121985 x ∧ -P.v121985 x ≤ G.natDegree ∧ w084503 k x P = P.v121985 x - 1 := by
  have hx0 : x ≠ 0 := fun e => hx (by simp [e])
  have hpos : 0 < -P.v121985 x := by
    have := (P.w866371 x).not.2 hx; omega
  have hle : -P.v121985 x ≤ G.natDegree := by
    have := w480974 (negPart_nonneg (w269440 k x)) P
    rw [w674317 h.transcendental, w084879, ← h.natDegree_eq] at this
    omega
  refine ⟨hpos, hle, ?_⟩
  rw [w084503, (w603569 P hx0 (by
    rw [show P.v121985 x = -(-P.v121985 x) by ring, Int.cast_neg, neg_ne_zero]
    exact w624437 hk hpos hle)).2]

private theorem w309741.w444449 {x y : K} {G : k[X][Y]} (h : w309741 x y G)
    (hd : w856334 G.natDegree G) (hk : w368040 k G.natDegree) (hsep : w903725 k x) {w : ℕ} (hw : 0 < w)
    {s : K} (hs : s ∈ w943667 k x w) :
    s * aevalAeval x y (derivative G) ^ (w * G.natDegree - 1) ∈
      w169090 ((((w * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (w269440 k x)⁻) := by
  set n := G.natDegree
  set g := aevalAeval x y (derivative G)
  have hg : g ≠ 0 := h.w417036.2 hsep
  have hx0 : x ≠ 0 := fun e => h.transcendental (e ▸ isAlgebraic_zero)
  have w977443 : g ∈ w169090 (((n - 1 : ℕ) : ℤ) • (w269440 k x)⁻) :=
    w749013 hx0 (w678845 hx0 h.monic hd h.aeval_eq_zero) hd.v367928
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  refine (w904456 (mul_ne_zero hs0 (pow_ne_zero _ hg))).2 fun P => ?_
  have h1 := (w904456 hs0).1 hs P
  have h2 := (w904456 hg).1 w977443 P
  have w143865 : 0 < n := h.v708298
  set W := w * n - 1 with hW
  simp only [Finsupp.smul_apply, smul_eq_mul, w038727 hsep, w084879] at h1 h2 ⊢
  rw [P.v232594 hs0 (pow_ne_zero _ hg), ← zpow_natCast, P.w674486]
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  have w547309 : (0 : ℤ) ≤ W := by positivity
  rw [hn1] at h2
  push_cast [hn1]
  by_cases hx : P.1 x ≤ 1
  · have hxo : 0 ≤ P.v121985 x := (P.w866371 x).2 hx
    rw [max_eq_right (by omega)]
    have hy := w001267 P h.monic h.aeval_eq_zero hx
    have hg1 : 0 ≤ P.v121985 g := (P.w866371 _).2 (w090161 P hx hy _)
    obtain ⟨he0, w841737, hdx⟩ := h.w466864 hk hx
    rcases hg1.eq_or_lt with hg0 | hg0
    · have w926297 : w966096 x y G P := ⟨hx, by rw [P.w719894 hg, ← hg0, neg_zero, WithZero.exp_zero]⟩
      have := w926297.w098695 h.monic h.aeval_eq_zero h.w477668
      rw [this] at h1
      rw [← hg0]
      simp only [mul_zero, neg_zero, add_zero] at h1 ⊢
      exact h1
    · have w041106 : (W : ℤ) = w * n - 1 := by
        have : 1 ≤ w * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' w143865.ne')
        omega
      rw [hdx] at h1
      nlinarith [mul_nonneg w547309 (show (0:ℤ) ≤ P.v121985 g - 1 by omega),
        mul_nonneg (show (0:ℤ) ≤ w by positivity) (show (0:ℤ) ≤ n - P.v121985 (x - algebraMap k K (P.ev x)) by omega)]
  · obtain ⟨he0, w841737, hdx⟩ := h.w823939 hk hx
    rw [max_eq_left (by omega)] at h2 ⊢
    rw [hdx] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 w547309, show (0:ℤ) ≤ w by positivity]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w579446 {A : w385141 k K} {u : K} (hu : u ∈ w169090 A) (j : ℕ) : u ^ j ∈ w169090 ((j : ℤ) • A) := by
  induction j with
  | zero => simp [w459524]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact w491780 ih hu

omit [IsAlgClosed k] [w523590 k K] in
private theorem w435312 {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (u : α → k[X][Y]) :
    w916766 x y G n w (∑ a ∈ s, u a) = ∑ a ∈ s, w916766 x y G n w (u a) := by
  simp only [w916766, map_sum, Finset.sum_div]

private theorem w790043 {ξ t : K} (hξ : w903725 k ξ) (ht : w903725 k t) {w : ℕ} {s : K}
    (hs : s ∈ w943667 k ξ w) : s / w093574 k ξ t ^ w ∈ w943667 k t w := by
  have hD : w093574 k ξ t ≠ 0 := (w646193 hξ).1 ht
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [w943667, w756711 hs0] at hs
  rw [w943667, w756711 (div_ne_zero hs0 (pow_ne_zero _ hD)), w101210 hξ ht, div_eq_mul_inv,
    w837436 hs0 (inv_ne_zero (pow_ne_zero _ hD)), ← zpow_natCast, ← zpow_neg, w282975]
  convert hs using 1
  rw [smul_add, neg_smul]
  abel

private theorem w606494 {x : K} (hx : w903725 k x) (P : v921748 k K) : -(2 * (w269440 k x)⁻ P) ≤ w084503 k x P := by
  rw [w084879]
  by_cases h1 : P.1 x ≤ 1
  · have := (P.w866371 x).2 h1
    have h0 : 0 ≤ w084503 k x P := (P.w866371 _).2 (w182509 P h1)
    rw [max_eq_right (by omega)]
    omega
  · have hneg : P.v121985 x < 0 := by have := (P.w866371 x).not.2 h1; omega
    have hx0 : x ≠ 0 := fun e => h1    (by simp [e])
    have hd : w093574 k P.u x ≠ 0 :=   (w646193 (w847504 P)).1 hx
    have w573381 := w852390            P hx0
    rw [P.w719894 hd, WithZero.exp_le_exp] at w573381
    rw [max_eq_left (by omega), w084503]
    omega

theorem w309741.w355273 {x y : K} {G : k[X][Y]} {n : ℕ} (h : w309741 x y G)
    (hn : G.natDegree = n) (hd : w856334 n G) (hk : w368040 k n) {w : ℕ} (hw : 0 < w) {s : K}
    (hs : s ∈ w943667 k x w) : ∃ u : k[X][Y], u.degree < n ∧ w856334 (w * n ^ 2) u ∧ s = w916766 x y G n w u := by
  subst hn
  have w143865 := h.v708298
  have hsep : w903725 k x := w847999 h.transcendental h.w477668
    (by rw [← h.natDegree_eq]; exact hk _ w143865 le_rfl)
  have hg := h.w417036.2 hsep
  obtain ⟨q, w146431, hqt, hq⟩ := h.w165018 hd hsep (h.w444449 hd hk hsep hw hs)
  have hwn : 1 ≤ w * G.natDegree := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' w143865.ne')
  refine ⟨q, w146431, hqt.mono ?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, G.natDegree = b + 1 := ⟨_, (Nat.sub_add_cancel w143865).symm⟩
    rw [hb] at hwn ⊢
    obtain ⟨a, ha⟩ : ∃ a, w * (b + 1) = a + 1 := ⟨_, (Nat.sub_add_cancel hwn).symm⟩
    rw [ha]
    simp only [Nat.add_sub_cancel]
    have e : a * b + (b + 1) - 1 = a * b + b := by omega
    rw [e, sq, ← mul_assoc, ha]
    nlinarith
  · rw [w916766, ← hq, eq_div_iff (pow_ne_zero _ hg), mul_assoc, ← pow_succ, Nat.sub_add_cancel hwn]

namespace v088177

theorem w163507.w835323 (h : σ.w163507 ξ υ G N) (hk : w368040 k σ.w095456) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {s : K} (hs : s ∈ w943667 k ξ w) :
    ∃ u : k[X][Y], w856334 (w * σ.w095456 ^ 2) u ∧ s = σ.w598524 ξ υ G N c w u := by
  obtain ⟨-, hξ, -⟩ := h.w761204
  have hxc := h.w346957 c
  have hD : w093574 k ξ (σ.w940468 ξ υ G N c) ≠ 0 := (w646193 hξ).1 hxc
  obtain ⟨u, -, hu, e⟩ := (h.w284285 c).w355273 (h.natDegree_eq c) (h.w639936 c) hk hw
    (w790043 hξ hxc hs)
  refine ⟨u, hu, ?_⟩
  rw [w598524, ← e, div_mul_cancel₀ _ (pow_ne_zero _ hD)]

private theorem v420879.w656191 (h : σ.v420879 ξ υ G N) (c : σ.Γ) :
    w093574 k ξ (σ.w940468 ξ υ G N c) ^ 4 / σ.w462496 ξ υ G N c 0 ∈
      w169090 (((9 : ℕ) : ℤ) • (w269440 k (σ.w940468 ξ υ G N c))⁻) := by
  obtain ⟨-, hξ, -⟩ := h.w915059.w761204
  have hc := h.w667821 c
  have hxc : w903725 k (σ.w940468 ξ υ G N c) := hc.w346957
  have hD : w093574 k ξ (σ.w940468 ξ υ G N c) ≠ 0 := (w646193 hξ).1 hxc
  have hs0 := hc.v915263.1
  refine (w904456 (div_ne_zero (pow_ne_zero _ hD) hs0)).2 fun P => ?_
  have e1 := congrArg (· P) hc.w720516
  have e2 := congrArg (· P) (w101210 hξ hxc)
  have w694113 := w606494 hxc P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, w042603, w038727 hxc] at e1 e2 ⊢
  rw [div_eq_mul_inv, P.v232594 (pow_ne_zero _ hD) (inv_ne_zero hs0), ← zpow_natCast, P.w674486,
    ← zpow_neg_one, P.w674486]
  push_cast at e1 ⊢
  linarith

theorem v420879.w168040 (h : σ.v420879 ξ υ G N) (c : σ.Γ) {u : k[X][Y]}
    (hu : σ.w462496 ξ υ G N c 0 = σ.w598524 ξ υ G N c 4 u) :
    ∃ V : k[X][Y], w856334 (σ.w095456 + 8) V ∧ G c ∣ derivative (G c) ^ (4 * σ.w095456 + 1) - u * V := by
  obtain ⟨-, hξ, -⟩ := h.w915059.w761204
  have hc := h.w667821 c
  have hp := hc.w284285
  have hD : w093574 k ξ (σ.w940468 ξ υ G N c) ≠ 0 := (w646193 hξ).1 hc.w346957
  have hs0 := hc.v915263.1
  have hg := hp.w417036.2 hc.w346957
  obtain ⟨q, -, hq, e⟩ := hp.w165018 hc.w639936 hc.w346957 (h.w656191 c)
  rw [h.natDegree_eq c] at hq
  refine ⟨q, hq.mono (by omega), ?_⟩
  rw [w598524, w916766, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hg)] at hu
  rw [← hp.w316870, map_sub, map_mul, map_pow, ← e, sub_eq_zero, div_mul_eq_mul_div,
    mul_div_assoc', eq_div_iff hs0]
  linear_combination aevalAeval (σ.w940468 ξ υ G N c) (σ.w225255 ξ υ G N c) (derivative (G c)) * hu

theorem v420879.w193830 (h : σ.v420879 ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    ∃ A : Fin 2 → k[X][Y], (∀ b, w856334 (3 * σ.w095456 + 1) (A b)) ∧
      G σ.w827718 ∣ N (σ.s c j) ^ (4 * σ.w095456 + 1) -
        ∑ b, σ.w626054 N (σ.base b) (3 * σ.w095456 + 1) (A b) *
          (N (σ.s (σ.base b) 0) * σ.w673880 G N (σ.base b)) := by
  have hpc := h.w915059
  obtain ⟨hp, hξ, -⟩ := hpc.w761204
  have hA : (((4 : ℕ) : ℤ) • w963748 k ξ).degree = σ.w095456 := by
    have := (h.w667821 c).v416253
    rw [h.natDegree_eq c] at this
    exact this.symm
  have hg : 2 * w236986 k K + 1 ≤ σ.w095456 := by
    rw [h.w858492, w095456]
    have := σ.two_le
    omega
  obtain ⟨q, q', hq, hq', e⟩ := w073522 (h.w667821 (σ.base 0)) (h.w667821 (σ.base 1)) hA hg h.cover
    le_rfl (w579446 ((h.w667821 c).mem j) (4 * σ.w095456 + 1))
  have hm : 4 * σ.w095456 + 1 - σ.w095456 = 3 * σ.w095456 + 1 := by omega
  rw [hm] at hq hq' e
  refine ⟨![q, q'], fun b => by fin_cases b <;> assumption, ?_⟩
  rw [← hp.w174153 hξ σ.w095456 ((4 * σ.w095456 + 1) * 4), w403825, w435312,
    Fin.sum_univ_two]
  have e0 := hpc.w972234 (σ.base 0) (3 * σ.w095456 + 1) q
  have e1 := hpc.w972234 (σ.base 1) (3 * σ.w095456 + 1) q'
  have p0 := hpc.w237724 (σ.base 0)
  have p1 := hpc.w237724 (σ.base 1)
  unfold w777204 at e0 e1 p0 p1
  have hw : (4 * σ.w095456 + 1) * 4 = 4 * (3 * σ.w095456 + 1) + 4 * σ.w095456 := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw, w595581, e0, e1, p0, p1]
  exact e

theorem v420879.w078645 (h : σ.v420879 ξ υ G N) :
    ∃ α ∈ w943667 k ξ 40, ∃ γ ∈ w943667 k ξ 40, σ.w462496 ξ υ G N (σ.base 1) 0 ^ 19 =
      α * σ.w462496 ξ υ G N σ.w827718 0 ^ 9 + γ * σ.w462496 ξ υ G N σ.w827718 0 ^ 8 := by
  obtain ⟨-, hξ, -⟩ := h.w915059.w761204
  have hc0 := h.w667821 σ.w827718
  have hs0 := hc0.v915263.1
  have w216390 := hc0.w720516
  have hx : w125730 (σ.w462496 ξ υ G N σ.w827718) = ξ := h.w598979
  rw [hx] at w216390
  set W := w963748 k ξ with w591657
  set s0 := σ.w462496 ξ υ G N σ.w827718 0 with w593243
  have hloc : ∀ P : v921748 k K, (P.1 ξ ≤ 1 → 0 ≤ W P ∧ P.v121985 s0 = -(4 * W P)) ∧
      (¬P.1 ξ ≤ 1 → W P = -2 ∧ P.v121985 s0 = 1 - 4 * W P) := by
    intro P
    have e := congrArg (· P) w216390
    have hW : W P = w084503 k ξ P := w038727 hξ P
    simp only [w084879, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, w042603] at e
    push_cast at e
    constructor
    · intro hx1
      have := (P.w866371 ξ).2 hx1
      have h0 : 0 ≤ w084503 k ξ P := (P.w866371 _).2 (w182509 P hx1)
      rw [max_eq_right (by omega)] at e
      omega
    · intro hx1
      have hneg : P.v121985 ξ < 0 := by have := (P.w866371 ξ).not.2 hx1; omega
      have h1 : P.v121985 ξ = -1 := by have := h.w595605 P; omega
      have w218222 : ξ ≠ 0 := fun e0 => hx1 (by simp [e0])
      have hd := (w603569 P w218222 (by rw [h1]; simp)).2
      rw [max_eq_left (by omega)] at e
      have w390048 : W P = -2 := by rw [hW, w084503, hd, h1]; norm_num
      exact ⟨w390048, by omega⟩
  have ord_pow : ∀ (P : v921748 k K) (m : ℕ), P.v121985 (s0 ^ m) = m * P.v121985 s0 := fun P m => by
    rw [← zpow_natCast, P.w674486]
  have hmem : ∀ m : ℕ, 8 ≤ m → m ≤ 9 → s0 ^ m ∈ w169090 ((36 : ℤ) • W) := fun m hm hm' =>
    (w904456 (pow_ne_zero _ hs0)).2 fun P => by
      rw [ord_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hx1 : P.1 ξ ≤ 1
      · obtain ⟨h0, h1⟩ := (hloc P).1 hx1
        rw [h1]
        have : (m : ℤ) ≤ 9 := by exact_mod_cast hm'
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 9 - m by omega) h0]
      · obtain ⟨h0, h1⟩ := (hloc P).2 hx1
        rw [h1, h0]
        have : (8 : ℤ) ≤ m := by exact_mod_cast hm
        nlinarith
  have w559697 : ∀ P, w279540 ((36 : ℤ) • W) (s0 ^ 9) P ∨ w279540 ((36 : ℤ) • W) (s0 ^ 8) P := fun P => by
    rw [w788324 (pow_ne_zero _ hs0), w788324 (pow_ne_zero _ hs0), ord_pow, ord_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hx1 : P.1 ξ ≤ 1
    · left
      rw [((hloc P).1 hx1).2]
      push_cast
      ring
    · right
      obtain ⟨h0, h1⟩ := (hloc P).2 hx1
      rw [h1, h0]
      norm_num
  have hA : (((4 : ℕ) : ℤ) • W).degree = σ.w095456 := by
    have := hc0.v416253
    rw [h.natDegree_eq] at this
    exact this.symm
  have w795580 : 2 * (w236986 k K : ℤ) - 1 ≤ ((76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W).degree := by
    have e : (76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W = ((4 : ℕ) : ℤ) • W := by
      rw [← sub_smul, ← sub_smul]
      norm_num
    rw [e, hA, h.w858492, w095456]
    have := σ.two_le
    omega
  have hw : σ.w462496 ξ υ G N (σ.base 1) 0 ^ 19 ∈ w169090 ((76 : ℤ) • W) := by
    have := w579446 ((h.w667821 (σ.base 1)).mem 0) 19
    rwa [smul_smul] at this
  obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, e⟩ := Submodule.mem_sup.1
    ((w841424 (hmem 9 (by norm_num) le_rfl) (hmem 8 le_rfl (by norm_num)) (pow_ne_zero _ hs0) (pow_ne_zero _ hs0)
      w559697 w795580).le hw)
  have w560937 : (76 : ℤ) • W - (36 : ℤ) • W = ((40 : ℕ) : ℤ) • W := by
    rw [← sub_smul]
    norm_num
  rw [w560937] at hf hf'
  refine ⟨f, hf, f', hf', ?_⟩
  rw [← e]
  simp only [LinearMap.mulLeft_apply]
  ring

end v088177

end w439130.w250134
