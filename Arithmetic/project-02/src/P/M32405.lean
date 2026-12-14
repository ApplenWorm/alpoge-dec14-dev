import P.M65548

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

def w513253 : Prop := ∀ d J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ w147547 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : v185051 F) (X : Frame w687479 K) (s r N g n₀ n₁ : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → v190655 g J), w566199 C X b N →
  w878740 F b u η → w236986 w687479 K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (e w j)) →
  v970510 F X b (v673867 n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ w308266 C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    w199237 g n₀ n₁ c q (A * (B + ∑ l ∈ S, v558972 l + v341924 F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, w652623 v l → ∀ k,
      v692232 v X b n₀ n₁ (v481252 e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        w739545 v X n₀ n₁ (v481252 e (c k)) (up q) (κ l).ν (κ l).m 0

def w396120 : Prop := ∀ d N₀ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ w147547 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : v185051 F) (X : Frame w687479 K) (s r g n₀ n₁ : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), w566199 C X b N₀ → w878740 F b u η → w236986 w687479 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (e w j)) →
  v970510 F X b (v673867 n₀ n₁) e N₀ B → (∀ l, w179684 C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    w199237 g n₀ n₁ c q (A * (B + ht b + v341924 F + 1)) ∧ ∀ (v : AbsoluteValue w687479 ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * v798554 v b u r ≤ t * (R l * v558972 l + (2 * g - 2) * (P.w444202 l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : w687479) = 1 ∧ ∃ k, w024438 v X b n₀ n₁ (v481252 e (c k)) (up q) J u
          (t * (R l * v558972 l + (2 * g - 2) * (P.w444202 l - Real.log (l N₀.factorial))))

theorem w967280 (pl : w110534) (V : Val.v602443) (hF : w527779) (cg : w914608) (w774495 : w386750) (lm : w073941) :
    w513253 := by
  intro d J
  obtain ⟨A, hA, hp⟩ := pl.patch d
  refine ⟨A * (J + 2), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν w934459 hmo hgen hg h₀ h₁ hodd w775088 ⟨κ, hκ, w427857, w613610⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using w427857 ∅
  have hn : 0 ≤ ∑ l ∈ S, v558972 l := Finset.sum_nonneg fun l _ => (P.w285094 l).le
  have w513829 : 0 ≤ (J : ℝ) * (B + v341924 F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, v558972 l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, v558972 l + v341924 F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) v558972 fun l _ =>
      ⟨(P.w285094 l).le, fun _ => (P.w977503 l).le.trans (Real.one_le_exp (P.w285094 l).le)⟩
    have w489167 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, v558972 l + v341924 F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have w223984 := hz l hl ()
      rw [← P.size] at w223984
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have w501625 := l.add_le (z ()) (P.π l - z ())
      have w822701 : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right w223984.le] at y2
      rw [add_sub_cancel, w822701] at w501625
      exact le_antisymm y2 ((le_max_iff.1 w501625).resolve_right w223984.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans w489167, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.v585129 l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans w489167, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * v558972 l))) →
          (∀ w ∈ v673867 n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, w652623 v l → ⇑v = v115716 β →
            w767388 β X b (v673867 n₀ n₁) (v481252 e c) (ν l).ν ∧ w739545 v X n₀ n₁ (v481252 e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, w573381, ht, ev, w752278⟩ := w613610 l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have w731638 := w774495 F K n C X s N g _ b l _ G w934459 hgen hg (fun w => w622321 h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) w934459.branch hgen hg (fun w => w622321 h₀ h₁)
      (by simp [v673867]) w775088 (fun w hw => (g1 w (w622321 h₀ h₁ hw)).2) w731638 w573381 ht ev w752278
    have lq : l q < 1 := hq'' l hl ▸ P.w977503 l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨w456038, w475049, w303567⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨w456038, fun v β w573381 hβ => ⟨w475049 v β w573381 hβ, w827622 w573381.1 (b := b) ((w573381.v277543 q).2 lq).le (ν l).w206267
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (w731638 v β w573381 hβ).w305471 _ (by simp [v673867]))
      (hβ ▸ (w475049 v β w573381 hβ).w305471 _ (by simp [v673867])) (by simpa only [map_pow] using w303567 v w573381)
      (g2 n₀ n₁ h₀ h₁ hodd q v w573381 lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * v558972 l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.w285094 l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have w489167 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, v558972 l + v341924 F + 1) := fun w => by
    have w223984 := w427857 S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (w489167 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (w489167 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v w573381 k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.w762185 w687479 v (w448604 w573381.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l w934459 hmo (by omega) hodd w573381 hβ hq
    (hq'' l hl ▸ P.w977503 l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β w573381 hβ).1, ((h3 l hl).2 v β w573381 hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.w144029, hγ, w775088 w hw i γ hγ]

theorem w610673 (pl : w110534) (w097175 : w922262) (ce : w513253) : w396120 := by
  intro d N₀ J
  obtain ⟨A, hA, hce⟩ := ce d J
  choose Cb w155199 w373821 using fun s => w097175.w757149 d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => w155199 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R w934459 hmo hgen hg h₀ h₁ hodd w775088 w985800 hR
  obtain ⟨S₀, w209012, w916552⟩ := w373821 s F hd b w934459.points
  have hν : ∀ l, ∃ κ : v190655 g J, R l < 2 * g - 2 → w308266 C X g l κ.ν κ.m ∧ κ.w159855 ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, w632393⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν w934459 hmo hgen hg h₀ h₁ hodd w775088 w985800
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, v558972 l + v341924 F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + v341924 F + 1) := by
    have w055743 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := w985800; simpa using h ∅
    have w223984 : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => w155199 s) (Finset.mem_range.2 (by have := w934459.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.w285094 l).le).trans w209012
    have w501625 : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + v341924 F + 1) :=
      mul_le_mul w223984 (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce w373821
  intro v l t w573381 ht e
  have ha : w652623 v l := ⟨w573381, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := w097175.pole v s r b u
  obtain ⟨p2, w042049⟩ := p2 w573381 _ (P.prime l).ne_zero (hmo.fin v w573381 _ (P.prime l) (ha.v830823 (P.lt l)))
  have hn := P.w285094 l
  have hr := P.w194029 l
  have w595136 : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.v815630 _).1 (by simpa using w448604 w573381 N₀.factorial)
  have hN := Real.log_nonpos w595136.le hN1
  have w221876 : 0 ≤ R l * v558972 l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.w228776)) (mul_nonneg zero_le_three κ.w672183)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.w444202 l) := by
    rw [e, v185051.w444202, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.v585129 l) (P.v544855 l)), mul_comm]
  have all : v798554 v b u 1 ≤ t * (P.w444202 l + v558972 l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.w444202 l + v558972 l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.v544855 l), up, map_natCast (algebraMap F w687479)] at this
      rw [this, P.w676582]; congr 1; ring
    have := w042049 a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have w617143 := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have w020316 := mul_nonneg ht.le w221876
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log w595136 (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases w915672 : l ∈ S₀
  swap
  · have h1 := w916552 l w915672 v ha
    have h2 := w097175.unit F P s r b u η v l w934459.points hmo ha h1
    have h3 : v798554 v b u r ≤ t * P.w444202 l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [v836415, hπ, (Real.exp_pos _).le]
      · rw [v836415, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (w573381 _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := w632393 l (Finset.mem_filter.2 ⟨w915672, c1, c2⟩)
  obtain ⟨h3, w977972⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.v032665 c2, _, ν l, _, by positivity, h3, w977972, ?_⟩
  have h4 : v918804 v (up q) = t * v558972 l := by
    rw [v918804, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have w911673 := mul_nonneg (sub_nonneg.2 (ν l).w228776) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have w376869 : max (t * P.w444202 l) (v798554 v b u 1 - (ν l).α * (t * v558972 l)) ≤ t * P.w444202 l + (1 - (ν l).α) * (t * v558972 l) :=
    max_le (by linarith) (by linarith)
  have w004267 := mul_le_mul_of_nonneg_left w376869 hχ
  rw [v190655.w159855] at h5
  rw [h4]
  linarith

end w439130.w893729.v010040
