module
public import P.M97727
public import P.M98793
public import P.M63948

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Height Module

def w130347 (g n : ℕ) : ℕ := 2 * (g + 1) * ((n + 1) * g + 1) - 1

def w205819 (g n : ℕ) : ℕ := 2 * ((n + 1) * g + 1) - 1

def w225381 (M₁ : ℕ → ℕ → ℕ) (M₂ w461580 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g (w130347 g n) * M₂ g * w461580 g

def w098160 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  2 * (C₈ g (w205819 g n) M d + g * C₁ g (w130347 g n) M d)

def w911269 (M₁ : ℕ → ℕ → ℕ) (M₂ w461580 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then w225381 M₁ M₂ w461580 2 n
  else w225381 M₁ M₂ w461580 g n

def w919372 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  if g = 0 then 0 else if g = 1 then w098160 C₁ C₈ 2 n M d
  else w098160 C₁ C₈ g n M d

private lemma w098549 (g n : ℕ) :
    ((w130347 g n : ℕ) : ℝ) + 1 = 2 * (g + 1) * ((n + 1) * g + 1) := by
  unfold w130347
  have h : 1 ≤ 2 * (g + 1) * ((n + 1) * g + 1) := (by positivity : 0 < 2 * (g + 1) * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma w819328 (g n : ℕ) :
    ((w205819 g n : ℕ) : ℝ) + 1 = 2 * ((n + 1) * g + 1) := by
  unfold w205819
  have h : 1 ≤ 2 * ((n + 1) * g + 1) := (by positivity : 0 < 2 * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem w919129 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ w461580 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : w770433 M₁ C₁) (h₂ : w576229 M₂)
    (h₈ : w817843 w461580 C₈) (g : ℕ) (hg2 : 2 ≤ g) (n : ℕ) :
    0 < w225381 M₁ M₂ w461580 g n ∧ ∀ M : ℕ, 0 < M → w225381 M₁ M₂ w461580 g n ∣ M →
      ∀ d : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
        finrank ℚ L = d → w046480 i (w667951 M τ) y →
          2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
            w098160 C₁ C₈ g n M d := by
  obtain ⟨hM₁, w169087⟩ := h₁ g hg2 (w130347 g n)
  obtain ⟨hM₂, halg⟩ := h₂ g hg2
  obtain ⟨w214118, w114966⟩ := h₈ g hg2
  refine ⟨by unfold w225381; positivity, fun M w931902 hM d τ hτ L _ _ i y hd hy => ?_⟩
  unfold w225381 at hM
  have d₁ : M₁ g (w130347 g n) ∣ M := Dvd.dvd.trans ⟨M₂ g * w461580 g, by ring⟩ hM
  have d₂ : M₂ g ∣ M := Dvd.dvd.trans ⟨M₁ g (w130347 g n) * w461580 g, by ring⟩ hM
  have w978003 : w461580 g ∣ M := Dvd.dvd.trans ⟨M₁ g (w130347 g n) * M₂ g, by ring⟩ hM
  set q : ℝ := ((n : ℝ) + 1) * g + 1 with hq
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w094685 : 1 ≤ q := by rw [hq]; nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / ((n : ℝ) + 1) with w262948
  set η : ℝ := 1 / q with w978582
  have hε : 0 < ε := by positivity
  have w604525 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by
    rw [w978582, w262948, hq]
    apply le_of_eq
    field_simp
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M w931902 d₂ τ hτ L i y hy
  have hy' : w046480 i' (w667951 M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := w169087 M w931902 d₁ τ hτ L L' i' y w hy' hw
  have a₈ := w114966 M w931902 w978003 (w205819 g n) τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have e₁ : 1 / ((w130347 g n : ℕ) + 1 : ℝ) = η / (2 * (g + 1)) := by
    rw [w098549, w978582, hq]
    field_simp
  have e₈ : 1 / ((w205819 g n : ℕ) + 1 : ℝ) = η / 2 := by
    rw [w819328, w978582, hq]
    field_simp
  rw [e₁] at a₁
  rw [e₈] at a₈
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set K : ℝ := (C₈ g (w205819 g n) M d : ℝ) + g * (C₁ g (w130347 g n) M d : ℝ)
    with hK
  have w137697 : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + K := by
    have h0 := logHeight_nonneg y
    nlinarith
  have key := w675102 (w441119 L) hg hε w604525 hη w137697
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [abs_of_nonneg hK0] at key
  have : (w098160 C₁ C₈ g n M d : ℝ) = 2 * K := by
    rw [hK]
    unfold w098160
    push_cast
    ring
  rw [this]
  exact key

theorem w122694 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ w461580 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : w770433 M₁ C₁) (h₂ : w576229 M₂)
    (h₈ : w817843 w461580 C₈) (hd : w074458) :
    w316655 (w911269 M₁ M₂ w461580) (w919372 C₁ C₈) := by
  intro g n
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨by simp [w911269], fun M _ _ d τ _ L _ _ i y _ _ => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := w441119 L
      simp only [w919372, ↓reduceIte]
      push_cast
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    · obtain ⟨hpos, h2⟩ := w919129 h₁ h₂ h₈ 2 le_rfl n
      simp only [w911269, w919372, one_ne_zero, ↓reduceIte]
      refine ⟨hpos, fun M hM hdvd d τ hτ L _ _ i y w795580 hy => ?_⟩
      have hD := w441119 L
      have w819175 : (0 : ℝ) ≤ (w098160 C₁ C₈ 2 n M d : ℝ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        push_cast
        nlinarith
      obtain ⟨hs, w728137⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : w935068 2 M → L :=
        (fun q : w935068 1 M × w935068 1 M => y q.1 * y q.2) ∘
          w773495 M with hY
      have hY' : w046480 i (w667951 M (w404292 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [w728137 c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := h2 M hM hdvd d (w404292 τ) hs L i Y w795580 hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have hε0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      push_cast at hb ⊢
      nlinarith
  · have hg0 : g ≠ 0 := by omega
    have hg1 : g ≠ 1 := by omega
    simp only [w911269,     w919372, hg0, hg1, ↓reduceIte]
    exact w919129           h₁ h₂ h₈ g hg n

private lemma w460674 : Primrec₂ w130347 := by
  have : Primrec fun p : ℕ × ℕ => 2 * (p.1 + 1) * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma w374517 : Primrec₂ w205819 := by
  have : Primrec fun p : ℕ × ℕ => 2 * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma w257365 {M₁ : ℕ → ℕ → ℕ} {M₂ w461580 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable w461580) : Computable₂ (w225381 M₁ M₂ w461580) := by
  have a : Computable fun p : ℕ × ℕ => M₁ p.1 (w130347 p.1 p.2) :=
    h₁.comp Computable.fst (w460674.to_comp)
  have b : Computable fun p : ℕ × ℕ => M₂ p.1 := h₂.comp Computable.fst
  have c : Computable fun p : ℕ × ℕ => w461580 p.1 := h₈.comp Computable.fst
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp a b) c).of_eq fun p => rfl

private lemma w129086 (k : ℕ) : Computable fun p : ℕ × ℕ => decide (p.1 = k) :=
  (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const k)).to_comp

theorem w469977 {M₁ : ℕ → ℕ → ℕ} {M₂ w461580 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable w461580) : Computable₂ (w911269 M₁ M₂ w461580) := by
  have L := w257365 h₁ h₂ h₈
  have L2 : Computable fun p : ℕ × ℕ => w225381 M₁ M₂ w461580 2 p.2 :=
    L.comp (Computable.const 2) Computable.snd
  have e := Computable.cond (w129086 0) (Computable.const 1)
    (Computable.cond (w129086 1) L2 L)
  refine e.of_eq fun p => ?_
  unfold w911269
  by_cases h0 : p.1 = 0 <;> by_cases h1 : p.1 = 1 <;> simp_all

theorem w457584 {C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₈ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => w919372 C₁ C₈ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have two : ∀ {g : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable g →
      Computable fun x : ℕ × ℕ × ℕ × ℕ => w098160 C₁ C₈ (g x) x.2.1 x.2.2.1 x.2.2.2 := by
    intro g hg
    have n := (Computable.fst.comp Computable.snd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1)
    have M := (Computable.fst.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1)
    have d := (Computable.snd.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2)
    have w548869 : Computable fun x : ℕ × ℕ × ℕ × ℕ => w205819 (g x) x.2.1 :=
      w374517.to_comp.comp hg n
    have i₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => w130347 (g x) x.2.1 :=
      w460674.to_comp.comp hg n
    have w509120 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ (g x) (w205819 (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₈.comp (hg.pair (w548869.pair (M.pair d)))
    have c₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ (g x) (w130347 (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₁.comp (hg.pair (i₁.pair (M.pair d)))
    exact (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp w509120 (Primrec.nat_mul.to_comp.comp hg c₁))).of_eq fun x => rfl
  have w586492 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 0) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 0)).to_comp
  have g1 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 1) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 1)).to_comp
  have e := Computable.cond w586492 (Computable.const 0)
    (Computable.cond g1 (two (Computable.const 2)) (two Computable.fst))
  refine e.of_eq fun x => ?_
  unfold w919372
  by_cases h0 : x.1 = 0 <;> by_cases h1 : x.1 = 1 <;> simp_all

theorem w105247 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ w461580 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (w930309 : Computable₂ M₁)
    (w256463 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (w606080 : Computable M₂) (w454194 : Computable w461580)
    (w684177 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₁ : w770433 M₁ C₁) (h₂ : w576229 M₂) (h₈ : w817843 w461580 C₈)
    (hd : w074458) : w008643 :=
  ⟨_, _, w469977 w930309 w606080 w454194, w457584 w256463 w684177,
    w122694 h₁ h₂ h₈ hd⟩

end w439130.w611278
