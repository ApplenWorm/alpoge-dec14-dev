import P.M54509

section

open scoped NNReal BigOperators

noncomputable section

namespace w439130.E.w175802
open w357961 w357961.w075803 w357961.w560388 w903466 w919496

theorem w456939 : w774279 := by
  intro A d U U' hU hU'
  have sup := d.v281426 hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (v746865.w842092 hU hU')
  have hi := d.nonpos _ (v746865.w067405 hU hU')
  unfold w332695
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem w469910 : w775530 := by
  intro hI A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨w354588, ha⟩ := hx
    refine ⟨w354588, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨w961203, w738747⟩ := ih hx.1
    obtain ⟨wz, w833574⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hI A d _ _ w961203 wz
    refine ⟨v746865.w842092 w961203 wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((w570545 y + w570545 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨w961203, w738747⟩ := ih hx.1
    obtain ⟨wz, w833574⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ w961203 wz
    refine ⟨v746865.w067405 w961203 wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((w570545 y + w570545 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem w377493 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)

private theorem w157085 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (w377493 P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (w377493 P))

theorem w603424 : w167885 := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (w157085 hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => w157085 hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg
              ((Real.log_pos one_lt_two).le.trans (w377493 P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))

theorem w601681 : w604465 := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => w157085 hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (w377493 P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)

private theorem w091668 {α : Type} {q : α → Prop} : ∀ {x : w689164 α}, x.v783589 q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => w091668 (x := x) h.1
  | .inf x _, h => w091668 (x := x) h.1

private theorem w921456 (w315479 : w167885) (hI : w774279) (hW : w352017) (A : v746865) (d : v622112 A)
    {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : w689164 α)
    (hx : x.v783589 (fun a => A.v968609 (f a) ∧ -D ≤ d.deg (f a))) (hN : (w570545 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        ((w570545 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → w193843 A P f x ≤ ((w570545 x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((w570545 (w689164.sup y z) : ℕ) : ℝ) = w570545 y + w570545 z := by
      change ((w570545 y + w570545 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (w570545 y : ℝ) + w570545 z ≤ N := en ▸ hN
    have w869238 : (0 : ℝ) ≤ w570545 y := Nat.cast_nonneg _
    have w761645 : (0 : ℝ) ≤ w570545 z := Nat.cast_nonneg _
    obtain ⟨w067672, w349350, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨w654880, w670538, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨w961203, w738747⟩ := hW A d α f D y hx.1
    obtain ⟨wz, w833574⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ w961203 wz
    unfold w332695 at hi
    have w393929 : ((w570545 y : ℝ) + w570545 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨w017481, w020163, ho⟩ := w315479 (fun P => A.w640768 P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (w927660.w249673 d w961203 wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.w640768 P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨w067672 ∪ w654880 ∪ w017481, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (w067672 ∪ w654880) w017481
      have c2 := Finset.card_union_le w067672 w654880
      have hc : ((w067672 ∪ w654880 ∪ w017481).card : ℝ) ≤ w067672.card + w654880.card + w017481.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have w694113 : A.w640768 P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change w193843 A P f y + w193843 A P f z + A.w640768 P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((w570545 (w689164.inf y z) : ℕ) : ℝ) = w570545 y + w570545 z := by
      change ((w570545 y + w570545 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (w570545 y : ℝ) + w570545 z ≤ N := en ▸ hN
    have w869238 : (0 : ℝ) ≤ w570545 y := Nat.cast_nonneg _
    have w761645 : (0 : ℝ) ≤ w570545 z := Nat.cast_nonneg _
    obtain ⟨w067672, w349350, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨w654880, w670538, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨w961203, w738747⟩ := hW A d α f D y hx.1
    obtain ⟨wz, w833574⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ w961203 wz
    unfold w332695 at hi
    have w393929 : ((w570545 y : ℝ) + w570545 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨w017481, w020163, ho⟩ := w315479 (fun P => A.w640768 P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (w927660.w249673 d w961203 wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.w640768 P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨w067672 ∪ w654880 ∪ w017481, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (w067672 ∪ w654880) w017481
      have c2 := Finset.card_union_le w067672 w654880
      have hc : ((w067672 ∪ w654880 ∪ w017481).card : ℝ) ≤ w067672.card + w654880.card + w017481.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have w694113 : A.w640768 P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change w193843 A P f y + w193843 A P f z + A.w640768 P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith

theorem w315081 : w481962 := by
  intro w315479 hI hW A d α f D η x hx hη
  obtain ⟨a, w354588, ha⟩ := w091668 hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ w354588]
  obtain ⟨B, hB, hP⟩ := w921456 w315479 hI hW A d f D η (w570545 x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ w570545 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (w570545 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end w439130.E.w175802
