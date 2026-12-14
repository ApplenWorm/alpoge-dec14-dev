module

public import P.M41889
public import P.M65327
public import P.M48366
public import P.M65276

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w961665

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795
open w920300.w402820

private theorem w225222 {w : w883580.w178017} {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {z : Fin k → w889322 w Γ} {z' : Fin k → w889322 w Γ'}
    {X : w131897 → Γ} {X' : w131897 → Γ'} (h : ∀ v, (z v).Y X = (z' v).Y X') :
    (w482450 hν pt t R z).Y X = (w482450 hν pt t R z').Y X' := by
  show w358466 hν pt t R z X = w358466 hν pt t R z' X'
  unfold w358466 w143472
  simp only [h]

private def w940255 (q : ℕ) : ZMod q ≃ (Unit → ZMod q) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := funext fun u => by cases u; rfl

private theorem w442271 {w : w883580.w178017} {sc : w816080} {q : ℕ} [NeZero q] {s : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q s)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : (t : ℝ) * sc.G + 2 ≤ R) : w790130 J.tow223076.tow889322 (R / t) sc.e := by
  have h := w920300.w502244.w084382.w929443 (σ := Unit) (Q := fun _ => q) (fun _ => J)
    (w940255 q) (w080701.w546029 (w940255 q)) ht (R := R) (by simpa using hR)
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, hu, ?_⟩
  have hY : (v663963 (w940255 q) (w080701.w546029 (w940255 q)) (w889322.v361912 fun _ : Unit => J.tow223076.tow889322)).Y X =
      J.tow223076.tow889322.Y X := by
    show w381257 Finset.univ _ = _
    simp [w381257, Finset.univ_unique, w360789]
    rfl
  simpa [hY] using hd

private theorem w829458 {w : w883580.w178017} {sc : w816080} {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    {s : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q s) : Nonempty (w.w514595 sc q' s) := by
  subst h
  exact ⟨J⟩

private theorem w458598 {σ Pl w776805 : Type} (e : w561867 Pl w776805 σ) (Q : σ → ℕ) (a : ℕ) (i : w776805) :
    e.w342685 a Q (e (Sum.inr i)) = Q (e (Sum.inr i)) := by
  simp [w561867.w342685]


private theorem w478103 {w : w883580.w178017} (x x' y : w.A.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using w933315 x y x' y

private def w646496 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
    (e : w561867 Pl w776805 σ) {w : w883580.w178017} {sc : w816080} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (w370980 : ∀ α, w.w514595 sc (Q α) (st α)) (v : ℤ) : ∀ β, w889322 w (w036615 e Q β)
  | .inl π => v663963 (e₂.w381272 v) (e₂.w259327 v) (w889322.v361912 fun α => (w370980 (inj e π α)).tow223076.tow889322)
  | .inr i => (w370980 (e (Sum.inr i))).tow223076.tow889322

private theorem w814035 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype w776805] [DecidableEq w776805] (e : w561867 Pl w776805 σ) {w : w883580.w178017} {sc : w816080} (Q : σ → ℕ)
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (w370980 : ∀ α, w.w514595 sc (Q α) (st α)) (v : ℤ) (X : w131897 → Box Q)
    (hX : w369767 X) :
    (v663963 (e.w381272 v) (e.w259327 v) (w889322.v361912 fun α => (w370980 α).tow223076.tow889322)).Y X =
      (w889322.v361912 (w646496 e Q w370980 v)).Y fun o => v453658 e Q (X o) := by
  show (w889322.v361912 fun α => (w370980 α).tow223076.tow889322).Y (fun o => e.w381272 v (X o)) = _
  rw [w661253 e _ _ (w723595 (e.w259327 v) X hX)]
  show w381257 Finset.univ _ = w381257 Finset.univ _
  congr 1
  funext β
  cases β with
  | inl π =>
    show (w889322.v361912 fun α => (w370980 (inj e π α)).tow223076.tow889322).Y _ =
      (w889322.v361912 fun α => (w370980 (inj e π α)).tow223076.tow889322).Y _
    congr 1
    funext o
    exact w635576 e Q v (X o) π
  | inr i =>
    show (w370980 (e (Sum.inr i))).tow223076.tow889322.Y _ = (w370980 (e (Sum.inr i))).tow223076.tow889322.Y _
    congr 1
    funext o
    exact w052175 e Q v (X o) i

theorem w281634 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805] (e : w561867 Pl w776805 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q), a ≤ 2 →
    w648824.w841544 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    (∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) → ∀ t : ℝ≥0, 1 ≤ t →
    ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R →
    ∀ {st st' : σ → ℕ → ℝ → ℝ≥0}, (∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i))) →
    ∀ (w370980 : ∀ α, w.w514595 sc (Q α) (st α)) (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α))
      (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ),
    (∀ π, w918137 w sc ν a wi t (st (e.up π)) (st (e.lo π)) (st' (e.up π)) (st' (e.lo π)) δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      w623087 (v663963 (e.ex a wi) (e.w142416 ha wi)
          (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            v663963 (e.w381272 (ν v)) (e.w259327 (ν v)) (w889322.v361912 fun α => (w370980 α).tow223076.tow889322)))
        (w655110 e ha (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (w648824.v670591 sc 1 + 30 / t)) := by
  obtain ⟨ch, hch⟩ := w920300.w502244.w561867.w792770 (σ := w006770)
  refine ⟨max ch 1, ?_⟩
  intro w sc σ Pl w776805 _ _ _ _ _ e Q _ a _ ha w158765 hT hσ k ν hν hk w602379 Hn w198784 wi hw0 hwH w167635 w691000 hQ t ht hΛ R hR
    st st' hst w370980 J' w757713 δ₀ w895930 he
  classical
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w251178 : sc.e ≤ (sc.T ^ 1)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (le_max_right _ _)))
  have w996803 := w150867 hT w251178
  rcases isEmpty_or_nonempty Pl with hPl | hPl
  · exact w404514 e ha hT hν hk wi w167635 t ht R hR hst w370980 J' w757713 δ₀ w996803
  have w681963 : sc.e ≤ (sc.T ^ ch)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (le_max_left _ _)))
  have w038255 : (1 : ℝ) ≤ t := ht
  have w846707 : (0 : ℝ) < t := by linarith
  have htp : 0 < t := by exact_mod_cast w846707
  have w232560 : sc.T ≤ sc.G := sc.w935568
  have w827815 : ((t : ℝ) * sc.G * sc.T) ^ ch ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_right₀ ?_ (le_max_left ch 1)) hΛ
    have h1 : (1 : ℝ) ≤ (t : ℝ) * sc.G := by nlinarith
    nlinarith
  have w022898 : 0 ≤ sc.e := sc.w126749.le
  have w220706 : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card w776805 := by
    rw [← Fintype.card_congr e]
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  have w104130 : Fintype.card (Pl ⊕ w776805) = Fintype.card Pl + Fintype.card w776805 := Fintype.card_sum
  have hP1 : 1 ≤ Fintype.card Pl := Fintype.card_pos
  set P := Fintype.card Pl with w799076
  set I := Fintype.card w776805 with w414730
  set n := P + I with w955801
  have hn : 0 < n := by omega
  set R' := R / n with w670018
  have hnR : n * R' ≤ R := Nat.mul_div_le R n
  have hxpos : (0 : ℝ) ≤ (t : ℝ) * (2 * sc.G + 1) + 4 := by nlinarith
  have w832366 : (t : ℝ) * (2 * sc.G + 1) + 3 < R' := by
    have h1 : R < R / n * n + n := Nat.lt_div_mul_add hn
    have w860464 : (R : ℝ) < ((R' : ℝ) + 1) * n := by
      have : (R : ℝ) < ((R / n * n + n : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [w670018, add_mul] using this
    have h2 : (n : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R := by
      have w203449 : (n : ℝ) ≤ Fintype.card σ := by
        rw [w220706]; push_cast; simp only [w955801]; push_cast; linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
      exact le_trans (mul_le_mul_of_nonneg_right w203449 hxpos) hR
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  intro X' hX'
  set w198598 : w131897 → Box Q := fun o => e.ex a wi (X' o) with w587597
  have hXe : w369767 w198598 := w723595 (e.w142416 ha wi) X' hX'
  set Z : w131897 → ∀ β, w036615 e Q β := fun o => v453658 e Q (w198598 o) with w508491
  have w512847 : w369767 Z := w723595 (w080701.w546029 (w026424 e Q)) w198598 hXe
  set W : w131897 → ∀ β, w753355 e a Q β := fun o => w794158 e a Q (X' o) with w591657
  have hW : w369767 W := w723595 (w080701.w546029 (w376926 e a Q)) X' hX'
  have w527015 := w834876.mp (show w369767 fun ω β => (fun β ω => W ω β) β ω from hW)
  have w336062 := w834876.mp (show w369767 fun ω β => (fun β ω => Z ω β) β ω from w512847)
  have w575759 : w318935 ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨?_, fun v => ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
    · intro h
      apply w167635 v
      simp only at h
      linarith
  have w532320 : 0 < k := by omega
  have w009678 : (Fintype.card w006770 : ℝ) = 2 := by simp [w006770]
  have w041158 : ∀ v β, w790130 (w646496 e Q w370980 (ν v) β) (R' / t) (2 * sc.e) := by
    intro v β
    cases β with
    | inl π =>
      have h := w920300.w502244.w084382.w929443 (σ := w006770) (Q := w340002 e Q π) (fun α => w370980 (inj e π α))
        (e₂.w381272 (ν v)) (e₂.w259327 (ν v)) htp (R := R') (by rw [w009678]; nlinarith)
      rw [w009678] at h
      exact h
    | inr i =>
      intro X hX
      obtain ⟨u, hu, hd⟩ := w442271 (w370980 (e (Sum.inr i))) htp (R := R') (by nlinarith) X hX
      exact ⟨u, hu, hd.trans (by linarith)⟩
  have hpi := w253849 hν w575759 w532320 htp (R := R) (R' := R') (by rw [w104130]; exact hnR)
    (fun v => w646496 e Q w370980 (ν v)) w041158 Z w512847
  set x : ∀ β, w.A.M.F := fun β =>
    (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => w646496 e Q w370980 (ν v) β).Y fun o => Z o β with w099048
  set w987221 : ∀ α, w889322 w (ZMod (e.w342685 a Q α)) := fun α => (J' α).tow223076.tow889322 with w886693
  set w895593 : ∀ π, w889322 w (ZMod (Q (e.lo π))) := fun π => (w757713 π).tow223076.tow889322 with w602372
  set x' : ∀ β, w.A.M.F := fun β => (w261431 e ha w987221 w895593 β).Y fun o => W o β with w634853
  have hZW : ∀ β, ∀ o o', W o β = W o' β → Z o β = Z o' β := by
    intro β o o' h
    cases β with
    | inl π =>
      show v453658 e Q (e.ex a wi (X' o)) (.inl π) = v453658 e Q (e.ex a wi (X' o')) (.inl π)
      rw [w749388, w749388]
      exact congrArg _ h
    | inr i =>
      show v453658 e Q (e.ex a wi (X' o)) (.inr i) = v453658 e Q (e.ex a wi (X' o')) (.inr i)
      rw [w634736, w634736]
      exact congrArg _ (congrArg ZMod.val h)
  have hx : ∀ β, v050344 (fun o => W o β) (x β) ∧ (x β).v463997 = 0 := fun β =>
    ⟨((w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => w646496 e Q w370980 (ν v) β).fix _ (w336062.1 β)).mono
      (hZW β), (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => w646496 e Q w370980 (ν v) β).mean _ (w336062.1 β)⟩
  have hx' : ∀ β, v050344 (fun o => W o β) (x' β) ∧ (x' β).v463997 = 0 := fun β =>
    ⟨(w261431 e ha w987221 w895593 β).fix _ (w527015.1 β), (w261431 e ha w987221 w895593 β).mean _ (w527015.1 β)⟩
  have w751357 := w128442 w.A w527015.2 hx hx'
  set w740643 : ℝ := δ₀ + o₁ sc + 30 / t + (28 * sc.e + 4 / t) with w948971
  set C : ℝ := 22 * sc.e + 22 / t with w517777
  set R'' : ℕ := max R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊ with w694004
  have hR'' : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R'' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have w829438 : ∀ π, dist (x (.inl π)) (x' (.inl π)) ≤ w740643 := by
    intro π
    have hq : e.w342685 a Q (e.up π) = e₂.w342685 a (w340002 e Q π) (e₂.up ()) := w897329 e Q a π (.inl ((), 0))
    obtain ⟨w165267⟩ := w829458 hq (J' (e.up π))
    have hH := hch e₂ (Q := w340002 e Q π) (w305608 e ha π) w158765 hν hk w602379 w198784 wi hw0 hwH w167635 w691000 (hQ π) t ht w827815
      R'' hR'' (fun α => w370980 (inj e π α)) w165267 (w757713 π) δ₀ (w895930 π) w681963
    have w138897 : w369767 fun o => W o (.inl π) := w527015.1 (.inl π)
    have w694249 : w369767 fun o => Z o (.inl π) := w336062.1 (.inl π)
    have d1 := w046047 hν w575759 w532320 htp (le_max_left R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊)
      (fun v => w646496 e Q w370980 (ν v) (.inl π)) (fun v => w041158 v (.inl π)) _ w694249
    have d2 := hH _ w138897
    have hex : (fun o => e₂.ex a wi (W o (.inl π) : Box (e₂.w342685 a (w340002 e Q π)))) = fun o => Z o (.inl π) := by
      funext o
      exact (w749388 e Q a wi (X' o) π).symm
    have w840836 : w369767 fun o => (W o (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) (.inl ((), 0)) :=
      (w834876.mp (show w369767 fun ω α => (fun α ω => (W ω (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) α) α ω
        from w138897)).1 _
    have d3 := w912038 hq rfl (J' (e.up π)) w165267 w840836
    have w484735 : dist ((add (v663963 (e₂.v815809 a) (e₂.w569893 (w305608 e ha π)) w165267.tow223076.tow889322)
        (v663963 (e₂.w919783 a) (e₂.w974005 (w305608 e ha π)) (w757713 π).tow223076.tow889322)).Y
          fun o => W o (.inl π)) (x' (.inl π)) ≤ 20 * sc.e := by
      refine (w478103 _ _ _).trans ?_
      rw [dist_comm]
      exact d3
    have w376859 : dist ((w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => w646496 e Q w370980 (ν v) (.inl π)).Y
        fun o => Z o (.inl π)) ((add (v663963 (e₂.v815809 a) (e₂.w569893 (w305608 e ha π)) w165267.tow223076.tow889322)
        (v663963 (e₂.w919783 a) (e₂.w974005 (w305608 e ha π)) (w757713 π).tow223076.tow889322)).Y
          fun o => W o (.inl π)) ≤ δ₀ + o₁ sc + 30 / t := by
      rw [← hex]
      exact d2
    calc dist (x (.inl π)) (x' (.inl π)) ≤ _ := dist_triangle4 _ _ _ _
      _ ≤ (4 * (2 * sc.e) + 4 / t) + (δ₀ + o₁ sc + 30 / t) + 20 * sc.e := add_le_add (add_le_add d1 w376859) w484735
      _ = w740643 := by rw [w948971]; ring
  have w847125 : ∀ i, dist (x (.inr i)) (x' (.inr i)) ≤ C := by
    intro i
    have w222497 : w369767 fun o => Z o (.inr i) := w336062.1 (.inr i)
    have w603770 : w369767 fun o => W o (.inr i) := w527015.1 (.inr i)
    have d1 := w914079 hν w575759 w532320 htp ((w370980 (e (Sum.inr i))).tow223076.tow889322)
      (w442271 (w370980 (e (Sum.inr i))) htp (R := R') (by nlinarith)) _ w222497
    have w820764 : (fun o => Z o (.inr i)) = fun o =>
        (((W o (.inr i) : ZMod (e.w342685 a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
      funext o
      exact w634736 e Q a wi (X' o) i
    have d2 := w912038 (w458598 e Q a i).symm (hst i) (w370980 (e (Sum.inr i))) (J' (e (Sum.inr i))) w603770
    rw [← w820764] at d2
    calc dist (x (.inr i)) (x' (.inr i)) ≤ _ := dist_triangle _ _ _
      _ ≤ (2 * sc.e + 22 / t) + 20 * sc.e := add_le_add d1 d2
      _ = C := by rw [w517777]; ring
  have hsum : ∑ β, dist (x β) (x' β) ^ 2 ≤ P * w740643 ^ 2 + I * C ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ π, dist (x (.inl π)) (x' (.inl π)) ^ 2 ≤ ∑ w423293 : Pl, w740643 ^ 2 :=
      Finset.sum_le_sum fun π _ => pow_le_pow_left₀ dist_nonneg (w829438 π) 2
    have h2 : ∑ i, dist (x (.inr i)) (x' (.inr i)) ^ 2 ≤ ∑ _i : w776805, C ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (w847125 i) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    linarith
  obtain ⟨w837908⟩ := hPl
  have w671926 : 0 ≤ w740643 := dist_nonneg.trans (w829438 w837908)
  have w819175 : 0 ≤ C := by rw [w517777]; positivity
  have w031928 : dist (w381257 Finset.univ x) (w381257 Finset.univ x') ≤ Real.sqrt P * w740643 + Real.sqrt I * C := by
    rw [← Real.sqrt_sq dist_nonneg, w751357.1]
    exact (Real.sqrt_le_sqrt hsum).trans (w260055 (by positivity) (by positivity) w671926 w819175)
  have hnum := w982750 P I hP1 w022898 w846707 w996803
  have hL : (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        v663963 (e.w381272 (ν v)) (e.w259327 (ν v)) (w889322.v361912 fun α => (w370980 α).tow223076.tow889322)).Y w198598 =
      (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => w889322.v361912 (w646496 e Q w370980 (ν v))).Y Z :=
    w225222 hν _ t R fun v => w814035 e Q w370980 (ν v) w198598 hXe
  have w897961 := w296108 e ha w987221 w895593 X' hX'
  have hmid : dist ((w889322.v361912 fun β => w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => w646496 e Q w370980 (ν v) β).Y Z)
      ((w889322.v361912 (w261431 e ha w987221 w895593)).Y W) ≤ Real.sqrt P * w740643 + Real.sqrt I * C := w031928
  have hcast : (Fintype.card σ : ℝ) = 2 * P + I := by rw [w220706]; push_cast; ring
  have w690522 : (Fintype.card (Pl ⊕ w776805) : ℝ) = P + I := by rw [w104130, w955801]; push_cast; ring
  have w785134 : dist ((w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => w889322.v361912 (w646496 e Q w370980 (ν v))).Y Z)
      ((w889322.v361912 fun β => w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => w646496 e Q w370980 (ν v) β).Y Z) ≤
      (4 * sc.e + 22 / t) * (P + I) := by
    have h := hpi
    rw [w690522] at h
    have : (2 * (2 * sc.e) + 22 / (t : ℝ)) * (P + I) = (4 * sc.e + 22 / t) * (P + I) := by ring
    rw [← this]
    exact h
  show dist ((w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        v663963 (e.w381272 (ν v)) (e.w259327 (ν v)) (w889322.v361912 fun α => (w370980 α).tow223076.tow889322)).Y w198598)
      ((w655110 e ha w987221 w895593).Y X') ≤ _
  rw [hL, w897961, hcast]
  have hsplit : Real.sqrt P * w740643 = Real.sqrt P * (δ₀ + o₁ sc + 30 / t) + Real.sqrt P * (28 * sc.e + 4 / t) := by
    rw [w948971]; ring
  have w631905 := dist_triangle ((w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => w889322.v361912 (w646496 e Q w370980 (ν v))).Y Z)
    ((w889322.v361912 fun β => w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => w646496 e Q w370980 (ν v) β).Y Z)
    ((w889322.v361912 (w261431 e ha w987221 w895593)).Y W)
  rw [w517777] at hmid
  linarith

end w920300.w502244.w961665
