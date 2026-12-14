module

public import P.M52609

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w402820

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795


theorem w912038 {w : w883580.w178017} {sc : w816080} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q')
    {s s' : ℕ → ℝ → ℝ≥0} (hs : s' = s) (J : w.w514595 sc q s) (J' : w.w514595 sc q' s') {W : w131897 → ZMod q'}
    (hW : w369767 W) : dist (J.tow223076.tow889322.Y fun o => ((W o).val : ZMod q)) (J'.tow223076.tow889322.Y W) ≤ 20 * sc.e := by
  subst hq
  subst hs
  have hX : (fun o => ((W o).val : ZMod q)) = W := funext fun o => ZMod.natCast_zmod_val (W o)
  rw [hX]
  show dist (J.Y W) (J'.Y W) ≤ 20 * sc.e
  refine J.w642359 w J' hW hW ?_
  have : (fun ω => w136914 W ω ≠ w136914 W ω) = fun _ => False := funext fun ω => by simp
  rw [this]
  have hτ := sc.w282656
  simp [v780494]
  positivity

theorem w982750 (P I : ℕ) (hP : 1 ≤ P) {e t w485201 : ℝ} (he : 0 ≤ e) (ht : 0 < t) (w270717 : 54 * e ≤ w485201) :
    (4 * e + 22 / t) * (P + I) + Real.sqrt P * (28 * e + 4 / t) + Real.sqrt I * (22 * e + 22 / t) ≤
      (2 * P + I) * (w485201 + 30 / t) := by
  set p := Real.sqrt (P : ℝ) with w218842
  set s := Real.sqrt (I : ℝ) with w039754
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hp2 : p ^ 2 = P := Real.sq_sqrt hP0
  have w344415 : s ^ 2 = I := Real.sq_sqrt hI0
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp1 : 1 ≤ p := by rw [w218842]; exact Real.one_le_sqrt.mpr hP1
  have hpP : p ≤ P := by nlinarith
  have w939158 : s ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp [w039754]
    · have : (1 : ℝ) ≤ I := by exact_mod_cast h
      have : 1 ≤ s := by rw [w039754]; exact Real.one_le_sqrt.mpr this
      nlinarith
  have w306733 : 22 * s ≤ 8 * I + 34 := by nlinarith [sq_nonneg (s - 11 / 8)]
  set u := 1 / t with hu
  have hu0 : 0 < u := by positivity
  have w209487 : 22 / t = 22 * u := by rw [hu]; ring
  have h4 : 4 / t = 4 * u := by rw [hu]; ring
  have w687945 : 30 / t = 30 * u := by rw [hu]; ring
  rw [w209487, h4, w687945]
  have w456038 : p * (28 * e + 4 * u) ≤ P * (28 * e + 4 * u) := mul_le_mul_of_nonneg_right hpP (by positivity)
  have w475049 : s * (22 * e) ≤ I * (22 * e) := mul_le_mul_of_nonneg_right w939158 (by positivity)
  have w303567 : (22 * s) * u ≤ (8 * I + 34) * u := mul_le_mul_of_nonneg_right w306733 hu0.le
  have w824431 : 34 * u ≤ 34 * P * u := by nlinarith
  have w353047 : (2 * P + I) * (54 * e) ≤ (2 * P + I) * w485201 := mul_le_mul_of_nonneg_left w270717 (by positivity)
  have w629055 : 0 ≤ e * P := by positivity
  have w839076 : 0 ≤ e * I := by positivity
  nlinarith

theorem w260055 {P I A C : ℝ} (hP : 0 ≤ P) (hI : 0 ≤ I) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Real.sqrt (P * A ^ 2 + I * C ^ 2) ≤ Real.sqrt P * A + Real.sqrt I * C := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hP
  have h2 := Real.sq_sqrt hI
  have h3 : 0 ≤ Real.sqrt P * A * (Real.sqrt I * C) := by positivity
  have : (Real.sqrt P * A + Real.sqrt I * C) ^ 2 =
      Real.sqrt P ^ 2 * A ^ 2 + Real.sqrt I ^ 2 * C ^ 2 + 2 * (Real.sqrt P * A * (Real.sqrt I * C)) := by ring
  rw [this, h1, h2]
  linarith

theorem w150867 {sc : w816080} (hT : w648824.w841544 sc) (he : sc.e ≤ (sc.T ^ 1)⁻¹) : 54 * sc.e ≤ w648824.v670591 sc 1 := by
  have w857782 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w857782
  have h4 : (2916 : ℝ) ≤ 10 ^ 4 := by norm_num
  have w238474 : (10 : ℝ) ^ 4 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have w648977 : (2916 : ℝ) ≤ sc.T := le_trans (le_trans h4 w238474) w857782
  have w902941 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w648977
  unfold w648824.v670591
  rw [pow_one] at he
  have hsq : (54 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) w735590.le]
    calc (54 : ℝ) ^ 2 = 2916 := by norm_num
      _ ≤ sc.T := w648977
  have h23 : Real.sqrt sc.T ≤ sc.T ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le w902941 (by norm_num)
  have hmul : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T = sc.T ^ (2 / 3 : ℝ) := by
    have := Real.rpow_add w735590 (-((1 / 3 : ℝ) ^ 1)) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpos : 0 < sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_pos_of_pos w735590 _
  have h1 : 54 * sc.e ≤ 54 * sc.T⁻¹ := by linarith
  have h2 : 54 * sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← div_eq_mul_inv, div_le_iff₀ w735590, hmul]; linarith
  linarith


theorem w547256 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y; cases y'; cases h; rfl

theorem w727374 {w : w883580.w178017} {Γ : Type} [Subsingleton Γ] {Z : w131897 → Γ} {y : w.A.M.F}
    (hf : v050344 Z y) (hm : y.v463997 = 0) : y = 0 := by
  have hinv : w610132 y := fun g => hf g (funext fun _ => Subsingleton.elim _ _)
  have hN : w521195 y := w518011 hm
  have h1 : w530770 y y ≤ 0 := hN y hinv
  rw [w206583] at h1
  have h2 : w225675 y = 0 := by nlinarith [w603083 y]
  exact w196176.mp h2

theorem w404514 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] [Fintype w776805] [IsEmpty Pl] (e : w561867 Pl w776805 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q) (hT : w648824.w841544 sc)
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (hk : 3 ≤ k) (wi : ℤ)
    (w167635 : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) (t : ℝ≥0) (ht : 1 ≤ t) (R : ℕ)
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R)
    {st st' : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i)))
    (w370980 : ∀ α, w.w514595 sc (Q α) (st α)) (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α))
    (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ) (he : 54 * sc.e ≤ w648824.v670591 sc 1) :
    w623087 (v663963 (e.ex a wi) (e.w142416 ha wi)
             (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
               v663963 (e.w381272 (ν v)) (e.w259327 (ν v)) (w889322.v361912 fun α => (w370980 α).tow223076.tow889322)))
        (w655110 e ha (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (w648824.v670591 sc 1 + 30 / t)) := by
  classical
  set w353905 : ∀ α, w889322 w (ZMod (Q α)) := fun α => (w370980 α).tow223076.tow889322 with w885505
  have w989790 : Fintype.card Pl = 0 := Fintype.card_eq_zero
  have hσ : Fintype.card σ = Fintype.card w776805 := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_sum]
  have w800729 : ∀ v : ℤ, ∀ X : Box Q, e.w381272 v X = X := by
    intro v X; funext α
    exact e.w034583 v X α (fun ⟨π, _⟩ => isEmptyElim π)
  have hz : (fun v => v663963 (e.w381272 (ν v)) (e.w259327 (ν v)) (w889322.v361912 w353905)) = fun _ => w889322.v361912 w353905 := by
    funext v
    apply w547256
    funext X
    show (w889322.v361912 w353905).Y (fun o => e.w381272 (ν v) (X o)) = (w889322.v361912 w353905).Y X
    simp only [w800729]
  rw [hz]
  intro X' hX'
  have w650617 : Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) = 0 := by simp
  rw [w650617, zero_add]
  rcases Nat.eq_zero_or_pos (Fintype.card w776805) with hI | hI
  ·
    have w732630 : Fintype.card σ = 0 := by rw [hσ, hI]
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp w732630
    have w922698 := w727374 (Z := X')
      ((v663963 (e.ex a wi) (e.w142416 ha wi) (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => w889322.v361912 w353905)).fix X' hX')
      ((v663963 (e.ex a wi) (e.w142416 ha wi) (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => w889322.v361912 w353905)).mean X' hX')
    have hz2 := w727374 (Z := X')
      ((w655110 e ha (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)).fix X' hX')
      ((w655110 e ha (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)).mean X' hX')
    rw [w922698, hz2, dist_self, w732630]; simp
  · have w532320 : 0 < k := by omega
    have w846707 : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
    have w733085 : (0 : ℝ) < t := by exact_mod_cast w846707
    have hG : 0 ≤ sc.G := le_trans (by linarith [sc.w487912]) sc.w935568
    have w380164 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R := by
      refine le_trans ?_ hR
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith
    have w041158 : w790130 (w889322.v361912 w353905) (R / t) (Fintype.card σ * sc.e) :=
      w084382.w929443           w370980 (⇑(Equiv.refl (Box Q))) (v477383.w546029 _) w846707 w380164
    have w575759 : w318935 ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
      refine ⟨?_, fun v => ?_⟩
      · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
      · have := w167635 v
        intro h
        apply this
        simp only at h
        linarith
    have hX : w369767 (fun o => e.ex a wi (X' o)) := w723595 (e.w142416 ha wi) X' hX'
    have h1 := w914079          hν w575759 w532320 w846707 (w889322.v361912 w353905) w041158 _ hX
    have h2 : dist ((w889322.v361912 w353905).Y fun o => e.ex a wi (X' o))
        ((w655110 e ha (fun α   => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)).Y X') ≤
        20 * sc.e * Real.sqrt   (Fintype.card w776805) := by
      rw [w661253 e w353905 _ hX, w296108 e ha _ _ X' hX']
      have w767853 : w369767 fun o => w794158 e a Q (X' o) :=
        w723595                 (v477383.w546029 (w376926 e a Q)) X' hX'
      have hU : w369767 fun o => v453658 e Q (e.ex a wi (X' o)) :=
        w723595                 (v477383.w546029 (w026424 e Q)) _ hX
      obtain ⟨w879423, w167078⟩ := w834876.mp w767853
      obtain ⟨hUc, -⟩ := w834876.mp hU
      set w196953 := w261431 e ha (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322) with w617340
      have hx : ∀ β, v050344 (fun o => w794158 e a Q (X' o) β)
          ((w945251 e w353905 β).Y fun o => v453658 e Q (e.ex a wi (X' o)) β) ∧
          ((w945251 e w353905 β).Y fun o => v453658 e Q (e.ex a wi (X' o)) β).v463997 = 0 := by
        rintro (π | i)
        · exact isEmptyElim π
        · refine ⟨((w945251 e w353905 (.inr i)).fix _ (hUc _)).mono fun ω ω' h => ?_, (w945251 e w353905 (.inr i)).mean _ (hUc _)⟩
          show v453658 e Q (e.ex a wi (X' ω)) (.inr i) = v453658 e Q (e.ex a wi (X' ω')) (.inr i)
          have h' : w794158 e a Q (X' ω) (.inr i) = w794158 e a Q (X' ω') (.inr i) := h
          rw [w634736, w634736, h']
      have hx' : ∀ β, v050344 (fun o => w794158 e a Q (X' o) β) ((w196953 β).Y fun o => w794158 e a Q (X' o) β) ∧
          ((w196953 β).Y fun o => w794158 e a Q (X' o) β).v463997 = 0 :=
        fun β => ⟨(w196953 β).fix _ (w879423 β), (w196953 β).mean _ (w879423 β)⟩
      obtain ⟨hd, -, -⟩ := w883580.w128442 w.A w167078 hx hx'
      have w220495 : ∀ β, dist ((w945251 e w353905 β).Y fun o => v453658 e Q (e.ex a wi (X' o)) β)
          ((w196953 β).Y fun o => w794158 e a Q (X' o) β) ^ 2 ≤ (20 * sc.e) ^ 2 := by
        rintro (π | i)
        · exact isEmptyElim π
        · have hq : Q (e (Sum.inr i)) = e.w342685 a Q (e (Sum.inr i)) := by
            simp [w561867.w342685]
          have hW : w369767 fun o => (w794158 e a Q (X' o) (.inr i) : ZMod (e.w342685 a Q (e (Sum.inr i)))) := w879423 (.inr i)
          have w110546 := w912038 hq (hst i) (w370980 (e (Sum.inr i))) (J' (e (Sum.inr i))) hW
          have w990265 : (fun o => v453658 e Q (e.ex a wi (X' o)) (.inr i)) =
              fun o => (((w794158 e a Q (X' o) (.inr i) : ZMod (e.w342685 a Q (e (Sum.inr i))))).val :
                ZMod (Q (e (Sum.inr i)))) := funext fun o => w634736 e Q a wi (X' o) i
          have h0 := dist_nonneg (x := (w945251 e w353905 (.inr i)).Y fun o => v453658 e Q (e.ex a wi (X' o)) (.inr i))
            (y := (w196953 (.inr i)).Y fun o => w794158 e a Q (X' o) (.inr i))
          have hle : dist ((w945251 e w353905 (.inr i)).Y fun o => v453658 e Q (e.ex a wi (X' o)) (.inr i))
              ((w196953 (.inr i)).Y fun o => w794158 e a Q (X' o) (.inr i)) ≤ 20 * sc.e := by
            show dist ((w370980 (e (Sum.inr i))).tow223076.tow889322.Y fun o => v453658 e Q (e.ex a wi (X' o)) (.inr i))
              ((J' (e (Sum.inr i))).tow223076.tow889322.Y fun o => w794158 e a Q (X' o) (.inr i)) ≤ 20 * sc.e
            rw [w990265]
            exact w110546
          exact pow_le_pow_left₀ h0 hle 2
      have hsum : dist ((w889322.v361912 (w945251 e w353905)).Y fun o => v453658 e Q (e.ex a wi (X' o)))
          ((w889322.v361912 w196953).Y fun o => w794158 e a Q (X' o)) ^ 2 ≤ Fintype.card w776805 * (20 * sc.e) ^ 2 := by
        calc _ = _ := hd
          _ ≤ ∑ _β : Pl ⊕ w776805, (20 * sc.e) ^ 2 := Finset.sum_le_sum fun β _ => w220495 β
          _ = _ := by simp [Fintype.card_sum]
      have hnn : 0 ≤ 20 * sc.e * Real.sqrt (Fintype.card w776805) := by
        have := sc.w126749; positivity
      rw [← Real.sqrt_sq dist_nonneg (x := _), show 20 * sc.e * Real.sqrt (Fintype.card w776805) =
        Real.sqrt (Fintype.card w776805 * (20 * sc.e) ^ 2) by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by have := sc.w126749; positivity)]; ring]
      exact Real.sqrt_le_sqrt hsum
    have hn1 : (1 : ℝ) ≤ Fintype.card w776805 := by exact_mod_cast hI
    have hsn : Real.sqrt (Fintype.card w776805) ≤ Fintype.card w776805 := by
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card w776805))
      have w860464 : 1 ≤ Real.sqrt (Fintype.card w776805) := Real.one_le_sqrt.mpr hn1
      nlinarith
    have he0 : 0 ≤ sc.e := sc.w126749.le
    calc dist _ _ ≤ dist ((w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => w889322.v361912 w353905).Y fun o => e.ex a wi (X' o))
            ((w889322.v361912 w353905).Y fun o => e.ex a wi (X' o)) +
          dist ((w889322.v361912 w353905).Y fun o => e.ex a wi (X' o))
            ((w655110 e ha (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)).Y X') :=
          dist_triangle _ _ _
      _ ≤ (2 * (Fintype.card σ * sc.e) + 22 / t) + 20 * sc.e * Real.sqrt (Fintype.card w776805) := add_le_add h1 h2
      _ ≤ Fintype.card σ * (w648824.v670591 sc 1 + 30 / t) := by
        rw [hσ]
        set n : ℝ := (Fintype.card w776805 : ℝ)
        have w456038 : 20 * sc.e * Real.sqrt n ≤ 20 * sc.e * n := mul_le_mul_of_nonneg_left hsn (by positivity)
        have w475049 : n * (54 * sc.e) ≤ n * w648824.v670591 sc 1 := mul_le_mul_of_nonneg_left he (by positivity)
        have w303567 : 22 / (t : ℝ) ≤ n * (30 / t) := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right w733085]; nlinarith
        nlinarith [mul_nonneg he0 (by positivity : (0 : ℝ) ≤ n)]


end w920300.w402820
