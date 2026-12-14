module

public import P.M74735
public import P.M25581

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

theorem v106699 {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have h₁ : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₂ : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₃ : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem w151611 {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun v _ => h v

theorem w289122 (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.w420401 P y.w219048) a ≤ |y.v463997| + dist (A.w420401 P y) a :=
  (dist_triangle _ _ _).trans (add_le_add_left ((w586893 P _ _).trans_eq (w979750 (L := A.M.Sub Unit) A.mass y)) _)

theorem w471876 {P : Nat.Primes} {lam η : ℝ} (S : w379801 (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |w225675 y - w225675 x| ≤ dist (A.w420401 P y) (S.v133105 x) := by
  rw [← (w194888 P y).2, ← (S.w839020 x).2]
  exact w324380 _ _

theorem w976932 (hA : w339979 d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q) (hm : ∀ v, |(z v).v463997| ≤ 2) :
    let h := (w220366 z R hf hz).v892529 (v385319 (Q, 1))
    |h.v463997| ≤ 2 * k ∧ IsRat d h.w219048 (k * R + 2 * k) (d.D h) := by
  intro h
  have off := w892685 (w220366 z R hf hz) (fun _ => rfl) hQ
  have e : (w220366 z R hf hz).v565840.v892529 (v385319 (Q, 1)) = h := w904492.v999155.w775319 _ off
  have mean : |h.v463997| ≤ 2 * k := by
    rw [← e, w904492.v999155.w818702 _ off.1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((w151611 hm).trans_eq (mul_comm _ _))
  have w492462 : (w220366 z R hf hz).w492462 = k * R := by simp [w904492.v999155.w492462, w220366, w480057]
  have range : w032032 h (k * R) := by
    have := (w438137.2 ((w220366 z R hf hz).w093978 off.1)).2
    rwa [e, w492462, Nat.cast_mul] at this
  exact ⟨mean, (IsRat.w219048 hA (v746865.w893040 _ hf _) range).mono (by linarith) le_rfl⟩

theorem w949222 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in v620471, √(v489123 s.v066965) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.v066965 s.lam * (√(v489123 s.v066965) / (16 * √n * √s.t)) ∧ s.v066965 ≤ 1 / √s.t := by
  filter_upwards [w889128, w484879, w861565 (768 * √n) (κ + 2), w580555] with s hw ⟨w₁, w₂⟩ hl ⟨ht, w326185, _⟩
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(v489123 s.v066965) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.w406919
  · calc s.v066965 = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr

structure v232698 (d : v622112 A) {s : Sc} (𝒮 : w889322 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : w131897 → ℤ
  Y : w131897 → ℤ
  w015129 : Loc X
  w442218 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  w211068 : IsRat d y₁ (s.t + 1) D₁
  w402857 : IsRat d y₂ (s.t + 1) D₂
  w135209 : w076961 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.w950745 j α) X
  lift₂ : w076961 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → w328301
  E₁ : ∀ p : w353565 C₀ s.J, w131897 → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : w353565 C₀ s.J, w131897 → ZMod ((p.1 : ℕ) ^ n)
  w405995 : ∀ p, w369767 (v908891 (E₁ p) (E₂ p))
  hat : ∀ p v, w648824 s (v642264 (E₁ p) (E₂ p) (v272779 k v)) (w205776 (g v) X) ∧ w648824 s (E₂ p) (w205776 (g v) Y)

abbrev v232698.x {s : Sc} {𝒮 : w889322 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : w353565 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := w501155 (𝒮 p).T j α (v642264 (U.E₁ p) (U.E₂ p) (v272779 k v)) (U.E₂ p)

variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem w759759 : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.w152852 (z v)) ∧ (∀ v, w904492.w327685 (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).v463997| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.v066965 s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      w953472 (ε₁ + ε₂ + s.w109547 1) fun p => ∀ v,
        dist (A.w420401 p.1 (z v)) ((𝒮 p).v133105 (U.x p v)) ≤ lo s.v066965 s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', w833458⟩ := w907836 hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [w833458, w889128, w194841 0] with s w833458 hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα w731726 w027689
  obtain ⟨z, R, fin, int, hR, mean, hD, w305471⟩ := w833458 _ _ _ _ U.w211068 U.w402857 w731726 w027689
  refine ⟨fun v => U.g v • z, R, fun v => fin.v481252 _, fun v => w438137.1
    ((w840213 (U.g v)).2 (w438137.2 int)), hR, fun v => by rwa [(w099116 _ _).2], ?_, ?_⟩
  · exact w151611 fun v => (d.w316874 (U.g v) fin).trans_le hD
  · refine ((U.w135209.v873474 U.lift₂).v873474 w305471).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [w484024]
    refine w012465 (𝒮 p) hj hα U.w015129 U.w442218 (fun E E' hE w745764 => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [w501155, w379801.w460046, w379801.w046540]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.v066965 s.lam := by linarith [hw.w406919]
    gcongr
    exacts [h₁ E hE, h₂ E' w745764]

theorem w973904 (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.v066965 s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (w225675 h * (∑ v, a v - w225675 h))) ∧
      w953472 (ε₁ + ε₂ + 3 * s.w109547 1) fun p => (∀ v, k * |a v - w225675 (U.x p v)| ≤ k * (lo s.v066965 s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.w420401 p.1 h) ((𝒮 p).v133105 (w512847 p.1 (v272779 k) (U.x p) Q)) ≤ k * (lo s.v066965 s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨c₁, w833458⟩ := w759759 (n := n) hA h₀
  obtain ⟨c₂, w774704⟩ := w822944 hA 2
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [w833458, w774704, w463521 (n := n) hA h₀ C₁, w889128, w687751 1 c₁, w687751 2 2, w580555, w194841 4]
    with s w833458 w774704 w418967 hw hc₁ w328581 ⟨_, _, w308795⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk w794563 hQ w463900 hα w731726 w027689
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w513829 : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.v066965 s.lam := by linarith [hw.w406919]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ w513829 two_ne_zero
  have w061976 : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ w513829 (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, w305471⟩ := w833458 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (w731726.trans w061976) (w027689.trans w061976)
  obtain ⟨w850081, w775088⟩ := w976932 hA hf hz hQ mean
  have w774704 := w774704 (w220366 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (w794563.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have w418967 := w418967 𝒮 z R Q hf hz hQ w794563 hR w463900 (hD.trans <|
    calc k * (lo s.v066965 s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.v066965 s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => w225675 (z v).w219048, w775088.mono ?_ (w774704.trans ?_),
    (w305471.v873474 w418967).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact w794563.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.v066965 s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.v066965 s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (v106699 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, w225675 (z v).w219048 - _)) + _ ≤ _
    linarith
  · have := (w471876 (𝒮 p) _ _).trans ((w289122 p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(w289122 p.1 _ _).trans (add_le_add w850081 (h₂ (U.x p))), w151611 h₁]

theorem w841226 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(v489123 s.v066965) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.v739766 * Real.log Q + s.lam ^ C') ∧
      w953472 (ε₁ + ε₂ + 3 * s.w109547 1) fun p => dist (A.w420401 p.1 w) ((𝒮 p).v133105
        ((𝒮 p).T.w950745 j (α - 1 / k) (v642264 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.w950745 j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.w109547 1 + 2 * s.v066965 * √(v489123 s.v066965) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', w539097⟩ := w973904 (n := n) hA h₀ C₁
  refine ⟨C', ?_⟩
  filter_upwards [w539097, w949222 hn κ, w889128, w861565 2 κ, w580555, w194841 4, w759494 h₀]
    with s w539097 ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, w308795⟩ hl w683593 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk w666504 hQ w463900 hα hα' hε w731726 w027689
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.v066965 s.lam := by linarith [hw.w406919]
  have one : 1 ≤ k * lo s.v066965 s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : w353565 C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (w666504.trans hκ).trans (w308795.trans (this.trans p.2.1))
  obtain ⟨h, a, w775088, good⟩ := w539097 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (w666504.trans hκ) hQ w463900
    ⟨by linarith, hα'⟩ w731726 w027689
  have hti : s.w109547 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * w170394 s.v066965 s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.v066965 s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, w170394, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (w775088.smul hA ((k : ℝ≥0) * w170394 s.v066965 s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.w109547 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (w147666 U.w135209 w683593) (w147666 U.lift₂ w683593)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.w284972 small w683593
    have hβ : k * (lo s.v066965 s.lam * (ε₁ + ε₂) + 6) ≤ lo s.v066965 s.lam * √(v489123 s.v066965) / (8 * √n * √s.t) :=
      calc _ = lo s.v066965 s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.v066965 s.lam * (√(v489123 s.v066965) / (16 * √n * √s.t)) +
            lo s.v066965 s.lam * (√(v489123 s.v066965) / (16 * √n * √s.t)) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := w682598 hw (by linarith) hj hk (hkp p) hα hα' (U.w405995 p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((w471876 (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.v739766]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [v746865.w817772]
    refine w781696 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.w405995 p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.v066965 s.lam * (12 * s.w109547 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.w406919
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr

end w357961.w080701.v645675
