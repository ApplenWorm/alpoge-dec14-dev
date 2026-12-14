import P.M88207
import P.M90978
import P.M56335
import P.M83746
import P.M88644

noncomputable section

namespace w439130.w705092.w374723
open w351061 MvPolynomial NumberField Height Module w439130.V w439130.V.w618655 w439130.w056610.w637777
open w439130.v875870.w604267.w713173 (w635253 v815322)

variable {d : ℕ}

private def w185648 (a : Fin (d + 2)) : MvPolynomial (Fin (d + 1)) ℤ := Fin.cases 0 X a

variable (d) in
private def v064836 : MvPolynomial (Fin (d + 1)) ℤ := ∏ p ∈ Finset.univ.offDiag, (w185648 p.1 - w185648 p.2)

private theorem w909005 :
    (v064836 d).IsHomogeneous (∑ _ ∈ (Finset.univ : Finset (Fin (d + 2))).offDiag, 1) :=
  have h : ∀ a : Fin (d + 2), (w185648 a).IsHomogeneous 1 :=
    Fin.cases (isHomogeneous_zero _ _ _) fun b => isHomogeneous_X _ b
  IsHomogeneous.prod _ _ _ fun p _ => (h p.1).sub (h p.2)

private theorem w234975 {F : Type} [CommRing F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) :
    aeval (y ∘ Fin.succ) (v064836 d) = ∏ p ∈ Finset.univ.offDiag, (y p.1 - y p.2) := by
  have h : ∀ a, aeval (y ∘ Fin.succ) (w185648 a) = y a := Fin.cases (by simp [w185648, h₀]) fun b => by simp [w185648]
  simp [v064836, h]

private theorem w909726 : v992012 ((d + 2) * (d + 2) * 2) (v064836 d) := by
  have h : ∀ a : Fin (d + 2), v992012 1 (w185648 a) :=
    Fin.cases (w951798 _ Unit 1 1 0 0).2.1 (w951798 _ Unit 1 1 0 0).2.2.1
  refine w586498 ?_ ((w951798 _ _ 2 2 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun p _ => ?_).2
  · simp [Finset.offDiag_card]
  · rw [sub_eq_add_neg]
    exact (w951798 _ Unit 1 1 _ _).2.2.2.2.2.1 (h _) ((w951798 _ Unit 1 1 _ 0).2.2.2.2.1 (h _))

private theorem w704789 (X : w931289 d) : aeval (X.y ∘ Fin.succ) (v064836 d) ≠ 0 := by
  rw [w234975 X.zero]
  exact Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (X.injective.ne (Finset.mem_offDiag.1 hp).2.2)

private theorem w179784 (X : w931289 d) (O : ValuationSubring X.K) (hO : ∀ q : ℚ, (q : X.K) ∈ O) (c : X.K)
    (hx : ∀ i : Fin (d + 1), X.y i.succ / c ∈ O)
    (h : O.valuation (aeval (fun i : Fin (d + 1) => X.y i.succ / c) (v064836 d)) = 1) : X.w767388 O := by
  have mem : ∀ a, X.y a / c ∈ O := Fin.cases (by simp [X.zero]) hx
  rw [show (fun i : Fin (d + 1) => X.y i.succ / c) = (fun a => X.y a / c) ∘ Fin.succ from rfl,
    w234975 (by simp [X.zero]), map_prod, Finset.prod_eq_one_iff_of_le_one' fun p _ =>
      (O.valuation_le_one_iff _).2 (O.toSubring.sub_mem (mem _) (mem _))] at h
  have hc : O.valuation c = 1 := by simpa [X.zero, X.one] using h (1, 0) (by simp)
  refine ⟨⟨hO, fun a => ?_⟩, fun a b hab => ?_⟩
  · have := (O.valuation_le_one_iff _).2 (mem a)
    rwa [map_div₀, hc, div_one, O.valuation_le_one_iff] at this
  · simpa [← sub_div, hc] using h (a, b) (by simpa using hab)

private theorem w533962 {F : Type} [Field F] [NumberField F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) (h₁ : y 1 = 1)
    (w : FinitePlace F) (b : Fin (d + 1)) (e : ℕ) (h : w (aeval (y ∘ Fin.succ) (v064836 d)) < w (y b.succ) ^ e) :
    w ∈ w079489 y := by
  by_contra hw
  simp only [w079489, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hw
  have one : ∀ i j, i ≠ j → w (y i - y j) = 1 := fun i j hij => le_antisymm
    (by simpa [h₀, h₁] using hw 1 0 i j one_ne_zero) (by simpa [h₀, h₁] using hw i j 1 0 hij)
  have hb : w (y b.succ) = 1 := by simpa [h₀] using one b.succ 0 (Fin.succ_ne_zero b)
  rw [w234975 h₀, map_prod, Finset.prod_eq_one fun p hp => one _ _ (Finset.mem_offDiag.1 hp).2.2, hb] at h
  simp at h

private theorem v537254 (count : w874488.w919304) (w903181 : v746865.w920195) {G : ℕ → ℕ} (hG : w767388 G)
    (w727006 : v074912.v602443 G) (small : w721346 G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (w342749 : w534333.w487073 e err)
    {g : ℕ} (X : w931289 d) (hy : X.w889322 g X.y) : ∃ m : ℕ, 0 < m ∧ ∀ (F : Type) [Field F] [NumberField F]
      (y : Fin (d + 2) → F), Function.Injective y → w440010 X.y y →
      w536890 (e (G^[5] g) (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        w563039 (w079489 y) / finrank ℚ F + err (G^[5] g) m (finrank ℚ F) (Real.log |(discr F : ℝ)|) / m := by
  classical
  obtain ⟨m, j, f, hm, w242643, hgm, hf, hsize, w365541⟩ := small g d X hy
  refine ⟨m, hm, fun F _ _ y hinj hspec => ?_⟩
  set P := X.v399641 w909005 (w704789 X) with w799076
  have hd : d + 2 ≤ G^[0] g := hy.1
  have hP : ∀ i, 2 ≤ i → w260337 (G^[i] g) P X.index := fun i hi => X.w767781 _ _
    ⟨hG.up hd (Nat.zero_le i), fun a => w968506 (hG.w016201 i g) (hy.2 a)⟩ (w586498
      (hG.up (hG.v904578 (hG.v904578 hd hd) (hG.up (le_trans (by omega) hd) (Nat.zero_le 1))) hi) w909726)
  have hm₁ : m + j ≤ G^[1] g := w242643
  have w034423 := fun {σ : Type} (i : σ) => (w951798 σ Unit 1 1 0 0).2.2.1 i
  have w375681 := fun {σ : Type} {s : ℕ} {p : MvPolynomial σ ℤ} => (w951798 σ Unit s s p 0).2.2.2.2.2.2.2.1
  have w108574 := fun {σ : Type} {s t : ℕ} {p q : MvPolynomial σ ℤ} => (w951798 σ Unit s t p q).2.2.2.2.2.2.1
  let E : w198150 := ⟨X.K, Fin X.n, P.x ∘ X.index, (hP 2 le_rfl).2.1⟩
  have hquot : ∀ i, w913216 (G^[5] g) P.x (P.x i ^ j * f / P.w965591 (P.x ∘ X.index) ^ m) := fun i => by
    have hn : X.n ≤ d + 2 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp
    have h₄ : w854558 (G (G^[3] g)) E.y (P.x i ^ j * f / P.w965591 (P.x ∘ X.index) ^ m) := by
      refine (w727006.2.1 E _ (Option (Fin (d + 1)))).1 (fun o => o.elim f P.x) _ ?_
        ⟨MvPolynomial.X (some i) ^ j * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.index c))) ^ m, 1,
          ?_, ?_, by simp, ?_⟩
      · rintro (_ | b)
        · change w854558 _ ((X.y ∘ Fin.succ) ∘ X.index) f
          rw [X.w086246]
          exact w968506 (hG.up (i := 1) le_rfl (by norm_num)) hsize
        · exact (hP 3 (by norm_num)).2.2.1 b
      · refine w586498 ?_ (w108574 (w108574 (w375681 (w034423 _) j) (w034423 _)) (w375681
          ((w951798 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => w034423 _).2 m))
        refine hG.v707039 (hG.up (le_trans (by omega) hm₁) (by norm_num)) (hG.v904578 (le_trans (by omega) hm₁) ?_)
        simpa using hG.up (hn.trans hd) (Nat.zero_le 1)
      · exact w586498 (Nat.zero_le _) (by simpa using w375681 (w034423 none) 0)
      · simp [w635253 (X.w296222 _ (w704789 X)), P]
    rw [Function.iterate_succ_apply' G 4]
    rw [← Function.iterate_succ_apply' G 3] at h₄
    exact w727006.2.2.2.2.1 E _ _ P.x _ ⟨by simpa [E] using (v815322 (hP 4 (by norm_num))).1,
      by simpa using (v815322 (hP 4 (by norm_num))).2, (hP 4 (by norm_num)).2.2.1⟩ h₄ (P.w501751.ge trivial)
  have w157548 : ∀ i, w534333.w287141 P m 0 (P.x i ^ j * f) := fun i O b hO hx => by
    obtain ⟨u, hu, hle⟩ := w365541 i.succ O hO
    have w713276 : w927390 X.D u ≠ 0 := fun h => by
      simp [w931289.Le, h, hm.ne', hf, X.v746689] at hle
    refine ⟨u, by rwa [X.w561755], ?_, fun ⟨_, h⟩ => hu (w179784 X O hO.1 _ hx h)⟩
    rw [X.w561755, pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hle zero_le
  have h₀ : y 0 = 0 := by simpa using hspec (MvPolynomial.X 0) (by simp [X.zero])
  have h₁ : y 1 = 1 := by
    have h := hspec (MvPolynomial.X 1 - 1) (by simp [X.one])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  refine (w342749 (G^[5] g) P X.index m 0 (d + 1) _ (fun i => MvPolynomial.X i ^ j) f⁻¹
    ⟨hP 5 (by norm_num), hG.up (hG.v707039 (i := 1) (by omega) (hG.up (le_trans (by omega) hd) (by norm_num)))
      (by norm_num), hquot⟩ w157548
    (fun i => w586498 (hG.up (le_trans (by omega) hm₁) (by norm_num)) (w375681 (w034423 i) j))
    (fun i => by simp [mul_comm, hf]) F (y ∘ Fin.succ)
    (fun p hp => by simpa [aeval_rename] using hspec (rename Fin.succ p) (by rwa [aeval_rename]))).imp
    (by rw [X.w086246]; exact id) fun h => ?_
  have htail : logHeight (y ∘ Fin.succ) = logHeight y := by
    rw [← logHeight_cons_zero]
    congr 1
    exact funext (Fin.cases h₀.symm fun _ => rfl)
  have w462571 : logHeight (fun i => aeval (y ∘ Fin.succ) (MvPolynomial.X i ^ j : MvPolynomial (Fin (d + 1)) ℤ)) =
      j * logHeight y := by
    rw [← htail, ← logHeight_pow]
    congr 1
    ext i
    simp
  have hr : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have w725415 : P.w372658 (y ∘ Fin.succ) ≤ w563039 (w079489 y) / finrank ℚ F := by
    rw [(count P F _).1]
    refine div_le_div_of_nonneg_right ((w903181.1 F {w | w874488.w621167 P (y ∘ Fin.succ) w} _).2
      (w903181.2.1 F _ y hinj) fun w hw => ?_) hr.le
    obtain ⟨b, hb⟩ := hw 0
    exact w533962 h₀ h₁ w b _ hb
  rw [w462571, htail, mul_div_assoc] at h
  have ht : 0 ≤ logHeight y / finrank ℚ F := div_nonneg (logHeight_nonneg y) hr.le
  generalize logHeight y / finrank ℚ F = t at h ht
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hj : m * (1 - 1 / (g + 1) : ℝ) ≤ j := by
    have : (g : ℝ) * m ≤ (g + 1) * j := by exact_mod_cast hgm
    rw [one_sub_div hg.ne', ← mul_div_assoc, div_le_iff₀ hg]
    linarith
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ m * (1 / (g + 1)) :=
    (one_div_le_one_div_of_le hg (by exact_mod_cast Nat.succ_le_succ (hG.w016201 5 g))).trans
      (le_mul_of_one_le_left (by positivity) hm')
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), show (2 / (g + 1) : ℝ) = 2 * (1 / (g + 1)) by ring]
  have a₁ := mul_le_mul_of_nonneg_right hj ht
  have a₂ := mul_le_mul_of_nonneg_right hε ht
  have a₃ := mul_le_mul_of_nonneg_left w725415 (zero_le_one.trans hm')
  push_cast at h
  nlinarith

theorem w495505 : w350537 := by
  intro count w903181 G₀ G G' le hL w727006 small
  have hG := hL.1
  refine ⟨fun v g d X hy F _ _ y hinj hspec => ?_, fun v g d X hy F _ _ y hinj hspec => ?_⟩ <;>
    obtain ⟨m, hm, h⟩ := v537254 count w903181 hG w727006 small v X hy <;>
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  · have hb : G₀ (G^[5] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := (le _).trans (hL.le (hG.v073861 (hG.v707039
      (hG.w324033 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.w016201 5 _)))) (by norm_num))
    refine (h F y hinj hspec).imp (w211533 hb) fun h => h.trans (add_le_add le_rfl ?_)
    rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    exact add_le_add le_rfl ((div_le_self (by positivity) hm').trans (Nat.cast_le.2 hb))
  · have hb : G₀ (G^[5] g) ≤ G' g := (le _).trans (hL.le (hG.v073861 le_rfl) (by norm_num))
    refine (h F y hinj hspec).imp (w211533 hb) fun h => h.trans (add_le_add le_rfl ?_)
    have w706792 := w441119 F
    have hr : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
    refine (div_le_self (by positivity) hm').trans ?_
    exact mul_le_mul (Nat.cast_le.2 hb) (add_le_add le_rfl (pow_le_pow_right₀ hr hb)) (by positivity) (by positivity)

end w439130.w705092.w374723
