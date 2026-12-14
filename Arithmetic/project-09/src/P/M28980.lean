module
public import P.M09399

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial NumberField

namespace w068195

theorem w991597 : v023688 0 = 0 := by simp [v023688]

theorem w291279 (x y : ℤ) : v023688 (x * y) ≤ v023688 x + v023688 y := by
  unfold v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem w499742 {x y : ℤ} (h : |x| ≤ |y|) : v023688 x ≤ v023688 y := by
  unfold v023688
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

theorem w486957 (x : ℤ) : v023688 |x| = v023688 x := by
  unfold v023688
  rw [Int.cast_abs, abs_abs]

theorem w275051 (x : ℤ) (n : ℕ) : v023688 (x ^ n) ≤ n * v023688 x := by
  induction n with
  | zero => simp [v023688]
  | succ n ih =>
    rw [pow_succ]
    have := w291279 (x ^ n) x
    push_cast
    linarith

theorem w108753 (b : Prop) [Decidable b] (r : ℤ) : v023688 ((if b then 1 else -1) * r) = v023688 r := by
  split_ifs
  · rw [one_mul]
  · unfold v023688
    rw [neg_one_mul, Int.cast_neg, abs_neg]

theorem w169237 (k : ℕ) : 1 ≤ w066321 k := Nat.succ_le_of_lt (by unfold w066321; positivity)

theorem w357347 {d k : ℕ} (h : d ≤ k) : w066321 d ≤ w066321 k := by
  unfold w066321
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem w662373 {d k : ℕ} (h : d ≤ k) : w148855 d ≤ w148855 k := by
  unfold w148855
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem w828814 {d k : ℕ} (h : d ≤ k) : w330191 d k ≤ w330191 k k := by
  unfold w330191
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem w087238 (k : ℕ) : 32 * (k + 1) ^ 2 * w066321 k ≤ w949398 k := by
  unfold w949398
  exact Nat.mul_le_mul_left _ (by omega)

theorem w321949 (k : ℕ) : w330191 k k + w066321 k ≤ w949398 k := by
  unfold w949398
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc w330191 k k + w066321 k ≤ 1 * (w330191 k k + w148855 k + w066321 k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (w330191 k k + w148855 k + w066321 k) := Nat.mul_le_mul_right _ h1

theorem w674047 (k : ℕ) : w148855 k ≤ w949398 k := by
  unfold w949398
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc w148855 k ≤ 1 * (w330191 k k + w148855 k + w066321 k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (w330191 k k + w148855 k + w066321 k)    := Nat.mul_le_mul_right _ h1

theorem w564746 {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * w066321 d ≤ w949398 k ∧ w330191 d k + 1 ≤ w949398 k ∧ w148855 d ≤ w949398 k ∧ 20 * d * w066321 d ≤ w949398 k ∧
      2 * k + 2 ≤ w949398 k ∧ w066321 d ≤ w949398 k := by
  have b := w087238 k
  have c1 := w357347 hdk
  have t1 := w169237 k
  have w219224 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * w066321 d ≤ 32 * (k + 1) ^ 2 * w066321 k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (w662373 hdk).trans (w674047 k), ?_, ?_, ?_⟩
  · have := w828814 (k := k) hdk
    have := w321949 k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans w219224))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * w066321 k := Nat.mul_le_mul_left _ t1
    have w694113 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : w066321 d ≤ 20 * k ^ 2 * w066321 d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)

theorem w702192 {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem w584670 {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem w974431 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (w475112 Δ e P) = Δ ^ e * eval x P := by
  unfold w475112
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have w795580 : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel w795580]
  rw [this]
  ring

theorem w136187 {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1

end w068195

open w068195 in
theorem w552264 : w739912 := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk w143865 hnk _ w936500 w073389 w945698 w815984 w709111 w539077 hC hJ₀ w513829 hz hρ hst hM w354958
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, w207706, w816711, w337210, w182488⟩ := w564746 hdk hk
  have hD : 1 ≤ w959740 F := w435928 F
  have hD0 : 0 ≤ w959740 F := by linarith only [hD]
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (w949398 k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (w562147 k)
  have w591657 : (((Q + 1) * w949398 k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (w949398 k : ℝ) := by push_cast; ring
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have w285079 : (((Q + 1) * w949398 k : ℕ) : ℝ) * w959740 F ≤ J := w513829
  have w886503 : (w949398 k : ℝ) * w959740 F ≤ J := by
    have : (w949398 k : ℝ) ≤ (((Q + 1) * w949398 k : ℕ) : ℝ) := by
      rw [w591657]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [w307765])
    exact (mul_le_mul_of_nonneg_right this hD0).trans w285079
  have w632629 : 0 < J := by nlinarith only [w886503, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ w949398 k → (c : ℝ) * w959740 F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans w886503
  have hQ : ∀ y : ℝ, y ≤ (w949398 k : ℝ) * w959740 F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((w949398 k : ℝ) * w959740 F) := mul_le_mul_of_nonneg_left hy w307765
    have h2 : 0 ≤ (w949398 k : ℝ) * w959740 F := mul_nonneg (by positivity) hD0
    rw [w591657] at w285079
    linarith only [h1, h2, w285079]
  generalize w948687 : (((Q + 1) * w949398 k : ℕ) : ℝ) = W at w591657 w285079 w709111
  have w924089 : w281334 k * J = J / (20 * (k : ℝ) ^ 2) := by unfold w281334; ring
  have w078980 : w281334 k ≤ 1 / 20 := by
    unfold w281334
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [w942730]
  have w240516 : 0 ≤ w281334 k := by unfold w281334; positivity
  have hzC : ∀ q : ι × Fin d, v023688 (co (z q.1) q.2) ≤ (τ q.1 + w281334 k) * J ∧ τ q.1 + w281334 k ≤ 1 / 4 := by
    intro q
    have h1 := hT.w292465 (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (w066321 d : ℝ) * w959740 F ≤ w281334 k * J := by
      rw [w924089, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, w078980]⟩
  have w749410 : ∀ q : κ × Fin d, v665907 (w949398 k) Q J (ρ' q) := by
    intro q
    refine ⟨(w815984 q).trans (by omega), fun m => ?_⟩
    have h1 := w709111 q m
    have w546108 : 0 < W := by rw [w591657]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg w632629.le w546108.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J w546108.ne'
    have w252782 : w959740 F ≤ J / W := by rw [le_div_iff₀ w546108]; linarith only [w285079]
    have c2 : (1 : ℝ) + w330191 d k ≤ w949398 k := by exact_mod_cast (by omega : 1 + w330191 d k ≤ w949398 k)
    have h2 : (w330191 d k : ℝ) * w959740 F ≤ w330191 d k * (J / W) :=
      mul_le_mul_of_nonneg_left w252782 (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + w330191 d k) * (J / W) ≤ w949398 k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : v023688 ((ρ' q).coeff m) ≤ w949398 k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * v023688 ((ρ' q).coeff m) ≤ Q * (w949398 k * (J / W)) := mul_le_mul_of_nonneg_left h4 w307765
    have w336537 : ((Q : ℝ) + 1) * w949398 k * (J / W) = J := by rw [← w591657]; exact hxW
    have w911673 : 0 ≤ (w949398 k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, w336537, w911673]
  have w579418 : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (w539077 i)
    rw [w584670] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, w974431 _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, w702192]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [w945698, ← hT.coord x, map_mul, w136187, hT.rank]
  have w204069 : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (w955465 co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold w955465
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have w602928 : ∀ j < s, (∀ _f : Unit, v665907 (w949398 k) Q J (w955465 co Nf z u j) ∧ g j ≤ w949398 k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (w955465 co Nf z u j) ∧
        v023688 (eval (fun q : ι × Fin d => co (z q.1) q.2) (w955465 co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (w955465 co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (w955465 co Nf z u j))) ∧
      0 ≤ γ j + w281334 k * k ∧
      γ j + w281334 k * k + 1 / (w949398 k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (v023688 (eval (fun q : ι × Fin d => co (z q.1) q.2) (w955465 co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, w333736, w528902, w328243⟩ := hst j hj
    have w595136 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, w991597, zero_div, mul_zero] at w328243
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [w328243, w528902, this]
    have w961853 : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) w595136
    have w800715 : v023688 (Algebra.norm ℤ (z (u j))) ≤ v023688 (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply w499742
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have w974735 : v023688 (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := w291279 (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := w275051 Δ d
      have w694113 : (d : ℝ) * v023688 Δ ≤ d * (w066321 d * w959740 F) :=
        mul_le_mul_of_nonneg_left hT.w870490 (Nat.cast_nonneg _)
      have w033666 := hA _ w816711
      push_cast at w033666
      linarith only [e1, e2, w694113, w033666, w333736]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      add_nonneg w528902 (mul_nonneg w240516 (Nat.cast_nonneg _)), ?_⟩
    · unfold w955465
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold w955465
      rw [coeff_C_mul, w108753]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : v023688 ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ w148855 d * w959740 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact w073389 b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), w991597]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (w148855 d : ℝ) ≤ w949398 k := by exact_mod_cast w207706
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [w204069]
      exact abs_pos.mpr w961853
    · rw [w204069, w486957]
      exact w974735
    · rw [Fintype.sum_unique, w204069, w486957]
      have w532320 : (k : ℝ) ≠ 0 := by positivity
      have e1 : w281334 k * k = 1 / 20 * (1 / k) := by
        unfold w281334
        field_simp
      have w186242 : (2 * k : ℝ) ≤ w949398 k := by exact_mod_cast (by omega : 2 * k ≤ w949398 k)
      have e2 : 1 / (w949398 k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) w186242
      have w694113 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (v023688 (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (v023688 (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right w800715 w632629.le) (Nat.cast_nonneg _)
      have w578897 : (0 : ℝ) < 1 / k := by positivity
      linarith only [w328243, e1, e2, w694113, hmono, w578897]
  have w006444 : v023688 (M * Δ) ≤ (w949398 k : ℝ) * J := by
    have e1 := w291279 M Δ
    have e2 := hT.w870490
    have w694113 := hA _ w182488
    have w033666 : ((k : ℝ) + 1) * J ≤ w949398 k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ w949398 k)) w632629.le
    linarith only [e1, e2, w694113, w033666, w354958]
  obtain ⟨p, hp, w729626, hpk, w573381⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => w955465 co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + w281334 k) (fun j => γ j + w281334 k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨w749410 q, w579418 q⟩) w602928 (mul_ne_zero hM hT.ne) w006444
  exact ⟨p, hp, w729626, hpk, fun G hG => w573381 G hG⟩

end w439130
