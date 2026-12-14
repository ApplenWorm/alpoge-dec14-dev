module
public import P.M31523

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828
open Fintype (card)

private lemma w291793 {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b : ℝ}
    (hW : w640368 W b) : 0 ≤ b := by
  obtain ⟨m, B, -, -, hB⟩ := hW
  exact le_trans (by unfold w495671; exact logHeight_nonneg _) hB

private lemma w950356 {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b b' : ℝ}
    (hW : w640368 W b) (hb : b ≤ b') : w640368 W b' := by
  obtain ⟨m, B, h1, h2, h3⟩ := hW
  exact ⟨m, B, h1, h2, h3.trans hb⟩

private lemma w917646 {ν : Type} [Fintype ν] {b : ℝ} (hb : 0 ≤ b) :
    w640368 (⊥ : Submodule ℚ (ν → ℚ)) b := by
  refine ⟨0, 0, linearIndependent_empty_type, ?_, ?_⟩
  · simp [Set.range_eq_empty]
  · unfold w495671
    rw [logHeight_eq_zero_of_subsingleton]
    exact hb

private lemma w950415 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) :
    𝒢.w796810 v Ψ 0 = ⊥ := by
  unfold Germ.w796810
  simp

private lemma w622280 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    {i j : ℕ} (hij : i ≤ j) : 𝒢.w796810 v Ψ i ≤ 𝒢.w796810 v Ψ j := by
  unfold Germ.w796810
  apply Submodule.span_mono
  rintro x ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, lt_of_lt_of_le hℓ hij, rfl⟩

private lemma w952702 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) : 𝒢.z.val ∘ Ψ ∈ 𝒢.w796810 v Ψ 1 :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

private lemma w947676 (𝒢 : Germ ℚ) {ι ι' κ ν : Type} [Fintype ν] (g : ι → 𝒢.K)
    (F : ι' → 𝒢.K) (e : ι → ι') (he : ∀ k, F (e k) = g k) (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) (j : ℕ) (hg : 𝒢.w553024 g v Ψ j) : 𝒢.w553024 F v Ψ j := by
  intro w
  obtain ⟨m, b, Q, h1, h2, h3, h4, h5⟩ := hg w
  refine ⟨m, b, Q, h1, h2, h3, fun i l => ?_, h5⟩
  obtain ⟨k, c, hk, hw⟩ := h4 i l
  exact ⟨e k, c, by rw [he]; exact hk, by rw [he]; exact hw⟩

private lemma w986700 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (O : ℕ → Submodule ℚ V) (hmono : ∀ i j, i ≤ j → O i ≤ O j) (h1 : O 1 ≠ ⊥) :
    ∃ j, 1 ≤ j ∧ j ≤ Module.finrank ℚ V ∧ O j = O (j + 1) := by
  by_contra hno
  push Not at hno
  have key : ∀ t, t ≤ Module.finrank ℚ V → t + 1 ≤ Module.finrank ℚ (O (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.mp h)
    | succ t ih =>
      intro ht
      have hlt : O (t + 1) < O (t + 1 + 1) :=
        lt_of_le_of_ne (hmono _ _ (by omega)) (hno (t + 1) (by omega) ht)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (O (Module.finrank ℚ V + 1))
  omega

private lemma w869502 (A : ℕ) (hA : 4 ≤ A) : 4 * A + 8 ≤ 2 ^ (A + 1) := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A hA ih =>
    rw [pow_succ]
    linarith

private lemma w874100 (A L' X : ℕ) (J : ℝ) (hA : 4 ≤ A) (w748681 : A ≤ L') (hX : 2 ≤ X)
    (w513829 : ((2 ^ size L' : ℕ) : ℝ) * Real.log X ≤ J) : 100 * (A : ℝ) ^ 4 < J := by
  have h1 : A < 2 ^ A := Nat.lt_two_pow_self
  have h2 : 4 * A + 8 ≤ 2 ^ (A + 1) := w869502 A hA
  have h3 : 2 ^ (A + 1) ≤ 2 ^ 2 ^ A := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ 2 ^ A ≤ size L' := by
    unfold size
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) w748681)
  have h5 : 200 * A ^ 4 ≤ 2 ^ size L' := by
    calc 200 * A ^ 4 ≤ 2 ^ 8 * (2 ^ A) ^ 4 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1.le 4)
      _ = 2 ^ (4 * A + 8) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (le_trans h2 (h3.trans h4))
  have w203211 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have w345303 : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have w911673 : 200 * (A : ℝ) ^ 4 ≤ ((2 ^ size L' : ℕ) : ℝ) := by exact_mod_cast h5
  have w921895 : (0 : ℝ) < A := by
    have : (4 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have h7 : 200 * (A : ℝ) ^ 4 * Real.log X ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right w911673 (by linarith)) w513829
  have w376869 : 100 * (A : ℝ) ^ 4 < 200 * A ^ 4 * Real.log X := by nlinarith [pow_pos w921895 4]
  linarith

private lemma w078458 (A n h k r : ℕ) (J : ℝ) (hA : 16 ≤ A) (hn : 2 ≤ n) (hnA : n ≤ A) (hh : h ≤ A)
    (w532320 : 0 < k) (hk : k ≤ A) (hr : r ≤ A) (w513829 : 100 * (A : ℝ) ^ 4 < J) :
    0 ≤ Real.log n + r * Real.log 12 ∧
      (k : ℝ) * ((2 * h * k + 1) * (Real.log n + r * Real.log 12) + 2 * n) < J ∧
      3 * (n : ℝ) ^ 2 ≤ J ∧ Real.log n + r * Real.log 12 < J / k := by
  have w180920 : (16 : ℝ) ≤ A := by exact_mod_cast hA
  have hnR : (n : ℝ) ≤ A := by exact_mod_cast hnA
  have w585715 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have w180800 : (h : ℝ) ≤ A := by exact_mod_cast hh
  have w942730 : (k : ℝ) ≤ A := by exact_mod_cast hk
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast hr
  have w306636 : (0 : ℝ) < k := by exact_mod_cast w532320
  have w671926 : (0 : ℝ) ≤ A := by linarith
  have w555781 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have w825919 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have w225285 : Real.log 12 ≤ 12 := Real.log_le_self (by norm_num)
  have w372185 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  generalize hS : Real.log n + r * Real.log 12 = S
  have hS0 : 0 ≤ S := hS ▸ add_nonneg w825919 (mul_nonneg (Nat.cast_nonneg _) w372185)
  have hSA : S ≤ 13 * A := by
    have := mul_le_mul hrR w225285 w372185 w671926
    linarith
  have hA2 : (A : ℝ) ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w848249 : (0 : ℝ) ≤ A ^ 4 := by positivity
  have w036682 : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) < J := by
    have e0 : (h : ℝ) * k ≤ A * A := mul_le_mul w180800 w942730 (Nat.cast_nonneg _) w671926
    have e1 : (2 * h * k + 1 : ℝ) ≤ 2 * A * A + 1 := by linarith only [e0]
    have e2 : (2 * h * k + 1 : ℝ) * S ≤ (2 * A * A + 1) * (13 * A) :=
      mul_le_mul e1 hSA hS0 (by positivity)
    have w694113 : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) ≤ A * ((2 * A * A + 1) * (13 * A) + 2 * A) :=
      mul_le_mul w942730 (by linarith only [e2, hnR]) (by positivity) w671926
    have w033666 : (A : ℝ) * ((2 * A * A + 1) * (13 * A) + 2 * A) = 26 * A ^ 4 + 15 * A ^ 2 := by ring
    linarith only [w694113, w033666, hA2, w848249, w513829]
  refine ⟨hS0, w036682, ?_, ?_⟩
  · have : (n : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by gcongr
    linarith only [this, hA2, w848249, w513829]
  · rw [lt_div_iff₀ w306636]
    have w574061 : (k : ℝ) * S ≤ k * ((2 * h * k + 1) * S + 2 * n) := by
      apply mul_le_mul_of_nonneg_left _ w306636.le
      have : 0 ≤ (2 * h * k : ℝ) * S := by positivity
      linarith only [this, w585715]
    linarith only [w574061, w036682]

theorem w600262 : w689602 := by
  intro hD w333706 hIB w686387 w840351 hSR 𝒢 a a' k h j₀ X L r J ι ν _ _ f v Ψ hk hka ha' w095346 hhk w390116 w397415
    w736018 hli hcomm w523525 w107674
  classical
  obtain ⟨hsA, w748681, w262360, hX2, -⟩ := id w390116
  obtain ⟨w977262, hDL⟩ := (w333706 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ w390116
  have w795091 : 1 ≤ j₀ := by omega
  have w462571 : 1 ≤ j₀ ^ r := Nat.one_le_pow _ _ w795091
  have hn2 : 2 ≤ card ν := by omega
  have w727210 : 1 ≤ card ν ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hnA : card ν ≤ a' := w523525.1
  have w306891 : 16 * (h + 1) ≤ 16 * card ν ^ 6 * (h + 1) := by
    calc 16 * (h + 1) = 16 * 1 * (h + 1) := by ring
      _ ≤ 16 * card ν ^ 6 * (h + 1) := by gcongr
  have w147219 : h ≤ a' := by omega
  have w976842 : k ≤ a' := by omega
  have w399402 : 16 ≤ a' := by omega
  have hnn : card ν ≤ card ν ^ 6 := by
    calc card ν = card ν ^ 1 := (pow_one _).symm
      _ ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w911673 : 16 * card ν ^ 6 ≤ 16 * card ν ^ 6 * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hnlt : card ν < a' := by omega
  have w300638 : 4 * card ν ^ 4 ≤ a' := by
    have : card ν ^ 4 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have w207605 : r ≤ a' := by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have := w397415.1.1
    omega
  have w128125 : ∀ i ≤ 6, w353121 a' i ≤ w353121 a' 6 := fun i hi => by
    unfold w353121
    exact Nat.pow_le_pow_right (by omega) hi
  have w535405 : w353121 a' 5 + w353121 a' 2 ≤ w353121 a' 6 := by
    unfold w353121
    generalize hB' : 1000 * (a' + 1) = B
    have hB : 2 ≤ B := by omega
    have w429335 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc B ^ 5 + B ^ 2 ≤ B ^ 5 * 2 := by omega
      _ ≤ B ^ 5 * B := Nat.mul_le_mul_left _ hB
      _ = B ^ 6 := (pow_succ B 5).symm
  have ready : ∀ c k₁, c + w353121 a' k₁ ≤ w353121 a' 6 → 𝒢.w131981 a' X (L + c) k₁ := fun c k₁ hc =>
    (hDL a' (L + c) (L + c) hsA (by omega) (by omega)).2.1 k₁ (by omega)
  have w619423 : 100 * (a' : ℝ) ^ 4 < J :=
    w874100 a' (L + w353121 a' 6) X J (by omega) (by omega) hX2 w977262
  clear w977262
  have w804568 : 𝒢.w131981 a' X L 5 := by simpa using ready 0 5 (by simpa using w128125 5 (by norm_num))
  have w840424 : 𝒢.w131981 a' X L 4 := by simpa using ready 0 4 (by simpa using w128125 4 (by norm_num))
  have w903202 : 𝒢.w131981 a' X (L + w353121 a' 5) 2 := ready _ 2 w535405
  have w991231 : w353121 a' 5 ≤ w353121 a' 6 := w128125 5 (by norm_num)
  clear hDL w128125 w535405 ready
  have w697488 : ∀ L₀ L₁ g, L₀ ≤ L₁ → 𝒢.w799124 X L₀ g → 𝒢.w799124 X L₁ g := fun L₀ L₁ g hL hg =>
    (w333706 ℚ 𝒢 a' X L₀).1 X L₁ g (by omega) le_rfl hL hg
  have w490994 : ∀ l, 𝒢.w799124 X L (Ψ l) := fun l => (w523525.2 l).1
  have w982066 := (hIB 𝒢 a' X L (card ν + 1) (Fin r) ν v Ψ w840424 hnA (by omega) w736018 w490994).1
  have : Nonempty ν := Fintype.card_pos_iff.mp (by omega)
  have w358223 : 𝒢.z.val ∘ Ψ ≠ 0 := fun h0 =>
    (w523525.2 (Classical.arbitrary ν)).2 (congrFun h0 (Classical.arbitrary ν))
  obtain ⟨hS0, w036682, w734006, w159584⟩ := w078458 a' (card ν) h k r J w399402 hn2 hnA w147219 hk w976842 w207605 w619423
  have w152520 : 0 ≤ (card ν : ℝ) * h * J + card ν ^ 2 := by
    have : 0 < J := by linarith only [w734006, show (0:ℝ) < card ν ^ 2 by positivity]
    positivity
  have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
  have step : ∀ j ≤ card ν,
      (∀ i ≤ j, w640368 (𝒢.w796810 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2)) →
      ¬ 𝒢.w430408 a' X (L + w353121 a' 6) J f v (J / k) →
      w640368 (𝒢.w796810 v Ψ (j + 1)) ((card ν : ℝ) * h * J + card ν ^ 2) ∧
        𝒢.w796810 v Ψ (j + 1) ≠ ⊤ := by
    intro j hj hS hno
    have hch := fun i : Fin (j + 1) => w686387 𝒢 a' X L i ((card ν : ℝ) * h * J + card ν ^ 2)
      (Fin r) ν v Ψ w804568 w300638 (by have := i.isLt; omega) w736018 w490994 (hS i (by have := i.isLt; omega))
    choose N g hgU w429106 w822889 using hch
    let e := Fintype.equivFin (Σ i : Fin (j + 1), Fin (N i))
    let f' : Fin (card (Σ i : Fin (j + 1), Fin (N i))) → 𝒢.K := fun m => g (e.symm m).1 (e.symm m).2
    have hcard : card (Σ i : Fin (j + 1), Fin (N i)) ≤ (j + 1) * (4 * card ν ^ 4) := by
      rw [Fintype.card_sigma]
      calc ∑ i, card (Fin (N i)) ≤ ∑ _i : Fin (j + 1), 4 * card ν ^ 4 :=
            Finset.sum_le_sum fun i _ => (hgU i).1
        _ = (j + 1) * (4 * card ν ^ 4) := by simp
    have w439582 : card (Σ i : Fin (j + 1), Fin (N i)) ≤ 8 * card ν ^ 5 := by
      have w033666 : (j + 1) * (4 * card ν ^ 4) ≤ (2 * card ν) * (4 * card ν ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have w574061 : 2 * card ν * (4 * card ν ^ 4) = 8 * card ν ^ 5 := by ring
      omega
    have w221793 : ∀ x, 𝒢.w799124 X (L + w353121 a' 5) (Sum.elim f f' x) := by
      rintro (l | m)
      · exact w697488 _ _ _ (by omega) (w397415.1.2 l).1
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).1
    have w818420 : ∀ x, 𝒢.z.val (Sum.elim f f' x) ≠ 0 := by
      rintro (l | m)
      · exact (w397415.1.2 l).2
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).2
    have w632629 : 0 ≤ J := by linarith only [w734006, show (0 : ℝ) ≤ card ν ^ 2 by positivity]
    have w537161 : 𝒢.v752461 a' X (L + w353121 a' 6) J (Sum.elim f f') := by
      refine ⟨⟨?_, fun x => ⟨w697488 _ _ _ (by omega) (w221793 x), w818420 x⟩⟩, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_fin]
        have := w397415.1.1
        have : card ν ^ 5 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      · rw [Fintype.sum_sum_type]
        have h1 := w397415.2
        have h2 : ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) *
            ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) := by
          calc ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ ∑ _m : Fin (card (Σ i : Fin (j + 1), Fin (N i))),
                ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) :=
                Finset.sum_le_sum fun m _ => w429106 (e.symm m).1 (e.symm m).2
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc : (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) ≤ 8 * card ν ^ 5 := by
          exact_mod_cast w439582
        have w404670 : (0 : ℝ) ≤ card ν * h * J + card ν ^ 2 + 5 * card ν ^ 3 := by positivity
        have p1 := mul_le_mul_of_nonneg_right hc w404670
        have w042049 : (16 : ℝ) * card ν ^ 6 * (3 * card ν ^ 2) ≤ 16 * card ν ^ 6 * J :=
          mul_le_mul_of_nonneg_left w734006 (by positivity)
        have w182631 : (card ν : ℝ) ^ 7 ≤ card ν ^ 8 :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card ν by omega)) (by norm_num)
        have w682313 : (0 : ℝ) ≤ card ν ^ 6 * h * J := by positivity
        have w631916 : (a : ℝ) + 16 * card ν ^ 6 * (h + 1) ≤ a' := by exact_mod_cast ha'
        have w156298 := mul_le_mul_of_nonneg_right w631916 w632629
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
        linarith only [h1, h2, p1, w042049, w182631, w682313, w156298]
    have w249575 : ∀ i ≤ j, 𝒢.w553024 (Sum.elim f f') v Ψ i := by
      intro i hi
      refine w947676 𝒢 (g ⟨i, by omega⟩) (Sum.elim f f')
        (fun p => Sum.inr (e ⟨⟨i, by omega⟩, p⟩)) (fun p => ?_) v Ψ i (w822889 ⟨i, by omega⟩)
      simp only [f', Sum.elim_inr]
      rw [Equiv.symm_apply_apply]
    have w529969 : LinearIndependent ℚ (𝒢.w581994 v (Sum.elim f f')).row := by
      apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Sum.inl : ι → ι ⊕ _))
      exact hli
    rcases hD (ι ⊕ Fin (card (Σ i : Fin (j + 1), Fin (N i)))) (Fin r) (𝒢.z.val ∘ Sum.elim f f')
      (𝒢.w581994 v (Sum.elim f f')) (Real.exp (J / k)) (fun x => w818420 x) w529969 (Real.exp_pos _)
      with w045178 | hSB
    · exact (hno ⟨_, f', w537161, w045178⟩).elim
    have w786050 : ∀ x, Sum.elim f f' x ∈ 𝒢.z.A ∧ 𝒢.z.val (Sum.elim f f' x) ≠ 0 ∧
        ∀ i, v i (Sum.elim f f' x) ∈ 𝒢.z.A := fun x =>
      ⟨(w221793 x).1, w818420 x, fun i => ((w333706 ℚ 𝒢 a' X (L + w353121 a' 5)).2.2.2.2.2.1 _ (v i) w903202
        (w221793 x) fun t => w697488 _ _ _ (by omega) (w736018.2 i t)).1⟩
    have w264371 : ∀ ℓ : List (Fin r), ℓ.length ≤ j → ∀ l, w415962 v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ hℓ l => (w982066 ℓ (by omega) l).1
    obtain ⟨p, hp, w126156⟩ := w840351 𝒢 j _ (Fin r) ν (Sum.elim f f') v Ψ
      (12 ^ card (Fin r) / Real.exp (J / k)) w786050 w264371 w249575 (by positivity) hcomm w358223 hSB
    have w143865 : (card ν : ℝ) ≠ 0 := by exact_mod_cast (show card ν ≠ 0 by omega)
    have w463900 : Real.log (card ν * (12 ^ card (Fin r) / Real.exp (J / k))) =
        (Real.log (card ν) + r * Real.log 12) - J / k := by
      rw [Fintype.card_fin, Real.log_mul w143865 (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_pow, Real.log_exp]
      ring
    rw [w463900] at w126156
    have hm : Module.finrank ℚ (𝒢.w796810 v Ψ (j + 1)) ≤ card ν :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
    have hlh : (Module.finrank ℚ (𝒢.w796810 v Ψ (j + 1)) : ℝ) * logHeight (𝒢.z.val ∘ Ψ) ≤
        card ν * (h * J) := by
      calc _ ≤ (Module.finrank ℚ (𝒢.w796810 v Ψ (j + 1)) : ℝ) * (h * J) :=
            mul_le_mul_of_nonneg_left w107674 (Nat.cast_nonneg _)
        _ ≤ card ν * (h * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have hpS : (p : ℝ) * (Real.log (card ν) + r * Real.log 12 - J / k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [w159584])
    refine ⟨w950356 w126156 (by linarith only [hlh, hpS]), fun htop => ?_⟩
    have hmn : Module.finrank ℚ (𝒢.w796810 v Ψ (j + 1)) = card ν := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hp' := hp j₀
    rw [hmn, Fintype.card_fin] at hp'
    have h2p : card ν * (2 * h * k + 1) ≤ 2 * p := by
      have w727708 : card ν ≤ 2 * (card ν - j₀ ^ r) := by
        generalize j₀ ^ r = t at w095346 ⊢
        omega
      calc card ν * (2 * h * k + 1) ≤ card ν * j₀ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hhk)
        _ ≤ 2 * (card ν - j₀ ^ r) * j₀ := Nat.mul_le_mul_right _ w727708
        _ = 2 * ((card ν - j₀ ^ r) * j₀) := by ring
        _ ≤ 2 * p := Nat.mul_le_mul_left _ hp'
    have hnn := w291793 w126156
    rw [hmn] at hnn
    have hnpos : (0 : ℝ) < card ν := by exact_mod_cast (show 0 < card ν by omega)
    have w644775 : (card ν : ℝ) * (2 * h * k + 1) ≤ 2 * p := by exact_mod_cast h2p
    generalize w677583 : Real.log (card ν) + r * Real.log 12 = S at hnn w159584 w036682
    have hc : 0 < J / k - S := by linarith only [w159584]
    have h1 : (p : ℝ) * (J / k - S) ≤ card ν * h * J + card ν ^ 2 := by
      have := mul_le_mul_of_nonneg_left w107674 (Nat.cast_nonneg (card ν))
      linarith only [hnn, this]
    have h3 : (card ν : ℝ) * (2 * h * k + 1) * (J / k - S) ≤ 2 * (card ν * h * J + card ν ^ 2) := by
      have := mul_le_mul_of_nonneg_right w644775 hc.le
      linarith only [this, h1]
    have h4 : (2 * h * k + 1) * (J / k - S) ≤ 2 * h * J + 2 * card ν := by
      have w586233 : (card ν : ℝ) * ((2 * h * k + 1) * (J / k - S)) ≤
          card ν * (2 * h * J + 2 * card ν) := by
        linarith only [h3]
      exact le_of_mul_le_mul_left w586233 hnpos
    have w911673 := mul_le_mul_of_nonneg_left h4 w306636.le
    have w492424 : (k : ℝ) * (J / k) = J := by field_simp
    have h5 : (k : ℝ) * ((2 * h * k + 1) * (J / k - S)) =
        (2 * h * k + 1) * (k * (J / k)) - k * (2 * h * k + 1) * S := by
      ring
    rw [w492424] at h5
    linarith only [w911673, h5, w036682]
  by_cases hSA : 𝒢.w430408 a' X (L + w353121 a' 6) J f v (J / k)
  · exact Or.inl hSA
  right
  have w920414 : ∀ j ≤ card ν, ∀ i ≤ j,
      w640368 (𝒢.w796810 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2) ∧ 𝒢.w796810 v Ψ i ≠ ⊤ := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [w950415]
      exact ⟨w917646 w152520, bot_ne_top⟩
    | succ j ih =>
      intro hj i hi
      have IH := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · exact IH i (by omega)
      · obtain rfl : i = j + 1 := by omega
        exact step j (by omega) (fun i hi => (IH i hi).1) hSA
  have h1 : 𝒢.w796810 v Ψ 1 ≠ ⊥ := fun h0 => by
    have := w952702 𝒢 v Ψ
    rw [h0, Submodule.mem_bot] at this
    exact w358223 this
  obtain ⟨j, hj1, hjn, w851637⟩ := w986700 (fun j => 𝒢.w796810 v Ψ j)
    (fun i j hij => w622280 𝒢 v Ψ hij) h1
  rw [Module.finrank_fintype_fun_eq_card] at hjn
  obtain ⟨w160742, hTop⟩ := w920414 j hjn j le_rfl
  obtain ⟨y, hy0, hsum, hy⟩ := hSR 𝒢 a' X L j _ (Fin r) ν v Ψ w804568 hnA (by omega) (by omega) w736018
    w490994 w160742 w851637 hTop
  refine ⟨y, hy0, hsum, fun l =>
    ⟨w697488 _ _ _ (by omega) (hy l).1, (hy l).2.1.trans ?_, (hy l).2.2⟩⟩
  push_cast
  linarith only [w734006, show (0 : ℝ) ≤ card ν ^ 2 by positivity]

end w439130.V.w121505
