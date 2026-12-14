import Mathlib
import P.M06423
set_option autoImplicit false

noncomputable section
namespace w581521.w926680
open Matrix

lemma w806402 {ι κ : Type} [Fintype ι] (s : κ → ι → ℤ) (m : ι → ℤ)
    (hm : (fun i => (m i : ℚ)) ∈ Submodule.span ℚ (Set.range (fun k => fun i => (s k i : ℚ))))
    (x : ι → ℝ) (hz : ∀ k, ∑ i, (s k i : ℝ) * x i = 0) : ∑ i, (m i : ℝ) * x i = 0 := by
  have key : ∀ u ∈ Submodule.span ℚ (Set.range (fun k => fun i => (s k i : ℚ))),
      ∑ i, ((u i : ℚ) : ℝ) * x i = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      simpa using hz k
    | zero => simp
    | add y w _ _ hy hw =>
      simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, hy, hw, add_zero]
    | smul a y _ hy =>
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, hy, mul_zero]
  simpa using key _ hm

lemma w584816 {ι κ : Type} [Fintype ι] [Fintype κ] (s : κ → ι → ℤ)
    (hli : LinearIndependent ℚ (fun k => fun i => (s k i : ℚ))) (y : κ → ℤ)
    (hy : ∀ i, ∑ k, s k i * y k = 0) : y = 0 := by
  have h3 : ∑ k, (y k : ℚ) • (fun i => (s k i : ℚ)) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e : (∑ k, (y k : ℚ) * (s k i : ℚ)) = ((∑ k, s k i * y k : ℤ) : ℚ) := by
      push_cast
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [e, hy i, Int.cast_zero]
  have h4 := Fintype.linearIndependent_iff.mp hli (fun k => (y k : ℚ)) h3
  ext k
  exact_mod_cast h4 k

lemma w300454 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx : ∀ i j, |M i j| ≤ x) : |M.det| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) hx
  simpa [nsmul_eq_mul] using this

lemma w084206 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℤ) (x : ℤ)
    (hx1 : 1 ≤ x) (hx : ∀ i j, |M i j| ≤ x) (i j : κ) :
    |M.adjugate i j| ≤ ((Fintype.card κ).factorial : ℤ) * x ^ Fintype.card κ := by
  rw [Matrix.adjugate_apply]
  apply w300454
  intro p q
  by_cases hp : p = j
  · subst hp
    rw [Matrix.updateRow_self]
    by_cases hq : q = i
    · subst hq; simp [hx1]
    · simp [hq]; linarith
  · rw [Matrix.updateRow_ne hp]; exact hx p q

lemma w166501 {ι κ μ : Type} [Fintype κ] (P : Matrix ι κ ℤ) (Q : Matrix κ μ ℤ) (x y : ℤ)
    (hP : ∀ i j, |P i j| ≤ x) (hQ : ∀ i j, |Q i j| ≤ y) (i : ι) (j : μ) :
    |(P * Q) i j| ≤ (Fintype.card κ : ℤ) * (x * y) := by
  rw [Matrix.mul_apply]
  calc |∑ k, P i k * Q k j| ≤ ∑ k, |P i k * Q k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, x * y := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) ((abs_nonneg _).trans (hP i k))
    _ = (Fintype.card κ : ℤ) * (x * y) := by simp

lemma w614300 {κ m : Type} [Fintype κ] [Fintype m] (A : Matrix κ m ℤ) (y : κ → ℤ) :
    y ⬝ᵥ ((A * Aᵀ) *ᵥ y) = (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y A (Aᵀ *ᵥ y), Matrix.mulVec_transpose]

lemma w252784 {κ m : Type} [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]
    (A : Matrix κ m ℤ) :
    A * (Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A) = 0 := by
  rw [Matrix.mul_sub]
  have e1 : A * (Aᵀ * (A * Aᵀ).adjugate * A) = ((A * Aᵀ) * (A * Aᵀ).adjugate) * A := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  ext k i
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    mul_comm, sub_self]

lemma w642900 {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℤ)
    (x : ι → ℝ) (hAx : (A.map (Int.castRingHom ℝ)) *ᵥ x = 0) :
    ((Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A).map
      (Int.castRingHom ℝ)) *ᵥ x = (((A * Aᵀ).det : ℤ) : ℝ) • x := by
  rw [Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)), Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, Matrix.diagonal_map (map_zero _), Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, Matrix.mulVec_zero,
    sub_zero]
  ext i
  simp [Matrix.mulVec_diagonal]

lemma w718717 {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℤ)
    (l : ι → ℝ) (hd : (((A * Aᵀ).det : ℤ) : ℝ) ≠ 0) :
    l - (((A * Aᵀ).det : ℤ) : ℝ)⁻¹ • (((Matrix.diagonal (fun _ => (A * Aᵀ).det) - Aᵀ * (A * Aᵀ).adjugate * A).map
      (Int.castRingHom ℝ)) *ᵥ l) =
      (((A * Aᵀ).det : ℤ) : ℝ)⁻¹ • ((Aᵀ * (A * Aᵀ).adjugate).map (Int.castRingHom ℝ) *ᵥ
        ((A.map (Int.castRingHom ℝ)) *ᵥ l)) := by
  rw [Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)), Matrix.map_mul (M := A),
    Matrix.diagonal_map (map_zero _), Matrix.sub_mulVec, Matrix.mulVec_mulVec, smul_sub]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, eq_intCast]
  field_simp
  ring

lemma w376101 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (W : ℕ → Submodule ℚ V) (hmono : Monotone W) (n : ℕ) (hn : Module.finrank ℚ V ≤ n) :
    ∃ s < n + 1, W (s + 1) ≤ W s := by
  by_contra h
  push_neg at h
  have key : ∀ s ≤ n + 1, s ≤ Module.finrank ℚ (W s) := by
    intro s
    induction s with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hlt : W k < W (k + 1) :=
        lt_of_le_of_ne (hmono (Nat.le_succ k)) (fun heq => h k (by omega) (le_of_eq heq.symm))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have h1 := key (n + 1) le_rfl
  have h2 := Submodule.finrank_le (W (n + 1))
  omega

set_option maxHeartbeats 1600000 in
theorem w843927 : w915701 := by
  intro ι _
  classical
  set n := Fintype.card ι with hn
  set w725957 : ℕ := n.factorial * (16 * n + 1) ^ n with w729375
  set K₁ : ℕ := n * (n * (4 * w725957)) + 1 with hK₁
  refine ⟨n + 1, fun C => ⟨fun s => K₁ * ((C + 5) * K₁) ^ (s : ℕ), fun τ l hτ => ?_⟩⟩
  set θ : ℕ := (C + 5) * K₁ with hθ
  have hK1 : 1 ≤ K₁ := by omega
  have w663229 : 1 ≤ θ := by rw [hθ]; nlinarith
  set w729349 : (ι → ℤ) → (ι → ℚ) := fun m i => (m i : ℚ) with w173639
  set w943200 : ℕ → Set (ι → ℤ) := fun j =>
    {m | ∑ i, |m i| ≤ 4 ∧ |∑ i, (m i : ℝ) * l i| ≤ (θ : ℝ) ^ j * τ} with w898539
  set W : ℕ → Submodule ℚ (ι → ℚ) := fun j => Submodule.span ℚ (w729349 '' w943200 j) with hW
  have hmono : Monotone W := by
    intro j j' hjj'
    apply Submodule.span_mono
    apply Set.image_mono
    intro m hm
    refine ⟨hm.1, hm.2.trans ?_⟩
    have : (θ : ℝ) ^ j ≤ (θ : ℝ) ^ j' := pow_le_pow_right₀ (by exact_mod_cast w663229) hjj'
    nlinarith
  obtain ⟨s, hs, hWs⟩ := w376101 W hmono n (by simp [hn])
  have hfin : (w943200 s).Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : ι => Set.Icc (-4 : ℤ) 4)
      (fun _ => Set.finite_Icc _ _))
    intro m hm
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp ((Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hm.1)
  haveI : Finite (w943200 s) := hfin.to_subtype
  obtain ⟨κ, w075445, hak, w477261, hli⟩ := exists_linearIndependent' ℚ (fun m : w943200 s => w729349 (m : ι → ℤ))
  haveI : Finite κ := Finite.of_injective w075445 hak
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → ι → ℤ := fun k => ((w075445 k : w943200 s) : ι → ℤ) with w227885
  have w682876 : ∀ k, rr k ∈ w943200 s := fun k => (w075445 k).2
  have w382661 : LinearIndependent ℚ (fun k => fun i => (rr k i : ℚ)) := hli
  have w826264 : Fintype.card κ ≤ n := by simpa [hn] using w382661.fintype_card_le_finrank
  have w065454 : ∀ m : ι → ℤ, w729349 m ∈ W s →
      (fun i => (m i : ℚ)) ∈ Submodule.span ℚ (Set.range (fun k => fun i => (rr k i : ℚ))) := by
    intro m hm
    have e1 : W s = Submodule.span ℚ (Set.range (fun m : w943200 s => w729349 (m : ι → ℤ))) := by
      rw [hW]; simp only; rw [Set.image_eq_range]
    rw [e1, ← w477261] at hm
    exact hm
  set A : Matrix κ ι ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have w579870 : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← w614300 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply w584816 rr w382661 y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast w579870
  have w110546 : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs w579870
  set Pm : Matrix ι ι ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with w022361
  have w261986 : A * Pm = 0 := w252784 A
  set f := Int.castRingHom ℝ with hf
  set φ : ι → ℝ := (d : ℝ)⁻¹ • ((Pm.map f) *ᵥ l) with hφ
  have w319594 : (A.map f) *ᵥ φ = 0 := by
    rw [hφ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.map_mul, w261986, Matrix.map_zero _ (map_zero f),
      Matrix.zero_mulVec, smul_zero]
  have w553273 : ∀ k, ∑ i, (rr k i : ℝ) * φ i = 0 := by
    intro k
    have := congrFun w319594 k
    simpa [Matrix.mulVec, dotProduct, hA, hf] using this
  have w242213 : ∀ m : ι → ℤ, w729349 m ∈ W s → ∑ i, (m i : ℝ) * φ i = 0 :=
    fun m hm => w806402 rr m (w065454 m hm) φ w553273
  have hres := w718717 A l hdR
  have w893189 : ∀ i k, |(Aᵀ * H.adjugate) i k| ≤ (n : ℤ) * (4 * w725957) := by
    have w914168 : ∀ k i, |A k i| ≤ 4 := fun k i =>
      (Finset.single_le_sum (f := fun j => |rr k j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans (w682876 k).1
    have w954584 : ∀ k k', |H k k'| ≤ (16 * n + 1 : ℤ) := by
      intro k k'
      have := w166501 A Aᵀ 4 4 w914168 (fun i k => w914168 k i) k k'
      rw [hH]
      calc _ ≤ (Fintype.card ι : ℤ) * (4 * 4) := this
        _ ≤ (16 * n + 1 : ℤ) := by rw [hn]; nlinarith
    have hadj : ∀ k k', |H.adjugate k k'| ≤ (w725957 : ℤ) := by
      intro k k'
      calc |H.adjugate k k'| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (16 * n + 1 : ℤ) ^ Fintype.card κ :=
            w084206 H _ (by linarith) w954584 k k'
        _ ≤ (n.factorial : ℤ) * (16 * n + 1 : ℤ) ^ n := by
            apply mul_le_mul
            · exact_mod_cast Nat.factorial_le w826264
            · exact pow_le_pow_right₀ (by linarith) w826264
            · positivity
            · positivity
        _ = (w725957 : ℤ) := by rw [w729375]; push_cast; ring
    intro i k
    have := w166501 Aᵀ H.adjugate 4 (w725957 : ℤ) (fun i k => w914168 k i) hadj i k
    calc _ ≤ (Fintype.card κ : ℤ) * (4 * (w725957 : ℤ)) := this
      _ ≤ (n : ℤ) * (4 * w725957) := by gcongr <;> exact_mod_cast w826264
  have w138681 : ∀ k, |((A.map f) *ᵥ l) k| ≤ (θ : ℝ) ^ s * τ := by
    intro k
    have := (w682876 k).2
    simpa [Matrix.mulVec, dotProduct, hA, hf] using this
  have hlφ : ∀ i, |l i - φ i| ≤ (K₁ * θ ^ s : ℕ) * τ := by
    intro i
    have e := congrFun hres i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
    rw [show φ i = ((d : ℝ)⁻¹ • ((Pm.map f) *ᵥ l)) i from rfl]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [e]
    have hsum : |((Aᵀ * H.adjugate).map f *ᵥ ((A.map f) *ᵥ l)) i| ≤
        (n : ℝ) * ((n : ℝ) * (4 * w725957)) * ((θ : ℝ) ^ s * τ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      calc |∑ k, f ((Aᵀ * H.adjugate) i k) * ((A.map f) *ᵥ l) k|
          ≤ ∑ k, |f ((Aᵀ * H.adjugate) i k) * ((A.map f) *ᵥ l) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : κ, ((n : ℝ) * (4 * w725957)) * ((θ : ℝ) ^ s * τ) := by
            apply Finset.sum_le_sum
            intro k _
            rw [abs_mul]
            apply mul_le_mul _ (w138681 k) (abs_nonneg _) (by positivity)
            rw [hf, eq_intCast, ← Int.cast_abs]
            exact_mod_cast w893189 i k
        _ = (Fintype.card κ : ℝ) * (((n : ℝ) * (4 * w725957)) * ((θ : ℝ) ^ s * τ)) := by simp
        _ ≤ (n : ℝ) * (((n : ℝ) * (4 * w725957)) * ((θ : ℝ) ^ s * τ)) := by
            gcongr <;> exact_mod_cast w826264
        _ = _ := by ring
    rw [abs_mul, abs_inv]
    calc |(d : ℝ)|⁻¹ * |((Aᵀ * H.adjugate).map f *ᵥ ((A.map f) *ᵥ l)) i|
        ≤ 1 * ((n : ℝ) * ((n : ℝ) * (4 * w725957)) * ((θ : ℝ) ^ s * τ)) := by
          apply mul_le_mul _ hsum (abs_nonneg _) zero_le_one
          exact inv_le_one_of_one_le₀ w110546
      _ ≤ ((K₁ * θ ^ s : ℕ) : ℝ) * τ := by
          rw [one_mul]
          have hK : ((n : ℝ) * ((n : ℝ) * (4 * w725957))) ≤ (K₁ : ℝ) := by
            rw [hK₁]; push_cast; linarith
          push_cast
          have : 0 ≤ (θ : ℝ) ^ s * τ := by positivity
          nlinarith

  set w410163 : ℕ := K₁ * θ ^ s with w162504
  have w059844 : 0 < w410163 := by rw [w162504]; positivity
  set δ : ℝ := ((C : ℝ) + 1) * (w410163 : ℝ) * τ with hδ
  have w522544 : 0 < δ := by positivity
  have w619423 : ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 → w729349 m ∉ W s → δ < |∑ i, (m i : ℝ) * φ i| := by
    intro m w220255 w209920
    have hnot : m ∉ w943200 (s + 1) := by
      intro hm
      exact w209920 (hWs (Submodule.subset_span ⟨m, hm, rfl⟩))
    have hl : (θ : ℝ) ^ (s + 1) * τ < |∑ i, (m i : ℝ) * l i| := by
      by_contra hc
      push_neg at hc
      exact hnot ⟨w220255, hc⟩
    have w654911 : ∑ i, |(m i : ℝ)| ≤ 4 := by
      have e : ∑ i, |(m i : ℝ)| = ((∑ i, |m i| : ℤ) : ℝ) := by push_cast; rfl
      rw [e]; exact_mod_cast w220255
    have hdiff : |∑ i, (m i : ℝ) * l i - ∑ i, (m i : ℝ) * φ i| ≤ 4 * ((w410163 : ℝ) * τ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i, ((m i : ℝ) * l i - (m i : ℝ) * φ i)|
          ≤ ∑ i, |((m i : ℝ) * l i - (m i : ℝ) * φ i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |(m i : ℝ)| * |l i - φ i| := by
            apply Finset.sum_congr rfl; intro i _; rw [← mul_sub, abs_mul]
        _ ≤ ∑ i, |(m i : ℝ)| * ((w410163 : ℝ) * τ) := by
            apply Finset.sum_le_sum; intro i _
            exact mul_le_mul_of_nonneg_left (hlφ i) (abs_nonneg _)
        _ = (∑ i, |(m i : ℝ)|) * ((w410163 : ℝ) * τ) := by rw [Finset.sum_mul]
        _ ≤ 4 * ((w410163 : ℝ) * τ) := by
            apply mul_le_mul_of_nonneg_right w654911 (by positivity)
    have hθs : (θ : ℝ) ^ (s + 1) * τ = ((C : ℝ) + 5) * ((w410163 : ℝ) * τ) := by
      rw [w162504, hθ]; push_cast; ring
    have := abs_sub_abs_le_abs_sub (∑ i, (m i : ℝ) * l i) (∑ i, (m i : ℝ) * φ i)
    rw [hδ]
    nlinarith
  set E₀ : ℝ := ∑ i, ∑ j, |((Pm i j : ℤ) : ℝ)| with w636585
  have w160990 : 0 ≤ E₀ := by positivity
  set lam : ℝ := (4 * E₀ + 1) / δ with w605702
  have w740422 : 0 < lam := by positivity
  have w662011 : lam * δ = 4 * E₀ + 1 := by rw [w605702]; field_simp
  set q : ι → ℤ := fun j => ⌊lam * φ j⌋ with hq
  set a : ι → ℤ := d • (Pm *ᵥ q) with ha
  have hAa : ∀ k, ∑ i, (rr k i : ℝ) * (a i : ℝ) = 0 := by
    intro k
    have h1 : A *ᵥ (Pm *ᵥ q) = 0 := by rw [Matrix.mulVec_mulVec, w261986, Matrix.zero_mulVec]
    have h2 := congrFun h1 k
    have h3 : (∑ i, rr k i * (Pm *ᵥ q) i) = (A *ᵥ (Pm *ᵥ q)) k := by
      simp [Matrix.mulVec, dotProduct, hA]
    have : (∑ i, rr k i * a i : ℤ) = 0 := by
      simp only [ha, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ i, rr k i * (d * (Pm *ᵥ q) i)) = d * ∑ i, rr k i * (Pm *ᵥ q) i by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring]
      rw [h3, h2, Pi.zero_apply, mul_zero]
    exact_mod_cast this
  have w752705 : ∀ m : ι → ℤ, w729349 m ∈ W s → ∑ i, m i * a i = 0 := by
    intro m hm
    have := w806402 rr m (w065454 m hm) (fun i => (a i : ℝ)) hAa
    exact_mod_cast this
  have w610328 : (Pm.map f) *ᵥ φ = (d : ℝ) • φ := w642900 A φ w319594
  set w039537 : ι → ℝ := fun j => (q j : ℝ) - lam * φ j with hrq
  have w284620 : ∀ j, |w039537 j| ≤ 1 := by
    intro j
    have h1 := Int.floor_le (lam * φ j)
    have h2 := Int.lt_floor_add_one (lam * φ j)
    rw [hrq]
    simp only [hq]
    rw [abs_le]; constructor <;> linarith
  have hav : (fun i => (a i : ℝ)) = (d : ℝ) • (lam • ((d : ℝ) • φ) + (Pm.map f) *ᵥ w039537) := by
    have hqv : (fun j => (q j : ℝ)) = lam • φ + w039537 := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrq]; ring
    have e1 : (fun i => (a i : ℝ)) = (d : ℝ) • ((Pm.map f) *ᵥ (fun j => (q j : ℝ))) := by
      ext i
      simp [ha, Matrix.mulVec, dotProduct, hf]
    rw [e1, hqv, Matrix.mulVec_add, Matrix.mulVec_smul, w610328]
  have w997474 : ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
      (δ < ∑ i, (m i : ℝ) * φ i → 0 < ∑ i, m i * a i) ∧
      (∑ i, (m i : ℝ) * φ i < -δ → ∑ i, m i * a i < 0) := by
    intro m w220255
    set P := ∑ i, (m i : ℝ) * φ i with hP
    set err := ∑ i, (m i : ℝ) * ((Pm.map f) *ᵥ w039537) i with w032394
    have hS : ((∑ i, m i * a i : ℤ) : ℝ) = lam * (d : ℝ) ^ 2 * P + (d : ℝ) * err := by
      push_cast
      have : ∀ i, (a i : ℝ) = ((d : ℝ) • (lam • ((d : ℝ) • φ) + (Pm.map f) *ᵥ w039537)) i :=
        fun i => congrFun hav i
      simp only [this, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hP, w032394]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hmi : ∀ i, |(m i : ℝ)| ≤ 4 := by
      intro i
      have := (Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans w220255
      rw [← Int.cast_abs]; exact_mod_cast this
    have w720991 : |err| ≤ 4 * E₀ := by
      rw [w032394, w636585, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      apply mul_le_mul (hmi i) _ (abs_nonneg _) (by norm_num)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, hf, eq_intCast]
      calc |((Pm i j : ℤ) : ℝ)| * |w039537 j| ≤ |((Pm i j : ℤ) : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left (w284620 j) (abs_nonneg _)
        _ = |((Pm i j : ℤ) : ℝ)| := mul_one _
    have w469865 : |(d : ℝ)| ≤ (d : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [w110546]
    have w476890 : |(d : ℝ) * err| ≤ |(d : ℝ)| * (4 * E₀) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left w720991 (abs_nonneg _)
    have w760782 : 0 ≤ lam * (d : ℝ) ^ 2 := by positivity
    constructor
    · intro w849476
      have h1 : lam * (d : ℝ) ^ 2 * δ ≤ lam * (d : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left w849476.le w760782
      have h2 : lam * (d : ℝ) ^ 2 * δ = (d : ℝ) ^ 2 * (4 * E₀ + 1) := by rw [← w662011]; ring
      have h3 : |(d : ℝ)| * (4 * E₀ + 1) ≤ (d : ℝ) ^ 2 * (4 * E₀ + 1) :=
        mul_le_mul_of_nonneg_right w469865 (by positivity)
      have h4 := neg_abs_le ((d : ℝ) * err)
      have : (0 : ℝ) < ((∑ i, m i * a i : ℤ) : ℝ) := by rw [hS]; nlinarith
      exact_mod_cast this
    · intro w849476
      have h1 : lam * (d : ℝ) ^ 2 * P ≤ lam * (d : ℝ) ^ 2 * (-δ) := mul_le_mul_of_nonneg_left w849476.le w760782
      have h2 : lam * (d : ℝ) ^ 2 * δ = (d : ℝ) ^ 2 * (4 * E₀ + 1) := by rw [← w662011]; ring
      have h3 : |(d : ℝ)| * (4 * E₀ + 1) ≤ (d : ℝ) ^ 2 * (4 * E₀ + 1) :=
        mul_le_mul_of_nonneg_right w469865 (by positivity)
      have h4 := le_abs_self ((d : ℝ) * err)
      have : ((∑ i, m i * a i : ℤ) : ℝ) < 0 := by rw [hS]; nlinarith
      exact_mod_cast this
  refine ⟨⟨s, hs⟩, a, φ, ?_, ?_, ?_⟩
  · show 0 < K₁ * θ ^ s
    exact w059844
  · intro i
    show |l i - φ i| ≤ ((K₁ * θ ^ s : ℕ) : ℝ) * τ
    exact hlφ i
  · intro m w220255
    by_cases w209920 : w729349 m ∈ W s
    · exact ⟨fun _ => w242213 m w209920, fun h => absurd (w752705 m w209920) (ne_of_gt h)⟩
    · have hb := w619423 m w220255 w209920
      obtain ⟨hpos, hneg⟩ := w997474 m w220255
      have hCe : (C : ℝ) * ((K₁ * θ ^ s : ℕ) : ℝ) * τ ≤ δ := by
        rw [hδ]
        have : 0 ≤ (w410163 : ℝ) * τ := by positivity
        nlinarith
      refine ⟨fun h0 => ?_, fun hp => ?_⟩
      · exfalso
        rcases lt_abs.mp hb with h | h
        · have := hpos h; omega
        · have := hneg (by linarith); omega
      · rcases lt_abs.mp hb with h | h
        · show (C : ℝ) * ((K₁ * θ ^ s : ℕ) : ℝ) * τ ≤ ∑ i, (m i : ℝ) * φ i
          linarith
        · exfalso; have := hneg (by linarith); omega

end w581521.w926680
