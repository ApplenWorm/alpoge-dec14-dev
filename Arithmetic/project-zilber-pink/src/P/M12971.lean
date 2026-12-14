import P.M10274
import P.M89270
import P.M34438
import P.M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open scoped BoundedContinuousFunction
theorem w732963 : w964983.w731612 → w926680.w902960 → w870705 → w326734 → w056784 → w573523 := by
  intro w740395 w178182 w771947 w285542 w957287 η hη D₀ y₀ t₀ w469651 n
  obtain ⟨w929975, w546603, -, hA⟩ := w771947 η hη D₀ y₀ t₀ w469651 n
  obtain ⟨w809109, w575776, -, hL⟩ := w285542 D₀ y₀ t₀ w469651 n
  obtain ⟨w335936, hM⟩ := w178182 D₀ w469651.w996675.1 n
  obtain ⟨c, w970366, w916902, hc⟩ := w399838.w930260.w224045 <| show ∃ c : ℕ, w929975 ≤ c ∧ w809109 ≤ c ∧ 3 * (w929975 + (w809109 + (w335936 + n + 1)) * w929975) +
      2 * (5 ^ w929975 * 3 ^ ((w809109 + (w335936 + n + 1)) * w929975) * ((w809109 + (w335936 + n + 1)) * w929975 + 1).factorial) + 1 ≤ c from
    ⟨3 * (w929975 + (w809109 + (w335936 + n + 1)) * w929975) + 2 * (5 ^ w929975 * 3 ^ ((w809109 + (w335936 + n + 1)) * w929975) *
      ((w809109 + (w335936 + n + 1)) * w929975 + 1).factorial) + 1 + w929975 + w809109, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t w458073 hn hBC w169809 Γ Y B w086161 k k₀ N z f hk hk₀ hB w951566 hf
  have hΓ : Γ ≤ D.w499190 3 := w086161.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := w740395 D
  have w156420 : ∀ y ∈ D.X, 0 < v376252 D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have w344415 : 2 ≤ X + Y + 2 := by omega
  have w957186 : c < 2 ^ c := Nat.lt_two_pow_self
  have w327966 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left w344415 c
  have w465382 : w929975 ≤ k₀ := by omega
  have w394241 : (X + 2) ^ w809109 ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) w809109) (Nat.pow_le_pow_right (by omega) w916902)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, w930204, w427139, w136990⟩ := hL D ι X t w458073 hn hBC w169809 B k₀ w394241
  have w700520 : w380327 D Γ 1 k₀ u₀ := w430001 w930204.1 hΓ
  have hde : v426578 D ≤ n := by
    unfold v426578 w293545
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ w335936 * Y * (k₀ + k + 1) ^ v426578 D := ⟨_, rfl⟩
  try have w602661 := w399838.w930260.w588642.eq hd₀
  have w811973 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (w335936 + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ w335936 ≤ (X + Y + k + k₀ + 2) ^ w335936 := Nat.pow_le_pow_left (by omega) w335936
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ v426578 D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ w335936 * Y * (k₀ + k + 1) ^ v426578 D ≤ (X + Y + k + k₀ + 2) ^ w335936 * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (w335936 + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ w809109 := ⟨_, rfl⟩
  try have w602661 := w399838.w930260.w588642.eq hP
  have w311439 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have w714531 : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  try have w602661 := w399838.w930260.w588642.eq hκ
  have w169478 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have w690720 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ w809109 + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 w714531)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ w929975 ≤ B := by
    have := w014563 (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y w929975 w809109 (w335936 + n + 1) c (by omega) (by omega) (by omega)
      w811973 (by omega) hc hB w690720
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → w295602 D.n ℝ → ℂ), (∀ i, w380327 D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F w458073 hn hBC w086161 h1 h2
  have w630199 : ∀ a, w457959 D (w039537 ι y₀) t η Γ B (B ^ c) k (w116954 f a) := fun a => w839546 (fun j => (hf j).1) a
  have w392808 : ∀ a, w457959 D (w039537 ι y₀) t η Γ B (B ^ w929975) k (w116954 f a) :=
    fun a => w670574 (w630199 a) (Nat.pow_le_pow_right hB1 w970366)
  have w649543 : ∀ j i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold w334057 v783589 at this; exact this
  have w881072 : ∀ a i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D k (w116954 f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => w052067 a (fun j => f j i l) y (fun j => w649543 j i l hl y hy)
  have w699674 : ∀ a i l y, w925012 D B (t i) l → y ∈ w409063 D (w093127 l) → w380327 D Γ l k (w116954 f a i l) := by
    intro a i l y hl hy
    have h := w630199 a
    unfold w457959 v783589 at h
    unfold w380327
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [w245482 hcomm] at e
  have w800715 : ∀ a i l y, w925012 D B (t i) l → y ∈ w409063 D (w093127 l) → ∀ M : ℝ,
      (∀ y' ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * w116954 f a i l) y' ≤ M) →
        w225675 D k (w116954 f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have w713276 : (w225675 D k (w116954 f a i l) '' w409063 D (w093127 l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (w225675 D k (w116954 f a i l) '' w409063 D (w093127 l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact w881072 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (w136990 Γ Y k (w116954 f a i l) _ i l w086161 hl (w699674 a i l y hl hy)).2 hk
      (isLUB_csSup w713276 hbdd)
    calc w225675 D k (w116954 f a i l) y ≤ sSup (w225675 D k (w116954 f a i l) '' w409063 D (w093127 l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le
  have hgb : ∀ j (p : w064103 D t B), ‖w334155 (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [w636952]
    show w225675 D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [w107662]
    have a1 := w427139 _ (w711327 p.2.2)
    have a2 := w649543 j _ _ p.2.1 _ p.2.2
    have a3 := w934189 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have w560602 := w934189 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (w064103 D t B →ᵇ ℂ),
      g = fun j => w740398 (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have w043565 : ∀ (a : Fin (N + 1) → ℂ) (p : w064103 D t B),
      (∑ j, a j • g j) p = w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, w886402, w334155, w116954, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (w064103 D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, w380327 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = w334155 (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', w120244 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold w334155; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, w599780, fun p => by simp [w334155]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, w953808 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold w334155; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have w264864 : ∀ φ, φ ∈ V ↔ ∃ w, w380327 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = w334155 (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have w910138 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, w380327 D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : w064103 D t B →ᵇ ℂ) p = w334155 (k₀ + k) (fun _ _ => w) p := fun φ => (w264864 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : w064103 D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(v376252 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold w334155; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (w711327 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => w951566.2 _ (hW φ).1
    choose b hb using hb
    have w058752 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := w058752.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (w064103 D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have w018976 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have w723505 : ∀ i l y, w925012 D B (t i) l → y ∈ w409063 D (w093127 l) → w225675 D k (w116954 f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply w800715 a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (w124925 i l y' hl hy')
      rw [w043565, w636952] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have w102386 : ∀ i l, w116954 f a i l = (m : ℂ) • w116954 f a' i l := by
      intro i l; funext y
      have w211676 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [w116954, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have w618577 : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have w457640 : w334057 D t B k (w116954 f a') 1 := by
      unfold w334057 v783589; intro i l hl y hy
      have h1 := w723505 i l y hl hy
      rw [w102386, w134183, w618577] at h1
      nlinarith [w934189 D k (w116954 f a' i l) y]
    obtain ⟨v', hv', w876626⟩ := hA D ι X t w458073 hn hBC w169809 Γ Y B w086161 k k₀ κ (w116954 f a') u₀ w465382 hBA (w392808 a')
      w457640 w700520 w427139
    unfold w334057 v783589 at w876626
    have w347896 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : w064103 D t B, ‖w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p -
        w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (w102386 p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p - w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * w334155 (k₀ + k) (fun i l => u₀ * w116954 f a' i l - v') p := by
        unfold w334155
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(v376252 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, w618577, w636952]
      exact mul_le_mul_of_nonneg_left (w876626 _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : w064103 D t B, ‖w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [w043565] at h2
      have h3 := norm_sub_norm_le (w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p)
        (w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (w334155 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (w334155 (k₀ + k) (fun i l => u₀ * w116954 f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨w740398 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (w264864 _).mpr ⟨(m : ℂ) • v', w953808 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - w740398 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, w886402, w043565]
      exact hdiff p
    have w070265 : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have w469865 : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have w703382 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log w469865, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - w740398 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul w070265 hnorm (norm_nonneg _) w469865.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left w703382 w469865.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ w469865.ne', one_mul]
  have w126757 := w957287 (w064103 D t B →ᵇ ℂ) U V (min N d₀) w910138 w018976
  have w578199 : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have w382661 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := w382661.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans w126757
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp w578199
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold v783589
  intro i l hl y hy
  have w579418 : ∀ y' ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * w116954 f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (w124925 i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [w043565] at h1
    have h2 := w636952 (k₀ + k) (fun i l => u₀ * w116954 f a i l) (w124925 i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := w800715 a i l y hl hy 0 w579418
  rw [mul_zero] at h1
  have h2 : w225675 D k (w116954 f a i l) y = 0 := le_antisymm h1 (w934189 _ _ _ _)
  unfold w225675 at h2
  have hsq : 0 < √(v376252 D y ^ k) := Real.sqrt_pos.mpr (pow_pos (w156420 y (w711327 hy)) k)
  have h3 : ‖w116954 f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [w116954, Finset.sum_apply] using h3
end w581521.w569026
