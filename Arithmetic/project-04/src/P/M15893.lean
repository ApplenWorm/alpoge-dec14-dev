import P.M97399
set_option autoImplicit false

namespace w740347.w196953.v129527


theorem w023188 {K L : Type} [Field K] [Field L] (α : K →+* L) (c : K) (g : L) :
    w081230 α (α c * g) = c * w081230 α g := by
  letI := α.toAlgebra
  show Algebra.trace K L (α c * g) = c * Algebra.trace K L g
  rw [show α c * g = c • g from (Algebra.smul_def c g).symm, LinearMap.map_smul, smul_eq_mul]

theorem w067832 {A M : Type} [Ring A] [AddCommGroup M] [Module A M] (B : Submodule A M) [IsNoetherian A B]
    (f : ℕ → Submodule A M) (hf : Monotone f) (hB : ∀ n, f n ≤ B) : ∃ n, ∀ m, n ≤ m → f m = f n := by
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance)
    ⟨fun n => (f n).comap B.subtype, fun i j hij => Submodule.comap_mono (hf hij)⟩
  refine ⟨n, fun m hm => ?_⟩
  have e0 : (f n).comap B.subtype = (f m).comap B.subtype := hn m hm
  have e1 := congrArg (Submodule.map B.subtype) e0
  rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.mpr (hB n), inf_eq_right.mpr (hB m)] at e1
  exact e1.symm

section
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R]

theorem w020603 (V : Submodule Ω R) (F : ℕ → Submodule Ω R) (c : ℕ) (hF : ∀ a, c ≤ a → V * F a ≤ F (a + 1)) :
    ∀ j b, c ≤ b → V ^ j * F b ≤ F (b + j) := by
  intro j
  induction j with
  | zero => intro b _; simp
  | succ j ih =>
    intro b hb
    rw [pow_succ, mul_assoc]
    calc V ^ j * (V * F b) ≤ V ^ j * F (b + 1) := mul_le_mul' le_rfl (hF b hb)
      _ ≤ F (b + 1 + j) := ih (b + 1) (by omega)
      _ = F (b + (j + 1)) := by rw [show b + 1 + j = b + (j + 1) by omega]

noncomputable def w875782 (V : Submodule Ω R) (F : ℕ → Submodule Ω R) (c k m : ℕ) : Submodule Ω R :=
  if m ≤ k then (if c ≤ m then F m else ⊥) else V ^ (m - k) * F k

theorem w117454 (V : Submodule Ω R) (F : ℕ → Submodule Ω R) (c k : ℕ) (hF : ∀ a, c ≤ a → V * F a ≤ F (a + 1))
    (i j : ℕ) : V ^ i * w875782 V F c k j ≤ w875782 V F c k (i + j) := by
  have w462571 := w020603 V F c hF
  unfold w875782
  by_cases hj : j ≤ k
  · by_cases hcj : c ≤ j
    · rw [if_pos hj, if_pos hcj]
      by_cases hij : i + j ≤ k
      · rw [if_pos hij, if_pos (show c ≤ i + j by omega)]
        have := w462571 i j hcj
        rwa [Nat.add_comm j i] at this
      · rw [if_neg hij]
        calc V ^ i * F j = V ^ (i + j - k) * (V ^ (k - j) * F j) := by
              rw [← mul_assoc, ← pow_add, show i + j - k + (k - j) = i by omega]
          _ ≤ V ^ (i + j - k) * F k := mul_le_mul' le_rfl (by
              have := w462571 (k - j) j hcj
              rwa [show j + (k - j) = k by omega] at this)
    · rw [if_pos hj, if_neg hcj, Submodule.mul_bot]; exact bot_le
  · rw [if_neg hj, if_neg (show ¬ (i + j ≤ k) by omega)]
    exact le_of_eq (by rw [← mul_assoc, ← pow_add, show i + (j - k) = i + j - k by omega])

noncomputable def w780695 (A : Type) [Semiring A] [Module A (Polynomial R)] (F : ℕ → Submodule Ω R) (c k : ℕ) :
    Submodule A (Polynomial R) :=
  Submodule.span A {f | ∃ a, c ≤ a ∧ a ≤ k ∧ ∃ g ∈ F a, f = Polynomial.C g * Polynomial.X ^ a}

end


section
variable {ν : w536022} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]

theorem w417838 (S : w224615 ν Ω Y R) (a : ℕ) : S.E 0 a = S.V ^ (a - (ν.κ + 1)) := rfl
theorem w372983 (S : w224615 ν Ω Y R) (n a : ℕ) :
    S.E (n + 1) a = S.V ^ (a - (ν.κ + 1)) ⊔ (S.E n (a * ν.δ)).map (S.T a) := rfl

theorem w119471 (S : w224615 ν Ω Y R) (n : ℕ) : ∀ a, S.E n a ≤ S.E (n + 1) a := by
  induction n with
  | zero => intro a; rw [w372983, w417838]; exact le_sup_left
  | succ n ih => intro a; rw [w372983, w372983]; exact sup_le_sup_left (Submodule.map_mono (ih _)) _

theorem w640454 (S : w224615 ν Ω Y R) {k : Type} [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] (h : S.v364617 k)
    (v g : R) : S.τ (S.φ v * g) = v * S.τ g := by
  obtain ⟨-, -, D, -, -, hτ⟩ := h.fr
  rw [hτ, hτ, mul_div_assoc]
  exact w023188 (S.φ : R →+* R) v _

theorem w267733 (S : w224615 ν Ω Y R) (v : R) (w573381 : v ∈ S.V) : S.lam * S.φ v ∈ S.w760416 := by
  have hv' : v ∈ Submodule.span Ω (Set.range S.x) := w573381
  clear w573381
  induction hv' using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem w770843 (S : w224615 ν Ω Y R) {k : Type} [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] (h : S.v364617 k)
    (a : ℕ) (X : Submodule Ω R) : S.V * X.map (S.T a) ≤ (S.V ^ ν.δ * X).map (S.T (a + 1)) := by
  rw [Submodule.mul_le]
  rintro v w573381 _ ⟨g, hg, rfl⟩
  refine Submodule.mem_map.mpr ⟨S.lam * S.φ v * g, Submodule.mul_mem_mul (h.w455305.2.2.1 (w267733 S v w573381)) hg, ?_⟩
  simp only [w224615.T, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [← w640454 S h]
  congr 1
  calc S.lam⁻¹ ^ (a + 1) * (S.lam * S.φ v * g) = (S.lam⁻¹ * S.lam) * (S.φ v * (S.lam⁻¹ ^ a * g)) := by ring
    _ = S.φ v * (S.lam⁻¹ ^ a * g) := by rw [inv_mul_cancel₀ h.w455305.1, one_mul]

theorem w582800 (S : w224615 ν Ω Y R) {k : Type} [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] (h : S.v364617 k)
    (n : ℕ) : ∀ a, ν.κ + 1 ≤ a → S.V * S.E n a ≤ S.E n (a + 1) := by
  induction n with
  | zero =>
    intro a ha
    rw [w417838, w417838, ← pow_succ']
    exact le_of_eq (by congr 1; omega)
  | succ n ih =>
    intro a ha
    rw [w372983, w372983, Submodule.mul_sup]
    apply sup_le_sup
    · rw [← pow_succ']
      exact le_of_eq (by congr 1; omega)
    · refine (w770843 S h a _).trans (Submodule.map_mono ?_)
      have h2 : 2 ≤ ν.δ := h.two
      have hb : ν.κ + 1 ≤ a * ν.δ := by nlinarith
      have := w020603 S.V (fun b => S.E n b) (ν.κ + 1) ih ν.δ (a * ν.δ) hb
      rwa [show a * ν.δ + ν.δ = (a + 1) * ν.δ by ring] at this

noncomputable def w142446 (S : w224615 ν Ω Y R) : MvPolynomial (Fin (ν.M + 1)) Ω →ₐ[Ω] Polynomial R :=
  MvPolynomial.aeval fun i => Polynomial.C (S.x i) * Polynomial.X

theorem w638464 (S : w224615 ν Ω Y R) (r : MvPolynomial (Fin (ν.M + 1)) Ω) :
    ∀ i, (w142446 S r).coeff i ∈ S.V ^ i := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    intro i
    rw [w142446, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with hi
    · subst hi; rw [pow_zero]; exact Submodule.algebraMap_mem _
    · exact zero_mem _
  | add p q hp hq => intro i; rw [map_add, Polynomial.coeff_add]; exact add_mem (hp i) (hq i)
  | mul_X p j hp =>
    intro i
    have hX : w142446 S (MvPolynomial.X j) = Polynomial.C (S.x j) * Polynomial.X := MvPolynomial.aeval_X _ _
    rw [map_mul, hX, ← mul_assoc]
    cases i with
    | zero => rw [Polynomial.coeff_mul_X_zero]; exact zero_mem _
    | succ i =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, pow_succ]
      exact Submodule.mul_mem_mul (hp i) (Submodule.subset_span ⟨j, rfl⟩)


theorem w501850 (S : w224615 ν Ω Y R) [Module (MvPolynomial (Fin (ν.M + 1)) Ω) (Polynomial R)]
    (w387345 : ∀ (r : MvPolynomial (Fin (ν.M + 1)) Ω) (f : Polynomial R), r • f = w142446 S r * f)
    (F : ℕ → Submodule Ω R) (c k : ℕ) (hF : ∀ a, c ≤ a → S.V * F a ≤ F (a + 1)) (f : Polynomial R)
    (hf : f ∈ w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F c k) : f.coeff (k + 1) ∈ S.V * F k := by
  have key : ∀ m, f.coeff m ∈ w875782 S.V F c k m := by
    unfold w780695 at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, hca, hak, g, hg, rfl⟩ := hx
      intro m
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hm
      · subst hm; unfold w875782; rw [if_pos hak, if_pos hca]; exact hg
      · exact zero_mem _
    | zero => intro m; rw [Polynomial.coeff_zero]; exact zero_mem _
    | add x y _ _ hx hy => intro m; rw [Polynomial.coeff_add]; exact add_mem (hx m) (hy m)
    | smul r x _ hx =>
      intro m
      rw [w387345, Polynomial.coeff_mul]
      refine Submodule.sum_mem _ fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← hp]
      exact w117454 S.V F c k hF p.1 p.2 (Submodule.mul_mem_mul (w638464 S r p.1) (hx p.2))
  have := key (k + 1)
  unfold w875782 at this
  rwa [if_neg (show ¬ (k + 1 ≤ k) by omega), Nat.add_sub_cancel_left, pow_one] at this


theorem w394244 {k : Type} [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] (S : w224615 ν Ω Y R) (h : S.v364617 k)
    (e : ℕ) (Δ : R) (m : Δ ∈ S.V ^ e) (z : Δ ≠ 0)
    (b : ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1))) :
    ∃ a n e, S.v359527 a n e ∧ S.v359527 (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a := by
  have hV : S.V.FG := Submodule.fg_span (Set.finite_range _)
  have hst : ∀ a, ∃ N, ν.κ + 1 ≤ a → ∀ n, N ≤ n → S.E n a = S.E N a := by
    intro a
    by_cases ha : ν.κ + 1 ≤ a
    · have hB : ((S.V ^ (e + a - (ν.κ + 1))).map (LinearMap.mulLeft Ω Δ⁻¹)).FG := (hV.pow _).map _
      haveI := isNoetherian_of_fg_of_noetherian _ hB
      obtain ⟨N, hN⟩ := w067832 ((S.V ^ (e + a - (ν.κ + 1))).map (LinearMap.mulLeft Ω Δ⁻¹))
        (fun n => S.E n a) (monotone_nat_of_le_succ fun n => w119471 S n a)
        (fun n g hg => Submodule.mem_map.mpr ⟨Δ * g, b n a ha g hg, by simp [z]⟩)
      exact ⟨N, fun _ n hn => hN n hn⟩
    · exact ⟨0, fun h' => absurd h' ha⟩
  choose Nf w945698 using hst
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Submodule Ω R, ∀ a, F a = S.E (Nf a) a := ⟨_, fun _ => rfl⟩
  have hEF : ∀ a, ν.κ + 1 ≤ a → ∀ n, S.E n a ≤ F a := by
    intro a ha n
    rw [hF]
    rcases le_total n (Nf a) with hn | hn
    · exact (monotone_nat_of_le_succ fun n => w119471 S n a) hn
    · exact (w945698 a ha n hn).le
  have w737560 : ∀ a, ν.κ + 1 ≤ a → S.V * F a ≤ F (a + 1) := by
    intro a ha
    have e1 : S.E (max (Nf a) (Nf (a + 1))) a = F a := (w945698 a ha _ (le_max_left _ _)).trans (hF a).symm
    rw [← e1]
    exact (w582800 S h _ a ha).trans (hEF (a + 1) (by omega) _)
  obtain ⟨s, hs⟩ := hV.pow e
  letI : Algebra (MvPolynomial (Fin (ν.M + 1)) Ω) (Polynomial R) := (w142446 S).toRingHom.toAlgebra
  have w387345 : ∀ (r : MvPolynomial (Fin (ν.M + 1)) Ω) (f : Polynomial R), r • f = w142446 S r * f :=
    fun r f => rfl
  obtain ⟨M0, w390761⟩ : ∃ M0 : Submodule (MvPolynomial (Fin (ν.M + 1)) Ω) (Polynomial R),
      M0 = Submodule.span _ ((fun w => Polynomial.C (Δ⁻¹ * w) * Polynomial.X ^ (ν.κ + 1)) '' (s : Set R)) :=
    ⟨_, rfl⟩
  have w847281 : M0.FG := by rw [w390761]; exact Submodule.fg_span ((s.finite_toSet).image _)
  have w034485 : ∀ v ∈ S.V, ∀ f ∈ M0, Polynomial.C v * Polynomial.X * f ∈ M0 := by
    intro v w573381 f hf
    have hv' : v ∈ Submodule.span Ω (Set.range S.x) := w573381
    clear w573381
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have : Polynomial.C (S.x i) * Polynomial.X * f = (MvPolynomial.X i : MvPolynomial (Fin (ν.M + 1)) Ω) • f := by
        rw [w387345, show w142446 S (MvPolynomial.X i) = Polynomial.C (S.x i) * Polynomial.X from MvPolynomial.aeval_X _ _]
      rw [this]; exact M0.smul_mem _ hf
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_mul, add_mul]; exact add_mem hx hy
    | smul a x _ hx =>
      have : Polynomial.C (a • x) * Polynomial.X * f =
          (MvPolynomial.C a : MvPolynomial (Fin (ν.M + 1)) Ω) • (Polynomial.C x * Polynomial.X * f) := by
        rw [w387345, w142446, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Algebra.smul_def, Polynomial.C_mul]; ring
      rw [this]; exact M0.smul_mem _ hx


  have w326255 : ∀ j, ∀ w ∈ S.V ^ (e + j), Polynomial.C (Δ⁻¹ * w) * Polynomial.X ^ (ν.κ + 1 + j) ∈ M0 := by
    intro j
    induction j with
    | zero =>
      intro w hw
      rw [add_zero] at hw ⊢
      rw [← hs] at hw
      induction hw using Submodule.span_induction with
      | mem x hx => rw [w390761]; exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, map_add, add_mul]; exact add_mem hx hy
      | smul a x _ hx =>
        have : Polynomial.C (Δ⁻¹ * (a • x)) * Polynomial.X ^ (ν.κ + 1) =
            (MvPolynomial.C a : MvPolynomial (Fin (ν.M + 1)) Ω) • (Polynomial.C (Δ⁻¹ * x) * Polynomial.X ^ (ν.κ + 1)) := by
          rw [w387345, w142446, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Algebra.smul_def]
          simp only [Polynomial.C_mul]; ring
        rw [this]; exact M0.smul_mem _ hx
    | succ j ih =>
      intro w hw
      rw [show e + (j + 1) = e + j + 1 by omega, pow_succ'] at hw
      induction hw using Submodule.mul_induction_on' with
      | mem_mul_mem v w573381 u hu =>
        have := w034485 v w573381 _ (ih u hu)
        convert this using 1
        rw [show ν.κ + 1 + (j + 1) = ν.κ + 1 + j + 1 by omega, pow_succ]
        simp only [Polynomial.C_mul]; ring
      | add x _ y _ hx hy => rw [mul_add, map_add, add_mul]; exact add_mem hx hy
  have w432384 : Monotone (fun k => w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F (ν.κ + 1) k) := by
    intro k k' hkk'
    show w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F (ν.κ + 1) k ≤ w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F (ν.κ + 1) k'
    unfold w780695
    refine Submodule.span_mono ?_
    rintro f ⟨a, h1, h2, g, hg, hfg⟩
    exact ⟨a, h1, h2.trans hkk', g, hg, hfg⟩
  have w729679 : ∀ k, w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F (ν.κ + 1) k ≤ M0 := by
    intro k
    unfold w780695
    refine Submodule.span_le.mpr ?_
    rintro f ⟨a, hca, _, g, hg, rfl⟩
    have hg' : Δ * g ∈ S.V ^ (e + (a - (ν.κ + 1))) := by
      rw [show e + (a - (ν.κ + 1)) = e + a - (ν.κ + 1) by omega]
      rw [hF] at hg
      exact b _ a hca g hg
    have := w326255 (a - (ν.κ + 1)) _ hg'
    rwa [inv_mul_cancel_left₀ z, show ν.κ + 1 + (a - (ν.κ + 1)) = a by omega] at this
  haveI : IsNoetherian (MvPolynomial (Fin (ν.M + 1)) Ω) M0 := isNoetherian_of_fg_of_noetherian _ w847281
  obtain ⟨w456038, w578897⟩ := w067832 M0 _ w432384 w729679


  have w532320 : ∀ a, ν.κ + 1 ≤ a → w456038 ≤ a → F (a + 1) = S.V * F a := by
    intro a ha hka
    refine le_antisymm (fun g hg => ?_) (w737560 a ha)
    have e1 : w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F (ν.κ + 1) a =
        w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F (ν.κ + 1) w456038 := w578897 a hka
    have e2 : w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F (ν.κ + 1) (a + 1) =
        w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F (ν.κ + 1) w456038 := w578897 (a + 1) (by omega)
    have h1 : Polynomial.C g * Polynomial.X ^ (a + 1) ∈ w780695 (MvPolynomial (Fin (ν.M + 1)) Ω) F (ν.κ + 1) a := by
      rw [e1, ← e2]
      unfold w780695
      exact Submodule.subset_span ⟨a + 1, by omega, le_rfl, g, hg, rfl⟩
    have := w501850 S w387345 F (ν.κ + 1) a w737560 _ h1
    rwa [Polynomial.coeff_C_mul_X_pow, if_pos rfl] at this
  have w504469 : ∀ a', ν.κ + 1 ≤ a' → w456038 ≤ a' → ∀ j, F (a' + j) = S.V ^ j * F a' := by
    intro a' ha' hk' j
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, w532320 (a' + j) (by omega) (by omega), ih, ← mul_assoc, ← pow_succ']
  obtain ⟨a, ha, hka⟩ : ∃ a, ν.κ + 1 ≤ a ∧ w456038 ≤ a := ⟨max w456038 (ν.κ + 1), le_max_right _ _, le_max_left _ _⟩
  obtain ⟨n, hn1, hn2⟩ : ∃ n, Nf a ≤ n ∧ Nf (a + 1) ≤ n := ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  have w686179 : S.E n a = F a := (w945698 a ha n hn1).trans (hF a).symm
  have w861542 : S.E n (a + 1) = F (a + 1) := (w945698 (a + 1) (by omega) n hn2).trans (hF (a + 1)).symm
  have w544542 : ∀ a', ν.κ + 1 ≤ a' → w456038 ≤ a' → S.E n a' = F a' → S.v359527 a' n e := by
    intro a' ha' hk' hE
    refine ⟨ha', fun j _ => ?_, ⟨Δ, m, z, b n a' ha'⟩⟩
    have h3 : a' ≤ (a' + j) * ν.δ := by have := h.two; nlinarith
    have hp : S.V ^ ((a' + j) * ν.δ - a') * S.E n a' ≤ S.E n ((a' + j) * ν.δ) := by
      have := w020603 S.V (fun b => S.E n b) (ν.κ + 1) (fun b hb => w582800 S h n b hb)
        ((a' + j) * ν.δ - a') a' ha'
      rwa [show a' + ((a' + j) * ν.δ - a') = (a' + j) * ν.δ by omega] at this
    calc (S.V ^ ((a' + j) * ν.δ - a') * S.E n a').map (S.T (a' + j))
        ≤ (S.E n ((a' + j) * ν.δ)).map (S.T (a' + j)) := Submodule.map_mono hp
      _ ≤ S.E (n + 1) (a' + j) := by rw [w372983]; exact le_sup_right
      _ ≤ F (a' + j) := hEF (a' + j) (by omega) (n + 1)
      _ = S.V ^ j * F a' := w504469 a' ha' hk' j
      _ = S.V ^ j * S.E n a' := by rw [hE]
  refine ⟨a, n, e, w544542 a ha hka w686179, w544542 (a + 1) (by omega) (by omega) w861542, ?_⟩
  rw [w686179, w861542]
  exact w532320 a ha hka

end

end w740347.w196953.v129527
