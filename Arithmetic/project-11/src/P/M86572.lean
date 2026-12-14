import P.M69338

noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

section w597018

variable {σ : Type} {p : ℕ} [Fact p.Prime] {dep : σ → ℕ} {K : Type} [CommRing K]

private theorem w282860 {Q : v129527 K dep} {γ γ' : ℝ} (h : Q ∈ w271546 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ w271546 p dep K 1 γ' :=
  (w606670 (p := p)).2 fun a ha => ((w606670 (p := p)).1 h a ha).trans hγ

private theorem w504994 : (1 : v129527 K dep) ∈ w271546 p dep K 1 0 := by
  simpa using w539713 (p := p) (ω := 1) (γ := 0) (Q := (0 : v129527 K dep)) (zero_mem _) 0

private theorem w198412 {S T C V : v129527 K dep} (hS : S ∈ w271546 p dep K 1 1)
    (hT : T ∈ w271546 p dep K 1 1) (hC : C ∈ w271546 p dep K 1 1) (hV : V ∈ w271546 p dep K 1 1) (a G : ℕ) :
    ∃ α β : v129527 K dep, α ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ w271546 p dep K 1 2 := w282860 (w294710 hS hT) (by norm_num)
  have w634210 : C * V ∈ w271546 p dep K 1 2 := w282860 (w294710 hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST w634210
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, w282860 (w539713 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, w282860 (w539713 hx (a + 1)) (by push_cast; linarith),
        by simp⟩
    | succ G w997838 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, w791227, e₂⟩ := w997838
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂,
        Submodule.add_mem _ (w282860 (w294710 hS hα₁) ?_)
          (w282860 (w294710 w634210 hα₂) ?_),
        Submodule.add_mem _ (w282860 (w294710 hST hβ₁) ?_)
          (w282860 (w294710 hC w791227) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a + (G + 1) = a + G + 1 by omega] at e₁
      rw [show a + 1 + G = a + G + 1 by omega] at e₂
      rw [show a + 1 + (G + 1) = a + G + 1 + 1 by omega]
      linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem w080378 {B : v129527 K dep} (hB : B ∈ w271546 p dep K 1 2) (N : ℕ) :
    ∃ γ : v129527 K dep, γ ∈ w271546 p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ w271546 p dep K 1 2 :=
    Submodule.add_mem _ (w282860 w504994 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (w282860 hγ (by push_cast; linarith))
      (w282860 (w539713 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem w412624 {S T C V : v129527 K dep} (hS : S ∈ w271546 p dep K 1 1)
    (hT : T ∈ w271546 p dep K 1 1) (hC : C ∈ w271546 p dep K 1 1) (hV : V ∈ w271546 p dep K 1 1) (a G : ℕ) :
    ∃ α β γ : v129527 K dep, α ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧ γ ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      1 = T ^ a * α + V ^ G * β + (S * T + C * V - 1) * γ := by
  have hB : S * T + C * V - 1 ∈ w271546 p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (w282860 (w294710 hS hT) (by norm_num))
      (w282860 (w294710 hC hV) (by norm_num))) (w282860 w504994 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := w198412 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := w080378 hB (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (w282860 hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁ - e₂

private theorem w738190 (K : Type) [Field K] [CharP K p] (n : ℕ)
    (P : MvPolynomial σ ℤ) :
    ((aeval (w317477 p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      w199037 p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  have : CharP (v129527 K fun _ : σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (v129527 K fun _ : σ => n) p := ExpChar.prime Fact.out
  have h : (w199037 p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (v129527 K fun _ : σ => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (w317477 p (fun _ : σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, w199037]
      rfl
  exact (RingHom.congr_fun h P).symm

private theorem w540637 {n : ℕ} (hn : 0 < n) (v : v973332 fun _ : σ => n)
    (w573381 : v.1.2 = 0) : v957260 p 1 (Finsupp.single v (p ^ (n - 1))) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_single, Pi.one_apply, one_mul, w269440, w573381, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [Fact p.Prime] in
private theorem v863265 [Nontrivial K] {n : ℕ} (v : v973332 fun _ : σ => n) :
    (X v ^ p ^ (n - 1) : v129527 K fun _ : σ => n).support = {Finsupp.single v (p ^ (n - 1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]

private theorem w250219 [Nontrivial K] {n : ℕ} (hn : 0 < n)
    (v : v973332 fun _ : σ => n) (w573381 : v.1.2 = 0) :
    (X v ^ p ^ (n - 1) : v129527 K fun _ : σ => n) ∈ w271546 p (fun _ : σ => n) K 1 1 :=
  (w606670 (p := p)).2 fun b hb => by
    rw [v863265, Finset.mem_singleton] at hb
    rw [hb, w540637 hn v w573381]

end w597018

variable {ι κ φ : Type} {n s k : ℕ}

theorem w731629 (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : w866719 κ φ s) :
    ((w362266 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      w199037 p _ (w080701.w702044 p) (MvPolynomial.map (Int.castRingHom _)
        (w290052 n k τ ρ u i)) :=
  w738190 _ n _

theorem w962051 (hn : 0 < n) (hk : 1 ≤ k) (τ : ι → ℝ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
    (i : w866719 κ φ s) :
    ((w362266 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈
      w439130.w783971 p (w080701.w702044 p) n (w871630 k) (w362266 (s := s) p n k τ ρ u) :=
          by
  let v : v973332 fun _ : w866719 κ φ s => n := ⟨(i, 0), hn⟩
  have w795580 := w540637 (p := p) hn v rfl
  have hsupp := v863265 (p := p) (K := w080701.w702044 p) v
  have hk' : (1 : ℝ) ≤ w871630 k := by
    unfold w871630
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨(w910113 (p := p)).2 ?_,
    (w606670 (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, w795580]
  · simpa [hsupp, w795580] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

theorem w481887 (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ) (a G : ℕ) :
    ∃ α β γ : v129527 (w080701.w702044 p) (fun _ : w443265 ι φ s => n),
      α ∈ w271546 p _ _ 1 (2 * (a + G)) ∧ β ∈ w271546 p _ _ 1 (2 * (a + G)) ∧
      γ ∈ w271546 p _ _ 1 (2 * (a + G)) ∧
      1 = w860427 p _ n hn ^ a * α + w199037 p _ _ (X (w829441 j f 0)) ^ G * β +
        ((w362266 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1)
          * γ := by
  have : CharP (v129527 (w080701.w702044 p) fun _ : w443265 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (w080701.w702044 p)) p
  have : ExpChar (v129527 (w080701.w702044 p) fun _ : w443265 ι φ s => n) p := ExpChar.prime Fact.out
  have hc : ∀ l, (w317477 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p) l).coeff 0 =
      X (σ := v973332 fun _ : w443265 ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [w317477, hn]
  let x : w443265 ι φ s → v129527 (w080701.w702044 p) fun _ : w443265 ι φ s => n :=
    fun l => (w317477 p _ (w080701.w702044 p) l).coeff 0 ^ p ^ (n - 1)
  have hx : ∀ l, x l ∈ w271546 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p) 1 1 := fun l => by
    simp only [x, hc]
    exact w250219 hn _ rfl
  have hB : ((w362266 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (w829441 j f 2) * x w189267 + x (w829441 j f 3) * x (w829441 j f 0) - 1 := by
    change (WittVector.constantCoeff (aeval (w317477 p _ (w080701.w702044 p))
      (X (w829441 j f 2) * X w189267 + X (w829441 j f 3) * X (w829441 j f 0) - 1 :
        MvPolynomial (w443265 ι φ s) ℤ))) ^ p ^ (n - 1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT : w860427 p _ n hn = x w189267 := by
    rw [show x w189267 = _ from congrArg (· ^ p ^ (n - 1)) (hc w189267)]
    rfl
  have hV : w199037 p _ (w080701.w702044 p) (X (w829441 j f 0)) = x (w829441 j f 0) := by
    simp only [w199037, aeval_X, x]
  rw [hV, hB, hT]
  exact w412624 (hx _) (hx _) (hx _) (hx _) a G

end w403962.w089526
