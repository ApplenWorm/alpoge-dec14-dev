module
public import P.M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w249689
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w896042 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w860551 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : v129527 K dep) ∈ w271546 p dep K ω γ := by
  have h0 : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
    simpa using w539713 (p := p) (ω := ω) (γ := 0) (Q := (0 : v129527 K dep)) (zero_mem _) 0
  exact w896042 h h0

theorem w398150 {M M' N N' : Submodule K (v129527 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : v129527 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem w062064 {ω : ι → ℝ} (γ γ' : ℝ) :
    w271546 p dep K ω γ * w271546 p dep K ω γ' ≤ w271546 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => w294710 hQ hR

theorem w413573 {ω : ι → ℝ} {M : Submodule K (v129527 K dep)} {s t : ℝ} {x y : v129527 K dep}
    (hx : x ∈ M * w271546 p dep K ω s) (hy : y ∈ w271546 p dep K ω t) : x * y ∈ M * w271546 p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact w398150 le_rfl (w062064 s t) this

theorem w500730 {ω : ι → ℝ} {M M' : Submodule K (v129527 K dep)} {s s' : ℝ} {x : v129527 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * w271546 p dep K ω s) : x ∈ M' * w271546 p dep K ω s' :=
  w398150 hM (w896042 hs) hx

theorem w375598 {ω : ι → ℝ} {M : Submodule K (v129527 K dep)} {s : ℝ} (hs : 0 ≤ s) {x : v129527 K dep}
    (hx : x ∈ M) : x ∈ M * w271546 p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (w860551 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

omit [Fact p.Prime] in
theorem w467095 {ω : ι → ℝ} (S S' : Submodule K (v129527 K dep)) {s : ℝ} {x : v129527 K dep}
    (hx : x ∈ w271546 p dep K ω s) : x ∈ (Submodule.span K {(1 : v129527 K dep)} ⊔ S ⊔ S') * w271546 p dep K ω s := by
  have h := Submodule.mul_mem_mul (Submodule.mem_sup_left (T := S') (Submodule.mem_sup_left (T := S)
    (Submodule.mem_span_singleton_self (R := K) (1 : v129527 K dep)))) hx
  rwa [one_mul] at h

theorem w256114 {N M : Submodule K (v129527 K dep)} (hNM : N ≤ M) {v a g Y : v129527 K dep}
    {k q s b : ℝ} (w573381 : v - (1 + a * g) ∈ N * w271546 p dep K 1 k) (ha : a ∈ w271546 p dep K 1 1)
    (hY : Y ∈ w271546 p dep K 1 q) (w101366 : g * Y ∈ M * w271546 p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (w649193 : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * w271546 p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact w398150 le_sup_left (w896042 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact w500730 le_sup_right hs (w413573 w101366 ha)
  · exact w500730 (hNM.trans le_sup_right) w649193 (w413573 w573381 hY)
end

section w683356
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
theorem w447310 : w683356 v u 0 none = v := rfl
theorem w736707 : w683356 v u 0 (some f) = 1 := rfl
theorem w952043 : w683356 v u 1 none = 1 := rfl
theorem w138234 : w683356 v u 1 (some f) = u f := rfl
theorem w695160 : w683356 v u 2 none = v := rfl
theorem w856224 : w683356 v u 2 (some f) = 1 := rfl
end w683356

theorem w444601 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : w300491 p κ (v129527 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → v129527 K fun _ : ι => n} {j : ℕ}
    {x : v129527 K fun _ : ι => n} (h1 : x ∈ w271546 p _ K 1 k) (h2 : x ∈ w271546 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w783971 p K n k r ⊔ null p K n k r τ γ U j) * w271546 p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem w304678 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : w300491 p κ (v129527 K fun _ : ι => n)) : w783971 p K n k r ≤ w783971 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w896042 (Nat.cast_le.2 hk)))

theorem w488786 : w737394 := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ w573381 ha hg ht hw _ hℓ w133444 w283097 w048716 hX hgh w788156
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := w304678 (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have w150152 : ∀ f, ∀ X ∈ 𝒳, ∀ B ∈ w271546 p _ K 1 k, X - u f * B ∈ w271546 p _ K 1 k →
      X - u f * B ∈ w271546 p _ K τ (γ 0) → g * (X - u f * B) ∈ w783971 p K n k r * w271546 p _ K 1 k →
      X - u f * B ∈ null p K n k' r τ γ (w683356 v u) 1 := by
    intro f X _ B _ hY w615822 w101366
    refine w444601 (j := 0) (w896042 (by linarith) hY) w615822 ?_
    rintro (_ | f')
    · rw [w447310]
      have := w256114 (b := k') le_rfl w573381 ha hY w101366 (by linarith) (by linarith) (by linarith)
      exact w500730 (sup_le (le_sup_left.trans le_sup_left) (hN.trans (le_sup_right.trans le_sup_left)))
        le_rfl this
    · rw [w736707]
      exact w467095 _ _ (w896042 (by linarith) hY)
  have w536460 : 𝒳 ≤ null p K n k' r τ γ (w683356 v u) 2 := by
    intro X w438400
    refine w444601 (j := 1) (w896042 (by linarith) (w283097 w438400)) (w048716 w438400) ?_
    rintro (_ | f)
    · rw [w952043]
      exact w467095 _ _ (w896042 (by linarith) (w283097 w438400))
    · obtain ⟨B, hB, hY, w615822, w101366⟩ := hX f X w438400
      rw [w138234]
      have e : X = u f * B + (X - u f * B) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · exact w398150 (le_sup_left.trans le_sup_left) (w896042 (by linarith))
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
      · exact w500730 le_sup_right le_rfl
          (w375598 (by linarith) (w150152 f X w438400 B hB hY w615822 w101366))
  refine w444601 (j := 2) (w896042 (by linarith) hℓ) w133444 ?_
  rintro (_ | f)
  · rw [w695160]
    have w995718 : g * ℓ ∈ (𝒳 ⊔ w783971 p K n k r ⊔ Submodule.span K {v}) * w271546 p _ K 1 (k + 1) := by
      have e : g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g := by ring
      rw [e]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact w500730 le_sup_left le_rfl (w413573 hgh ht)
      · exact w398150 le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (w294710 hg hw))
      · exact w500730 ((le_sup_right).trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul w788156 hg)
    have := w256114 (b := k') (le_sup_right.trans le_sup_left) w573381 ha hℓ w995718
      (by linarith) (by linarith) (by linarith)
    refine w500730 ?_ le_rfl this
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) (le_sup_left.trans le_sup_left))
    · exact w536460.trans le_sup_right
    · exact hN.trans (le_sup_right.trans le_sup_left)
  · rw [w856224]
    exact w467095 _ _ (w896042 (by linarith) hℓ)

end w439130.w966260.w249689
