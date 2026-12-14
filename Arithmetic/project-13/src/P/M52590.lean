import P.M61759

section

noncomputable section
namespace w439130.w966260.w930355
open w439130 w439130.w966260.Core MvPolynomial NumberField IsDedekindDomain

namespace w748466

theorem w190189 {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) : a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

theorem w568252 {L : Type} [Field L] [NumberField L] (w : w682678 L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) :
    w628036 w q a = -w628036 w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases w190189 h with rfl | rfl <;> simp
  rw [w628036, w628036, v121985, this, WithZero.log_inv, ← neg_div, v121985, v121985]
  push_cast
  rfl

theorem w239928 {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases w190189 h with rfl | rfl <;> simp

theorem w986138 {L : Type} [Field L] [NumberField L] (w : w682678 L) (y : L) {N : ℕ}
    (hN : N ≠ 0) :
    w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
      fun h => by rw [h, one_pow]⟩

theorem w194281 {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (w718680 : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b)
    (hY : J / (n + 2) ≤ Y) (w513829 : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) : J / b ≤
        s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have w277002 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have w847787 : 0 ≤ J := le_trans (by positivity) w513829
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ w277002 (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have w279962 : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left w279962 (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ w277002]
    refine le_trans ?_ w513829
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this w277002.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

theorem v748800 (hH : w757616 G) (hS : w344966 G) (hW : w811703 d G w668957) (hP : w551459)
    (hF : w331583)
    (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1) {X b s r m n : ℕ}
    (S₀ : v750023 X b s r (w913974 d x₀))
    (hsr : s + r = d) (hs : 0 < s) (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : w351061.ht x₀ / (n + 2) ≤ w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d)
    (w513829 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ w351061.ht x₀) (w422429 : Real.log X ≤ w351061.ht x₀)
    (ht : w668957 (G b) m * Real.log X ≤ w351061.ht x₀) :
    w739731 X (G b) S₀.v812463 ∨ v667774 (G (G b)) m (w351061.ht x₀) S₀.v812463 := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, w387345, hat, hgen, w557112, hfr⟩
  obtain ⟨w, H, τ, w573637, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen w557112
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, w402477⟩ := hfr w573637 hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX w387345 ht hat
    (hH X b s r d F x₀ S₀ hd hX hb w422429) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, w063764⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).val ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [w063764])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.v874003 Empty.elim S₀.v812463 ϑ (w q) (β q) =
        w401505 ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [v827334.v874003, w401505]
      refine if_congr ?_ rfl rfl
      simp only [hβ, v719381.val, w986138 _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right (q :=
          fun a => (w q).valuation L ((H q a).v929462 ζ fun i => σ i x₀) = 1)
    simp only [fun q => w568252 (w q) (q : Nat.Primes) (hph q), eps, w239928 τ w402477,
        sub_neg_eq_add]
    exact (w194281 hs (by omega) hat.card (hn.trans hG) hY w513829).trans hsum

end w748466
open w748466

end w439130.w966260.w930355

end

end

section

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
    (hx : x ∈ M * w271546 p dep K ω s) (hy : y ∈ w271546 p dep K ω t) :
        x * y ∈ M * w271546 p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact w398150 le_rfl (w062064 s t) this

theorem w500730 {ω : ι → ℝ} {M M' : Submodule K (v129527 K dep)} {s s' : ℝ} {x : v129527 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * w271546 p dep K ω s) : x ∈ M' * w271546 p dep K ω s' :=
  w398150 hM (w896042 hs) hx

theorem w375598 {ω : ι → ℝ} {M : Submodule K (v129527 K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : v129527 K dep}
    (hx : x ∈ M) : x ∈ M * w271546 p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (w860551 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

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
end w683356

theorem w444601 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : w300491 p κ (v129527 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → v129527 K fun _ : ι => n} {j : ℕ}
    {x : v129527 K fun _ : ι => n} (h1 : x ∈ w271546 p _ K 1 k) (h2 : x ∈ w271546 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w783971 p K n k r ⊔ null p K n k r τ γ U j) * w271546 p _
        K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem w304678 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k')
    (r : w300491 p κ (v129527 K fun _ : ι => n)) : w783971 p K n k r ≤ w783971 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w896042 (Nat.cast_le.2 hk)))

end w439130.w966260.w249689

end

end
