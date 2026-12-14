import P.M47063

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959

abbrev w203952 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev w464163 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def w751433 (z : ι → R) (U V : Fin s → R) : w203952 ι s → R := Sum.elim z (Sum.elim U V)

def w170455 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : w464163 κ s →
    MvPolynomial (w203952 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def w903972 (u : ℕ → ι) (s : ℕ) : ℕ → w203952 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def w418742 (τ : ι → ℝ) : w203952 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def w368313 (k : ℕ) : ℕ := 8 * k ^ 2

def w281795 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)

def w961176 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, w281795 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * w281795 F * c

def w385978 (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    v129527 K (fun _ : ι => n) →ₐ[K] v129527 K (fun _ : ι' => n) :=
  rename fun v : v973332 (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : v973332 (fun _ : ι' => n))

end w439130.w906888.w735106.v105787

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 MvPolynomial NumberField v896959

def w302264 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F)
      (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, w281795 F * N w ≤ w u ∧ w u ≤ 3 * w281795 F * N w

def w589692 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ w961176 (u * v) (Real.exp (w370835 u))

def w646504 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ w281795 F * c →
      w961176 x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * w281795 F * c ∧
    Real.log (w281795 F * c) ≤ w370835 x ∧ w370835 x ≤ Real.log (3 * w281795 F * c)

def w066695 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ w370835 u ≤ w370835 U ∧
    w168457 U ≤ w168457 u + Real.log (9 * w281795 F) ∧ w168457 V ≤ w168457 u + Real.log (9 * w281795 F) ∧
    w168457 M ≤ Real.log (9 * w281795 F ^ 2) ∧ w370835 M ≤ Real.log (9 * w281795 F ^ 2)

end w439130.w906888.w735106.v105787

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

def w704695 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : v129527 K (fun _ : ν => n) →ₐ[K] v129527 K (fun _ : ν' => n)) (r : w300491 p κ (v129527 K fun _ : ν => n))
    (r' : w300491 p κ' (v129527 K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → v129527 K fun _ : ν => n) (U' : ℕ → φ → v129527 K fun _ : ν' => n),
    (w271546 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ w271546 p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (w271546 p (fun _ : ν => n) K 1 k ⊓ w271546 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      w271546 p (fun _ : ν' => n) K 1 k' ⊓ w271546 p (fun _ : ν' => n) K τ' (γ' j)) →
    (w783971 p K n k r).map ψ.toLinearMap ≤ w783971 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (w271546 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ w783971 p K n k' r') * w271546 p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def w181620 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
      (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (w271546 p (fun _ : ι => n) K ω γ).map (w385978 K n f).toLinearMap ≤
        w271546 p (fun _ : ι' => n) K ω' (c * γ) ∧
    (w360719 p (fun _ : ι => n) K ω γ).map (w385978 K n f).toLinearMap ≤
        w360719 p (fun _ : ι' => n) K ω' (c * γ)

def w838964 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S]
      (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : w300491 p ι' S) (G : v129527 K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (w385978 K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def w272497 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    w385978 K n f (w199037 p (fun _ : ι => n) K (X l)) = w199037 p (fun _ : ι' => n) K (X (f l))

def w384853 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (v608917 p)),
    eval₂ (WittVector.map C) (w317477 p (fun _ : ι' => n) (w080701.w702044 p)) (rename f P) =
      WittVector.map (w385978 (w080701.w702044 p) n f).toRingHom
        (eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) P)

def w848554 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι')
      (e : κ → κ')
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (r' : w300491 p κ' (v129527 K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (w385978 K n f).toRingHom (r i)) →
    (w783971 p K n k r).map (w385978 K n f).toLinearMap ≤ w783971 p K n k' r'

def w491026 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ)
      (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ν => n)) (i : κ)
    (m : v608917 p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (w317477 p (fun _ : ν => n) (w080701.w702044 p))
        (C m * X a - X b * X c) →
    Submodule.span (w080701.w702044 p) {w199037 p (fun _ : ν => n) (w080701.w702044 p) (X a) ^ g} *
        w271546 p (fun _ : ν => n) (w080701.w702044 p) 1 k ≤
      (Submodule.span (w080701.w702044 p) {w199037 p (fun _ : ν => n) (w080701.w702044 p) (X b) ^ g} ⊔
        w783971 p (w080701.w702044 p) n k' r) * w271546 p (fun _ : ν => n) (w080701.w702044 p) 1 k'

def w444034 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → v608917 p)
      (ρ : κ → MvPolynomial ι (v608917 p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → v608917 p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    w546075 p n s k' (w751433 z U V) (w170455 ρ u m) (w903972 u s) g (w418742 τ)
        (fun j => γ j / 2) →
    w546075 p n s k z ρ u g τ γ

end w439130.w906888.w735106.v105787

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 MvPolynomial NumberField v896959

def w878352 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * w281795 F) ≤ J / 4 →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, w168457 (U j) ≤ w168457 (z (u j)) + Real.log (9 * w281795 F) ∧
      w168457 (V j) ≤ w168457 (z (u j)) + Real.log (9 * w281795 F)) →
    ∀ l, w168457 (w751433 z U V l) ≤ w418742 τ l * (2 * J) ∧ w418742 τ l ≤ 1 / 4

def w455984 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, w837088 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * w168457 (m j) ≤ 2 * J) →
    ∀ i, w837088 (w368313 k) Q' (2 * J) (w170455 ρ u m i) ∧ eval (w751433 z U V) (w170455 ρ u m i) = 0

def w792571 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * w281795 F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) →
    M ≠ 0 → w370835 M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      w370835 (z (u j)) ≤ w370835 (U j) ∧ w370835 (m j) ≤ Real.log (9 * w281795 F ^ 2)) →
    (∀ j < s, g j ≤ w368313 k ∧
      (∀ φ : F →+* ℂ, house ((w751433 z U V (w903972 u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((w751433 z U V (w903972 u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (w368313 k : ℝ) ≤
          g j * (w370835 (w751433 z U V (w903972 u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ w370835 (M * ∏ j, m j) ≤ (w368313 k : ℝ) * (2 * J)

end w439130.w906888.w735106.v105787

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 NumberField v896959

namespace w669770

lemma w001438 (F : Type) [Field F] [NumberField F] : 0 < w281795 F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold w281795
  positivity

lemma w568730 {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (w370835 u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, w370835, mul_div_cancel₀ _ hd.ne', v023688,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end w669770

theorem w277623 : ∀ (_ : w302264), w589692 := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F))
      (fun _ => Real.exp (w370835 u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _)
        (w669770.w568730 u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (w669770.w001438 F) (Real.exp_pos _)))

end w439130.w906888.w735106.v105787

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open NumberField

private lemma w174658 {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma w215157 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma w307030 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ)
    (hc : 1 ≤ w281795 F * c)
    (hx : w961176 x c) :
    (w281795 F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * w281795 F * c) ^ Module.finrank ℚ F := by
  rw [w215157, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem w157788 : w646504 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * w281795 F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * w281795 F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have w115161 : house (x : F) ≤ 3 * w281795 F * c := w174658 _ hB hconj
  obtain ⟨hlo, hhi⟩ := w307030 x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have w159769 : w439130.v023688 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [w439130.v023688, max_eq_right hN1]
  refine ⟨fun φ => ?_, w115161, ?_, ?_⟩
  · refine w115161.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [w439130.w906888.w370835, w159769, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [w439130.w906888.w370835, w159769, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end w439130.w906888.w735106.v105787

end

end

section

open NumberField Module
noncomputable section
namespace w439130.w906888.w735106.v105787

namespace w604267

theorem w322940 (F : Type) [Field F] [NumberField F] :
    Real.log (w281795 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + w836812 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w281795
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem w001438 (F : Type) [Field F] [NumberField F] : 0 < w281795 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w281795
  positivity

end w604267

end w439130.w906888.w735106.v105787

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w756679 : w704695 := by
  intro p _ K _ ν ν' κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup, Submodule.sup_mul,
          Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply]
        have hA := hU j hjs f
        have hS : Submodule.span K {U' j f} ⊔ w783971 p K n k' r' ≤
            Submodule.span K {U' j f} ⊔ w783971 p K n k' r' ⊔ null p K n k' r' τ' γ' U' j :=
                le_sup_left
        exact hA.trans (mul_le_mul' hS le_rfl)
      · exact (mul_le_mul' h0 hD).trans (mul_le_mul' (le_sup_right.trans le_sup_left) le_rfl)
      · exact (mul_le_mul' ih' hD).trans (mul_le_mul' le_sup_right le_rfl)
  exact key s le_rfl

end w439130.w906888.w735106.v105787

end

end

noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w842953 : w838964 := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end w439130.w906888.w735106.v105787

end
