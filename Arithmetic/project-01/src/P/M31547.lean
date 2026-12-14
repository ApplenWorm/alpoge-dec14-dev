import Mathlib
import P.M52385
import P.M19542
import P.M63649
import P.M61749
import P.M14486
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def w891620 (a b : v460876 g ℚ) (𝔩 w431854 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ a * A * b ∈ w431854

private def w121527 (c d : v460876 g ℚ) (hdc : d * c = 1) (𝔩 : Lie g) : Lie g where
  carrier := {A | c * A * d ∈ 𝔩}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, mul_add, add_mul] at *
    exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq, mul_smul_comm, smul_mul_assoc] at *
    exact 𝔩.smul_mem r hx
  lie_mem' := by
    intro x y hx hy
    have hl := 𝔩.lie_mem hx hy
    simp only [Set.mem_ofPred_eq, Ring.lie_def] at *
    convert hl using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc d c, hdc, one_mul, ← mul_assoc]

private lemma w074704 (a b : v460876 g ℚ) (hba : b * a = 1) (w431854 : Lie g) :
    w891620 a b (w121527 a b hba w431854) w431854 := fun _ => Iff.rfl

private lemma w751468 {a b : v460876 g ℚ} (hab : a * b = 1) {𝔩 w431854 : Lie g}
    (h : w891620 a b 𝔩 w431854) : w891620 b a w431854 𝔩 := by
  intro B
  rw [h]
  have : a * (b * B * a) * b = B := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]
  rw [this]

private lemma w722993 {a b : v460876 g ℚ} (hab : a * b = 1) (hba : b * a = 1) (𝔩 : Lie g) :
    ∃ w431854, w891620 a b 𝔩 w431854 :=
  ⟨w121527 b a hab 𝔩, w751468 hba (w074704 b a hab 𝔩)⟩

private lemma w229953 (A B : v460876 g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma w670822 : toR (1 : v460876 g ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

private lemma w732213 {a b : v460876 g ℚ} (hab : a * b = 1) : toR a * toR b = 1 := by
  rw [← w229953, hab, w670822]

private lemma w938985 {a b : v460876 g ℚ} {𝔩 w431854 : Lie g} (h : w891620 a b 𝔩 w431854) {Y : v460876 g ℝ}
    (hY : Y ∈ w398963 𝔩) : toR a * Y * toR b ∈ w398963 w431854 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' : a * A * b ∈ w431854 := (h A).1 hA
    have : toR a * A.map (Rat.cast : ℚ → ℝ) * toR b = toR (a * A * b) := by
      rw [w229953, w229953]; rfl
    rw [this]
    exact Submodule.subset_span ⟨_, hA', rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private lemma w625997 {a b : v460876 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 w431854 : Lie g}
    (h : w891620 a b 𝔩 w431854) (Y : v460876 g ℝ) : Y ∈ w398963 𝔩 ↔ toR a * Y * toR b ∈ w398963 w431854 := by
  refine ⟨w938985 h, fun hY => ?_⟩
  have := w938985 (w751468 hab h) hY
  have w468421 := w732213 hba
  rwa [← mul_assoc, ← mul_assoc, w468421, one_mul, mul_assoc, w468421, mul_one] at this

private lemma w125177 {a b : v460876 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {A : v460876 g ℚ} (hA : w238469 A) : w238469 (a * A * b) := by
  have w513829 : aᵀ * J (Fin g) ℚ * a = J (Fin g) ℚ := SymplecticGroup.mem_iff'.1 ha
  have hbt : bᵀ * aᵀ = 1 := by rw [← transpose_mul, hab, transpose_one]
  unfold w238469 at hA ⊢
  have key : aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a = 0 := by
    have e1 : aᵀ * (a * A * b)ᵀ = Aᵀ * aᵀ := by
      rw [← transpose_mul, ← transpose_mul, mul_assoc, mul_assoc, hba, mul_one]
    have e2 : (a * A * b) * a = a * A := by rw [mul_assoc, hba, mul_one]
    calc aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a
        = (aᵀ * (a * A * b)ᵀ) * J (Fin g) ℚ * a + aᵀ * J (Fin g) ℚ * ((a * A * b) * a) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = Aᵀ * (aᵀ * J (Fin g) ℚ * a) + (aᵀ * J (Fin g) ℚ * a) * A := by
          rw [e1, e2]; simp only [mul_assoc]
      _ = 0 := by rw [w513829, hA]
  calc (a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)
      = bᵀ * (aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a) * b := by
        rw [← mul_assoc bᵀ, ← mul_assoc bᵀ, hbt, one_mul, mul_assoc _ a b, hab, mul_one]
    _ = 0 := by rw [key, mul_zero, zero_mul]

private def w002733 {K : Type} [Field K] (a b : v460876 g K) (hab : a * b = 1) (hba : b * a = 1) :
    v460876 g K ≃ₗ[K] v460876 g K where
  toFun Y := a * Y * b
  invFun Y := b * Y * a
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv x := by
    simp only [← mul_assoc, hba, one_mul]
    rw [mul_assoc, hba, mul_one]
  right_inv x := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]

private lemma w471667 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (p q : Submodule K V) (h : ∀ x, x ∈ p ↔ e x ∈ q) :
    Module.finrank K q = Module.finrank K p := by
  have : p.map (e : V →ₗ[K] V) = q := by
    ext x
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [← this]
  exact LinearEquiv.finrank_map_eq e p

private lemma w976907 {A B : v460876 g ℝ} (hBA : B * A = 1) {τ τ' : w300491 g}
    (hcx : w040329 τ' = A * w040329 τ * B) (Y : v460876 g ℝ) : Y ∈ v034485 τ ↔ A * Y * B ∈ v034485 τ' := by
  simp only [v034485, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hcx]
  have e : A * w040329 τ * B * (A * Y * B) + A * Y * B * (A * w040329 τ * B) =
      A * (w040329 τ * Y + Y * w040329 τ) * B := by
    simp only [mul_add, add_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc B A, hBA, one_mul, ← mul_assoc]
  rw [e]
  constructor
  · intro h0; rw [h0, mul_zero, zero_mul]
  · intro h0
    have := congrArg (fun Z => B * Z * A) h0
    simpa only [← mul_assoc, hBA, one_mul, mul_assoc _ B A, mul_zero, zero_mul, mul_one] using this

private lemma w940253 {K : Type} [Field K] {A B : v460876 g K} (hBA : B * A = 1) (X Y : v460876 g K) :
    A * X * B * (A * Y * B) = A * (X * Y) * B := by
  simp only [mul_assoc]
  rw [← mul_assoc B A, hBA, one_mul]

private lemma w029090 {K : Type} [Field K] {A B : v460876 g K} (hAB : A * B = 1) (X : v460876 g K) :
    A * (B * X * A) * B = X := by
  simp only [← mul_assoc, hAB, one_mul]
  rw [mul_assoc, hAB, mul_one]

private lemma v459694 {K : Type} [Field K] {A B : v460876 g K} (hBA : B * A = 1) (X : v460876 g K) :
    (A * X * B).trace = X.trace := by
  rw [trace_mul_comm, ← mul_assoc, hBA, one_mul]

private lemma w318979 (a b X : v460876 g ℚ) : toR (a * X * b) = toR a * toR X * toR b := by
  rw [w229953, w229953]

private lemma w800852 {a b : v460876 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 w431854 : Lie g}
    (h : w891620 a b 𝔩 w431854) {τ τ' : w300491 g} (hcx : w040329 τ' = toR a * w040329 τ * toR b) :
    w457948 w431854 τ' = w457948 𝔩 τ := by
  unfold w457948
  rw [w471667 (w002733 (toR a) (toR b) (w732213 hab) (w732213 hba))
    (w398963 𝔩 ⊓ v034485 τ) (w398963 w431854 ⊓ v034485 τ')]
  intro Y
  rw [Submodule.mem_inf, Submodule.mem_inf, w625997 hab hba h Y, w976907 (w732213 hba) hcx Y]
  rfl

private lemma w955646 {a b : v460876 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 w431854 : Lie g}
    (h : w891620 a b 𝔩 w431854) : Module.finrank ℚ w431854 = Module.finrank ℚ 𝔩 :=
  w471667 (w002733 a b hab hba) 𝔩.toSubmodule w431854.toSubmodule h

private lemma w588897 (τ : w300491 g) (A : v460876 g ℚ) : A ∈ v804134 τ ↔ ∀ 𝔥 : Lie g, w040329 τ ∈ w398963 𝔥 → A ∈ 𝔥 := by
  rw [v804134, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

private lemma w459118 {a b : v460876 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {τ τ' : w300491 g}
    (hcx : w040329 τ' = toR a * w040329 τ * toR b) : w891620 a b (v804134 τ) (v804134 τ') := by
  intro A
  rw [w588897, w588897]
  constructor
  · intro hA w643958 w889470
    have hc := w074704 a b hba w643958
    exact (hc A).1 (hA _ ((w625997 hab hba hc _).2 (hcx ▸ w889470)))
  · intro hA 𝔥 w707706
    obtain ⟨w643958, hc⟩ := w722993 hab hba 𝔥
    exact (hc A).2 (hA w643958 (hcx ▸ w938985 hc w707706))

private lemma w770476 {a b : v460876 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ)
    (hb : b ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1) (hba : b * a = 1) {τ τ' : w300491 g}
    (hτ' : τ' ∈ w499241 g) (hcx : w040329 τ' = toR a * w040329 τ * toR b) (hτ : w296332 τ) : w296332 τ' := by
  obtain ⟨-, t, ht, w672386⟩ := hτ
  refine ⟨hτ', a * t * b, w125177 ha hab hba ht, fun A hA w552858 => ?_⟩
  have w671926 : w238469 (b * A * a) := w125177 hb hba hab hA
  have hcomm : b * A * a * t = t * (b * A * a) := by
    calc b * A * a * t = b * (A * (a * t * b)) * a := by simp only [mul_assoc, hba, mul_one]
      _ = b * ((a * t * b) * A) * a := by rw [w552858]
      _ = t * (b * A * a) := by
        simp only [mul_assoc]
        rw [← mul_assoc b a, hba, one_mul]
  have h0 := w672386 _ w671926 hcomm
  have hA : toR A = toR a * toR (b * A * a) * toR b := by
    rw [← w318979, w029090 hab]
  rw [hcx, hA, w940253 (w732213 hba), w940253 (w732213 hba), h0]

private lemma w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma w545080 : v886128 (1 : v460876 g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma w864781 {a b : v460876 g ℤ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 w431854 : Lie g}
    (h : w891620 (v886128 a) (v886128 b) 𝔩 w431854) (N : ℕ) (hN : v699124 (𝔩 : Set (v460876 g ℚ)) N) :
    v699124 (w431854 : Set (v460876 g ℚ)) N := by
  have w887839 : v886128 a * v886128 b = 1 := by rw [← w231131, hab, w545080]
  have w370360 : v886128 b * v886128 a = 1 := by rw [← w231131, hba, w545080]
  obtain ⟨hN, hD⟩ := hN
  refine ⟨hN, fun A => ?_⟩
  obtain ⟨B₀, hB₀, hY⟩ := hD (b * A * a)
  refine ⟨a * B₀ * b, ?_, fun Y hY' => ?_⟩
  · rw [w231131, w231131]
    exact (h _).1 hB₀
  · have w896554 : v886128 b * Y * v886128 a ∈ 𝔩 := (w751468 w887839 h Y).1 hY'
    have e₁ : v886128 a * ((N : ℚ) • v886128 (b * A * a) - v886128 B₀) * v886128 b =
        (N : ℚ) • v886128 A - v886128 (a * B₀ * b) := by
      simp only [w231131]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, w029090 w887839]
    have e : ((N : ℚ) • v886128 A - v886128 (a * B₀ * b)) * Y = v886128 a *
        ((((N : ℚ) • v886128 (b * A * a) - v886128 B₀) * (v886128 b * Y * v886128 a))) * v886128 b := by
      rw [← w940253 w370360, e₁, w029090 w887839]
    rw [e, v459694 w370360]
    exact hY _ w896554

private lemma w592214 {a b : v460876 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 w431854 : Lie g} (h : w891620 a b 𝔩 w431854) (w217862 : w522554 𝔩) : w522554 w431854 := by
  intro B hB
  have := w125177 ha hab hba (w217862 _ ((w751468 hab h B).1 hB))
  rwa [w029090 hab] at this

private lemma w387926 {a b : v460876 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 w431854 : Lie g} (h : w891620 a b 𝔩 w431854) {τ τ' : w300491 g} (hτ' : τ' ∈ w499241 g)
    (hcx : w040329 τ' = toR a * w040329 τ * toR b) (hN : w496948 𝔩 τ) : w496948 w431854 τ' := by
  obtain ⟨-, w217862, hn⟩ := hN
  refine ⟨hτ', w592214 ha hab hba h w217862, fun B hB => ?_⟩
  have hB₀ := (w751468 hab h B).1 hB
  have hB : toR B = toR a * toR (b * B * a) * toR b := by
    rw [← w318979, w029090 hab]
  have e : w040329 τ' * toR B - toR B * w040329 τ' =
      toR a * (w040329 τ * toR (b * B * a) - toR (b * B * a) * w040329 τ) * toR b := by
    rw [hcx, hB, w940253 (w732213 hba), w940253 (w732213 hba), mul_sub, sub_mul]
  rw [e]
  exact w938985 h (hn _ hB₀)

private lemma w884099 {a b : v460876 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 w431854 : Lie g} (h : w891620 a b 𝔩 w431854) {τ τ' : w300491 g} (hτ' : τ' ∈ w499241 g)
    (hcx : w040329 τ' = toR a * w040329 τ * toR b) (hT : v970510 𝔩 τ) : v970510 w431854 τ' := by
  refine ⟨w387926 ha hab hba h hτ' hcx hT.1, fun 𝔪 w944744 => ?_⟩
  have hc := w074704 a b hba 𝔪
  have hle : w398963 𝔩 ⊓ v034485 τ ≤ w398963 (w121527 a b hba 𝔪) := by
    intro Y hY
    rw [Submodule.mem_inf] at hY
    exact (w625997 hab hba hc Y).2
      (w944744 (Submodule.mem_inf.2 ⟨w938985 h hY.1, (w976907 (w732213 hba) hcx Y).1 hY.2⟩))
  intro B hB
  have := (hc _).1 (hT.2 _ hle ((w751468 hab h B).1 hB))
  rwa [w029090 hab] at this

private lemma w844060 {a b : v460876 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 w431854 : Lie g} (h : w891620 a b 𝔩 w431854) {τ τ' : w300491 g} (hτ' : τ' ∈ w499241 g)
    (hcx : w040329 τ' = toR a * w040329 τ * toR b) (hA : w668408 𝔩 τ) : w668408 w431854 τ' :=
  ⟨hτ', w592214 ha hab hba h hA.2.1, hcx ▸ w938985 h hA.2.2⟩

theorem w802910 : w997614 := by
  intro g α hα
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα
  have hab : α * α⁻¹ = 1 := mul_nonsing_inv α hu
  have hba : α⁻¹ * α = 1 := nonsing_inv_mul α hu
  have hβ : α⁻¹ ∈ symplecticGroup (Fin g) ℚ := by
    have := (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ)⁻¹.2
    rwa [SymplecticGroup.coe_inv'] at this
  obtain ⟨-, -, w313712, hact⟩ := w465531 g
  have hR : (toR α)⁻¹ = toR α⁻¹ := inv_eq_right_inv (w732213 hab)
  have hcx : ∀ τ ∈ w499241 g, w913766 α τ ∈ w499241 g ∧ w040329 (w913766 α τ) = toR α * w040329 τ * toR α⁻¹ := by
    intro τ hτ
    obtain ⟨h1, h2, -⟩ := (hact α hα).2 τ hτ
    exact ⟨h1, by rw [h2, hR]⟩
  refine ⟨w722993 hab hba, fun τ hτ => ?_, fun 𝔩 w431854 h => ?_⟩
  · obtain ⟨hs, hc⟩ := hcx τ hτ
    have hm := w459118 hab hba hc
    exact ⟨hm, w800852 hab hba hm hc, w770476 hα hβ hab hba hs hc⟩
  refine ⟨w955646 hab hba h, fun γ hγ N hN => ?_, fun τ hτ => ?_⟩
  · have h1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hq : v886128 (γ⁻¹).1 = α⁻¹ := by
      rw [hγ]
      exact (inv_eq_right_inv (by rw [← w231131, h1, w545080])).symm
    refine w864781 h1 h2 ?_ N hN
    rw [← hγ, hq]
    exact h
  obtain ⟨hs, hc⟩ := hcx τ hτ
  refine ⟨w387926 hα hab hba h hs hc, w884099 hα hab hba h hs hc,
    w844060 hα hab hba h hs hc, ?_, w800852 hab hba h hc⟩
  ext τ₂
  constructor
  · rintro ⟨τ₁, ⟨hτ₁, hd⟩, rfl⟩
    obtain ⟨hs₁, hc₁⟩ := hcx τ₁ hτ₁
    refine ⟨hs₁, ?_⟩
    rw [hc₁, hc, ← sub_mul, ← mul_sub]
    exact w938985 h hd
  · rintro ⟨hτ₂, hd⟩
    obtain ⟨hs₁, -, hcomp⟩ := (hact α⁻¹ hβ).2 τ₂ hτ₂
    have heq : w913766 α (w913766 α⁻¹ τ₂) = τ₂ := by
      rw [← hcomp α hα, hab, (w313712 τ₂).1]
    refine ⟨w913766 α⁻¹ τ₂, ⟨hs₁, ?_⟩, heq⟩
    rw [w625997 hab hba h, mul_sub, sub_mul, ← (hcx _ hs₁).2, heq, ← hc]
    exact hd

end w810138
