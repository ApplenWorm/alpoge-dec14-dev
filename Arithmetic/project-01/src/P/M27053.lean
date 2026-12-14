import P.M34149
import P.M35441
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {g : ℕ}

theorem w447723 (τ : w300491 g) (m : w613553 g → ℤ) (N : ℕ) : (w456816 τ fun i => (m i : ℚ) / N) = w864701 τ ((N : ℂ)⁻¹ • w684624 m) := by
  rw [w416130]; congr 1; ext i; simp [w252276, div_eq_inv_mul]
theorem w353593 {σ : ℂ ≃+* ℂ} {τ τ' : w300491 g} {u : ℕ → v460876 g ℤ} :
    w180751 σ τ τ' u ↔ τ ∈ w499241 g ∧ τ' ∈ w499241 g ∧ w568688 (J (Fin g) ℤ) σ (w864701 τ) (w864701 τ') u := by
  have h0 : ∀ {N N' : ℕ}, 0 < N' → 2 * N ^ 2 ∣ N' → (N : ℂ) ≠ 0 := fun a b => by
    have := Nat.pos_of_dvd_of_pos b a
    rw [Nat.cast_ne_zero]; rintro rfl; simp at this
  refine ⟨fun h => ⟨h.src, h.tgt, h.w555095, h.mul, ?_⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.w555095, h.mul, ?_⟩⟩
  · obtain ⟨κ, hκ, w573381⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
    have := w573381 N N' a b m
    rwa [w447723, w447723, ← w313727, ← mulVec_smul, hm, inv_smul_smul₀ (h0 a b)] at this
  · obtain ⟨κ, hκ, w573381⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b m => ?_⟩
    rw [w447723, w447723, ← w313727, ← mulVec_smul]
    exact w573381 N N' a b _ (by rw [smul_inv_smul₀ (h0 a b)]; exact w854902 m)
theorem w510758 (A : v460876 g ℤ) : toR (v886128 A) = w093127 A := by ext i j; simp [toR, v886128, w610740]
theorem w310661 (c : ℚ) (A : v460876 g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := by ext i j; simp [v886128, mul_apply]
theorem w475960 (c : ℤ) (A : v460876 g ℤ) : v886128 (c • A) = (c : ℚ) • v886128 A := by
  ext i j; rw [v886128, v886128, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem w466126 (A : v460876 g ℤ) : v886128 Aᵀ = (v886128 A)ᵀ := rfl
theorem w851439 : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := by
  ext (i | i) (j | j) <;> simp [J, v886128, one_apply]
theorem w423111 {A B : v460876 g ℤ} (h : v886128 A = v886128 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem w542386 (α : v460876 g ℚ) : ∃ (D : ℕ) (A : v460876 g ℤ), 0 < D ∧ v886128 A = (D : ℚ) • α := by
  refine ⟨α.den, α.num, Nat.pos_of_ne_zero α.den_ne_zero, ?_⟩
  have h : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  exact (inv_smul_eq_iff₀ h).1 α.inv_denom_smul_num
theorem w970112 {α : v460876 g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) : IsUnit (toR α).det := by
  have := (SymplecticGroup.symplectic_det h).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at this
theorem w982188 (w079641 : v972529) {α : v460876 g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    w913766 α τ ∈ w499241 g ∧ toR α * w040329 τ = w040329 (w913766 α τ) * toR α := by
  obtain ⟨a, b, -⟩ := ((w079641 g).2.2.2 α h).2 τ hτ
  exact ⟨a, by rw [b, nonsing_inv_mul_cancel_right _ _ (w970112 h)]⟩
theorem w093076 (w079641 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g ∧ w093127 γ.1 * w040329 τ = w040329 (v089970 γ.1 τ) * w093127 γ.1 := by
  rw [(w079641 g).1, ← w510758]; exact w982188 w079641 ((w079641 g).2.1 γ).1 hτ
theorem w367788 (l1 : v804937) (w079641 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) (hχ : ∀ m, w344779 (γ.1 *ᵥ m) = w344779 m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, w864701 τ y = κ * w864701 (v089970 γ.1 τ) (w871141 γ.1 *ᵥ y) :=
  w938955 (w335355 l1 hτ) (w335355 l1 (w093076 w079641 γ hτ).1) (SymplecticGroup.mem_iff'.1 γ.2) hχ (w093076 w079641 γ hτ).2
theorem w086589 (l1 : v804937) {γ : v460876 g ℤ} {N : ℕ} (h : w217070 (2 * N) γ 1 ∨ w217070 (2 * N) γ (-1)) (m : w613553 g → ℤ) :
    w344779 (γ *ᵥ m) = w344779 m := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  have h2 : w217210 2 γ 1 := by
    rcases h with h | h
    · exact w217210.v873494 h (Dvd.intro _ rfl)
    · intro i j
      have := dvd_sub (w217210.v873494 h (Dvd.intro N rfl) i j) (Dvd.intro ((1 : v460876 g ℤ) i j) rfl)
      have e : (γ - 1) i j = (γ - -1) i j - ((2 : ℕ) : ℤ) * (1 : v460876 g ℤ) i j := by simp; ring
      rwa [e]
  choose K hK using h2
  have : γ = 1 + (Matrix.of K + Matrix.of K) := by
    ext i j; have := hK i j; simp only [Matrix.sub_apply, Matrix.add_apply, of_apply] at this ⊢; push_cast at this; linarith
  rw [this, add_mulVec, add_mulVec, one_mulVec, (w335355 l1 hτ).w096947]
theorem w158508 (l1 : v804937) (w079641 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) (hχ : ∀ m, w344779 (γ.1 *ᵥ m) = w344779 m) :
    w180751 (RingEquiv.refl ℂ) τ (v089970 γ.1 τ) fun _ => γ.1 :=
  w353593.2 ⟨hτ, (w093076 w079641 γ hτ).1, w198603 (SymplecticGroup.mem_iff'.1 γ.2) (w367788 l1 w079641 γ hτ hχ)⟩

theorem w149037 (l1 : v804937) (w079641 : v972529) : w347176 := fun _ =>
  ⟨fun _ _ _ _ _ _ _ h h' => w353593.2 ⟨h.src, h'.tgt, (w353593.1 h).2.2.trans (w353593.1 h').2.2⟩,
    fun γ _ hτ h => w158508 l1 w079641 γ hτ (w086589 l1 (N := 2) h)⟩
theorem w559952 (l1 : v804937) (w079641 : v972529) : w353010 := by
  intro g σ τ τ' τ'' u u'' α hα h h'
  obtain ⟨D, A, hD, hA⟩ := w542386 α
  have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨B, w747348, w583709, w462446⟩ := v233583 (w335355 l1 h.src) (w335355 l1 h'.src) (w335355 l1 h.tgt) (w335355 l1 h'.tgt)
    (w353593.1 h).2.2 (w353593.1 h').2.2 (A := A) hD (w423111 (by
      rw [w231131, w231131, w466126, w475960, w851439, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)) (by
      rw [← w510758, hA, w310661, smul_mul_assoc, mul_smul_comm, (w982188 w079641 hα h.src).2])
  have hβ : (D : ℚ)⁻¹ • v886128 B ∈ symplecticGroup (Fin g) ℚ := by
    rw [SymplecticGroup.mem_iff', transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← w851439, ← w466126,
      ← w231131, ← w231131, w747348, w475960, smul_smul, smul_smul]
    convert one_smul ℚ _; push_cast; field_simp
  obtain ⟨c1, c2⟩ := w982188 w079641 hβ h.tgt
  refine ⟨_, hβ, ⟨D, A, B, hD, hA, (smul_inv_smul₀ h0 _).symm, w583709⟩, (l1 g).2.1 h'.tgt c1 ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (w970112 hβ)).mul_right_cancel ?_
  rw [← c2, w310661, w510758, smul_mul_assoc, mul_smul_comm, w462446]
theorem w422453 (l1 : v804937) : w035968 := by
  intro g σ τ τ' u h
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨w, a, b⟩ := (w353593.1 h).2.2.v308409 (w335355 l1 h.tgt)
    exact ⟨w, w353593.2 ⟨h.tgt, h.src, a⟩, fun N hN => w545402.2 (by simpa using (b N hN).1)⟩
  · obtain ⟨D, A, hD, hA⟩ := w542386 φ
    obtain ⟨Δ, T, a, b, c⟩ := w575631 (w335355 l1 h.src) (w335355 l1 h.tgt) (w353593.1 h).2.2 (φ := A) (by
      rw [← w510758, hA, w310661, smul_mul_assoc, mul_smul_comm, hφ])
    have hp : 0 < Δ.natAbs ^ 2 * D := by positivity
    refine ⟨((Δ.natAbs ^ 2 * D : ℕ) : ℚ)⁻¹ • v886128 (Δ • T), ⟨_, Δ • Δ • A, Δ • T, hp, ?_,
      (smul_inv_smul₀ (by exact_mod_cast hp.ne') _).symm, fun N hN => w545402.2 ?_⟩, ?_⟩
    · rw [w475960, w475960, hA, smul_smul, smul_smul]
      congr 1; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sq]
    · rw [mul_smul_comm, smul_mul_assoc, w105036, w105036 N Δ (T * _), w545402.1 (b N hN)]
    · rw [w310661, w510758, w318816]
      simp only [smul_mul_assoc, mul_smul_comm, c]

end w810138.w994896
