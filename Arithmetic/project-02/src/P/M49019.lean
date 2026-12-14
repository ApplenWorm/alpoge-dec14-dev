import P.M17213
import P.M27928
import P.M52621

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

def w731685 (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure v431334 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  w650114 : IsUnit E.det

noncomputable def v553761 (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def w715752 (j : Matrix κ κ ℝ) (N : ℕ) : Prop :=
  ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, v431334 j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ w731685 j, Uᵀ * F a * U = F b

def w687449 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop :=
  ∀ T ∈ w731685 j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ w731685 j ∧ v553761 E S ≤ t}

def w350330 (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop :=
  ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def v409455 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → v431334 j E → w687449 j E t → ∀ e ∈ w731685 j, e * e = e →
    w350330 j e (H t).factorial

abbrev w382696 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols Ω 1

def w836993 (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i =>
    (x i : ℂ)

def w705118 (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, w021954 Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ v610481 Ω) ∧ ∀ z ∈ v610481 Ω, k • N *ᵥ z ∈ Λ

def w957564 {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop :=
  w021954 Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ v610481 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ v610481 Ω

end w595962

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699 w403962.w814108
namespace w595962

open Matrix Module NumberField

theorem w062819 {K M : w982096} [NumberField K] [NumberField M] {A : w667230 K}
    {e ε g l h}
    {X : w366926 M e ε (Fin g)} {π : w882018 (Fin g) →+ w316265 A}
      {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : w552837.w943462 X π W φ l) :
      ∃ ψ : Fin 4 × Fin 8 → _, w552837.w943462 X π (w102873 W) ψ l ∧ ∀ γ,
      w552837.w895582 ε π φ γ → w552837.w895582 ε π ψ γ := by
  let q := w393395 h
  have rr : ∀ a, w517304 q.symm (w517304 q a) = a := w263232 q.symm
  have l₁ : w876888 (w102873 W) (blockDiagonal' fun _ : Fin 4 =>
    W) (w517304 q.symm) := by
    simpa [w102873, q] using w552837.w190194 q.symm (w102873 W)
  have mem : ∀ a ∈ w429632 _, ∀ k,
    w129427 k (w517304 q.symm a) ∈ w429632 _ :=
    fun a o => w358420.1 (w169599 q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ w129427 x.1 ∘ₗ w517304 q.symm,
    ⟨z.w774495, w788596 q (w473067 fun _ => z.sg),
    ⟨fun x => w796658
    (w796658 l₁ (w587105 x.1)) (z.iso.lin x.2), fun a b => ?_,
      z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ =>
      ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← w720063 q.symm a b,
      w505582]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.w069986 fun i => x (k, i)
    exact ⟨w517304 q (w486571 a), fun y =>
      (congrArg (fun b => φ y.2 (w129427 y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [w263232] using w169599 q
      (w358420.2 fun k =>
      z.low (w129427 k (w517304 q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, w188269⟩ := k N U d u
  refine ⟨w517304 q ∘ₗ w291295 (fun _ => U') ∘ₗ w517304 q.symm, fun x a => ?_,
    fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, w381024, u₁]
  · have := w169599 q ((w358420 (a := w291295 (fun _ =>
      U') (w517304 q.symm a) - w517304 q.symm a)).2 fun k => by
      rw [map_sub, w381024]
      exact w188269 _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, w263232] at this

theorem w146794 {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧
    a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) :
      b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

end w595962

end
