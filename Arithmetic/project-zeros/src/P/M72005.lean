module
public import P.M24467
public import P.M30961
public import P.M14032
public import P.M19716
public import P.M74690
public import P.M16622

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w076292

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v193216.w774468

variable {w : w883580.w178017}

theorem w805098 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ w846851 : w889322 w Γ}
    {y w281531 : w889322 w Δ} {δ : ℝ} (h : Le act w846851 w281531 δ) (h₁ : w623087 ξ w846851 0) (h₂ : w623087 y w281531 0) : Le act ξ y δ := by
  have h₁' : w623087 w846851 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : w623087 w281531 y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := w958393 (w257263 h h₁') h₂'
  simpa using this

theorem w642832 {Δ : Type} [Fintype Δ] :
    w623087 (v665726 : w889322 w Δ) (w223211 1 fun _ : Δ => ()) 0 := by
  intro X _
  have e : (v665726 : w889322 w Δ).Y X = 0 := rfl
  rw [e, w885705, one_smul]
  have e' : w851296 w.A.tow058570 (fun o => (fun _ : Δ => ()) (X o)) = 0 := w246748 ()
  rw [e', dist_self]

theorem w162008 {Γ Δ Θ w223361 Ω : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Θ] [DecidableEq Ω]
    {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → w223361)
    (V : Γ → Δ → Ω) (c : w223361 → Θ) (L : Ω → Θ) (hφ : ∀ a d, φ (act a d) = φ a + c (ψ d) - L (V a d))
    (w644953 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t) {τ h : ℝ} (w242663 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ w644953).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) :
    Le act (w223211 (w := w) 1 φ) (w223211 1 ψ) (2 * w001460 τ h) := by
  refine ⟨hact, fun A X w611673 => ?_⟩
  simp only [w885705, one_smul]
  exact w779465.w490728 hact φ ψ V (fun e u x => x + c e - L u)
    (fun e u x y hxy => by simpa using hxy) hφ w644953 t ht w242663 hτ hh A X w611673

theorem w771940 {κ m k N w990750 : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (w563352 : Finset (w536022 κ k → ℤ))
    (γ : w799124 w563352 w990750) : Function.Bijective fun x : w799124 𝓔 N => w897904 𝓔 N w563352 w990750 x γ := by
  constructor
  · intro x y hxy
    simp only [w897904, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (funext fun α => add_right_cancel (congrFun hxy.2 α))
  · intro x
    refine ⟨(x.1, fun α => x.2 α - (w269484 k (w877402 w563352 w990750 γ) α : ZMod N)), ?_⟩
    simp only [w897904, sub_add_cancel]

end w920300.v193216.w076292

namespace w920300.v193216

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v193216.w774468

theorem w666514 {w : w883580.w178017} {sc : w816080} {κ m k N w990750 : ℕ} [NeZero N] [NeZero w990750]
    {𝓔 : Finset (w536022 κ m → ℤ)} {w563352 : Finset (w536022 κ k → ℤ)} {B : ℝ} (hT : w648824.w841544 sc) (w815056 : k < m)
    (hinj : Function.Injective (w877402 𝓔 N)) (w411925 : Function.Injective (w877402 w563352 w990750))
    (hB : ∀ x α, |(w877402 w563352 w990750 x α : ℝ)| ≤ B) (hBN : B * sc.T ^ 4 ≤ N)
    (hN : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ)) (hκ : ((κ : ℝ) * (m + 1)) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : v617641) :
    Le (w897904 𝓔 N w563352 w990750) (v211162 (w := w) m v (w877402 𝓔 N))
      (v477383.w062687 (w945523 m k v) id (v211162 (w := w) k v (w877402 w563352 w990750))) (w648824.v670591 sc 7) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have w362027 : (1 : ℝ) < sc.T ^ 4 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) (w754179.trans hT.1)) (by norm_num)
  set B' : ℝ := max B 0 with w162204
  have w031107 : 0 ≤ B' := le_max_right _ _
  have w022670 : B' * sc.T ^ 4 ≤ N := by
    rcases le_total B 0 with hb | hb
    · rw [w162204, max_eq_right hb, zero_mul]
      exact w595136.le
    · rw [w162204, max_eq_left hb]
      exact hBN
  have w027678 : B' ≤ N := le_trans (le_mul_of_one_le_right w031107 w216720) w022670
  have w037285 : B < N := by
    rcases le_or_gt B 0 with hb | hb
    · linarith
    · calc B = B * 1 := (mul_one B).symm
        _ < B * sc.T ^ 4 := mul_lt_mul_of_pos_left w362027 hb
        _ ≤ N := hBN
  have w808111 : ∀ γ α, |(w877402 w563352 w990750 γ α : ℝ)| ≤ B' := fun γ α => (hB γ α).trans (le_max_left _ _)
  have w242663 : 0 ≤ (κ : ℝ) * (m + 1) * B' / N := by positivity
  have ht : ∀ x γ, w089469.v978183 𝓔 N w563352 w990750 x γ ∈
      Fintype.piFinset fun _ : w536022 κ m => ({-1, 0, 1} : Finset ℤ) :=
    fun x γ => w089469.w625388 hB w037285 x γ
  have hh : Real.log (Fintype.piFinset fun _ : w536022 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have hτ := w089469.w590147 (𝓔 := 𝓔) (w563352 := w563352) w808111 w031107 w027678
  have hact : ∀ γ, Function.Bijective fun x => w897904 𝓔 N w563352 w990750 x γ := fun γ =>
    w076292.w771940 𝓔 w563352 γ
  have hsum := w729754.w397550 hT w595136 w031107 w022670 hκ
  have w220495 : ∀ (v : v617641) (i : ℕ) {w223361 : Type} (ψ : w799124 w563352 w990750 → w223361)
      (c : w223361 → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ)),
      (∀ γ, w694338 v i (w269484 (m := m) k (w877402 w563352 w990750 γ)) = c (ψ γ)) →
      Le (w897904 𝓔 N w563352 w990750) (w223211 (w := w) 1 fun a => w694338 v i (w877402 𝓔 N a)) (w223211 1 ψ)
        (2 * w001460 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro v i w223361 ψ c hc
    refine w076292.w162008 hact (fun a => w694338 v i (w877402 𝓔 N a)) ψ (w089469.v978183 𝓔 N w563352 w990750) c
      (fun u => w694338 v i ((N : ℤ) • u)) (fun a d => ?_) 0 _ ht w242663 hτ hh
    beta_reduce
    rw [w089469.w706996, w955243.w391567, w955243.w041351, hc]
  cases v with
  | none =>
    refine w879698 (w076292.w805098 (w544287 hact m
      (δ := fun _ => 2 * w001460 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (w654650 m none _) (w312318 w815056.le _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i + k < m
    · rw [if_pos hik]
      have h0 := w220495 none i (fun _ => ()) (fun _ => 0)
        (fun γ => w955243.w314386 hik _)
      exact w076292.w805098 h0 (fun X _ => by simp) w076292.w642832
    · rw [if_neg hik]
      refine w220495 none i (fun γ => w694338 none (i + k - m) (w877402 w563352 w990750 γ))
        (fun e => if hx : ∃ γ, w694338 none (i + k - m) (w877402 w563352 w990750 γ) = e then
          w694338 none i (w269484 (m := m) k (w877402 w563352 w990750 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', w694338 none (i + k - m) (w877402 w563352 w990750 γ') = w694338 none (i + k - m) (w877402 w563352 w990750 γ) :=
        ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact w955243.w716287 (by omega) w815056.le hx.choose_spec.symm
  | some s =>
    refine w879698 (w076292.w805098 (w544287 hact m
      (δ := fun _ => 2 * w001460 ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (w654650 m (some s) _) (w585374 w815056.le s _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i < k
    · rw [if_pos hik]
      refine w220495 (some s) i (fun γ => w694338 (some s) i (w877402 w563352 w990750 γ))
        (fun e => if hx : ∃ γ, w694338 (some s) i (w877402 w563352 w990750 γ) = e then
          w694338 (some s) i (w269484 (m := m) k (w877402 w563352 w990750 hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', w694338 (some s) i (w877402 w563352 w990750 γ') = w694338 (some s) i (w877402 w563352 w990750 γ) := ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact w955243.w997289 s hik.le w815056.le hx.choose_spec.symm
    · rw [if_neg hik]
      exact w220495 (some s) i id (fun γ => w694338 (some s) i (w269484 (m := m) k (w877402 w563352 w990750 γ)))
        (fun _ => rfl)

end w920300.v193216
