import P.M08841
import P.M21147
import P.M64962

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w080701 (w702044)

private theorem w444601 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k j : ℕ} {rel : w300491 p κ (v129527 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → v129527 K fun _ : ι => n} {x : v129527 K fun _ : ι => n}
    (h₁ : x ∈ w271546 p (fun _ : ι => n) K 1 k) (h₂ : x ∈ w271546 p (fun _ : ι => n) K τ (γ j))
    (h₃ : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w439130.w783971 p K n k rel ⊔
      w439130.null p K n k rel τ γ U j) * w271546 p (fun _ : ι => n) K 1 k) :
    x ∈ w439130.null p K n k rel τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h₁, h₂⟩, (Submodule.mem_iInf _).2 h₃⟩)

private theorem w416676 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k d w219224 : ℕ} {rel : w300491 p κ (v129527 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → v129527 K fun _ : ι => n} (F : ℕ → v129527 K fun _ : ι => n) (hd : 1 ≤ d)
    (hk : 2 * w219224 ≤ k)
    (h₀ : F 0 ∈ (w439130.null p K n k rel τ γ U 1 ⊔ w439130.w783971 p K n k rel) *
      w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ))
    (w424931 : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ w439130.w783971 p K n k
        rel ⊔
      Submodule.span K {F j}) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ))
    (w795580 : ∀ j, 1 ≤ j → j ≤ d → F j ∈ w271546 p (fun _ : ι => n) K 1 (k : ℝ) ∧
      F j ∈ w271546 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ w439130.null p K n k rel τ γ U (d + 1) := by
  have w058584 : w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) ≤ w271546 p _ K 1 (k : ℝ) :=
    w579604 (by exact_mod_cast (by omega : w219224 ≤ k))
  suffices ∀ j, 1 ≤ j → j ≤ d → F j ∈ w439130.null p K n k rel τ γ U (j + 1) from this d hd le_rfl
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ w080892
    obtain ⟨w429525, w497355⟩ := w795580 (j + 1) (by omega) w080892
    refine w444601 w429525 w497355 fun f => ?_
    set S := Submodule.span K {U (j + 1) f} ⊔ w439130.w783971 p K n k rel ⊔
      w439130.null p K n k rel τ γ U (j + 1)
    have hF : Submodule.span K {F j} * w271546 p _ K 1 (w219224 : ℝ) ≤ S * w271546 p _ K 1 (k : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · calc Submodule.span K {F 0} * w271546 p _ K 1 (w219224 : ℝ)
            ≤ (w439130.null p K n k rel τ γ U 1 ⊔ w439130.w783971 p K n k rel) * w271546 p _ K 1 (w219224 : ℝ) *
                w271546 p _ K 1 (w219224 : ℝ) :=
              mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 h₀) le_rfl
          _ = (w439130.null p K n k rel τ γ U 1 ⊔ w439130.w783971 p K n k rel) *
                (w271546 p _ K 1 (w219224 : ℝ) * w271546 p _ K 1 (w219224 : ℝ)) := mul_assoc _ _ _
          _ ≤ S * w271546 p _ K 1 (k : ℝ) :=
              mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                ((w062064 _ _).trans (w579604 (by exact_mod_cast (by omega : w219224 + w219224 ≤ k))))
      · exact mul_le_mul'
          ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega)) |>.trans le_sup_right) w058584
    have hle : (Submodule.span K {U (j + 1) f} ⊔ w439130.w783971 p K n k rel ⊔ Submodule.span K {F
        j}) *
        w271546 p _ K 1 (w219224 : ℝ) ≤ S * w271546 p _ K 1 (k : ℝ) := by
      rw [Submodule.sup_mul]
      exact sup_le (mul_le_mul' le_sup_left w058584) hF
    exact hle (w424931 j (by omega) f)

theorem w146643 (p : ℕ) [Fact p.Prime] (d r m k w219224 : ℕ) (τ : w439130.v896959.v574918 r → ℝ) (γ : ℕ →
    ℝ)
    (g : ℕ → ℕ) (F : ℕ → v129527 (w702044 p) (w463384 d r m)) (hd : 1 ≤ d) (hk : 2 * w219224 ≤ k)
    (h₀ : F 0 ∈ (w439130.v896959.w749925 p (w702044 p) d r m k τ γ g 1 ⊔ w873457 p (w702044 p) d r m
        k) *
      w271546 p (w463384 d r m) _ 1 (w219224 : ℝ))
    (w424931 : ∀ j < d, F (j + 1) ∈
      (Submodule.span (w702044 p) {(∏ i, w199037 p (w463384 d r m) _ (X (w439130.v896959.v574918.c, i))) ^ g
          (j + 1)} ⊔
          w873457 p (w702044 p) d r m k ⊔ Submodule.span (w702044 p) {F j}) *
        w271546 p (w463384 d r m) _ 1 (w219224 : ℝ))
    (w795580 : ∀ j, 1 ≤ j → j ≤ d → F j ∈ w271546 p (w463384 d r m) _ 1 (k : ℝ) ∧
      F j ∈ w271546 p (w463384 d r m) _ (fun x => τ x.1) (γ j)) :
    F d ∈ w439130.v896959.w749925 p (w702044 p) d r m k τ γ g (d + 1) :=
  w416676 F hd hk h₀ (fun j hj _ => w424931 j hj) w795580

theorem w835963 : w439130.v896959.w292731 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨hr₂, hκ, -⟩ := w673071 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, w632393⟩ := hC p (w702044 p) (r ^ 2) (by omega) (by omega)
  refine ⟨w231380 d κ δ, w423997 d κ, ?_⟩
  rw [← w998526 (w702044 p) d r κ δ h]
  exact w146643 p d r m k (w439130.v896959.w500368 d r s l m κ / 2) τ (w439130.v896959.w868153 d r s l m κ τ)
      (w439130.v896959.v387176 d s l m κ)
    (fun j => w199037 p (w463384 d r m) _ (w249105 (w702044 p) d r h κ δ j)) hd (by omega)
    (w923360 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ w632393 τ hτ)
    (fun j hj => w390756 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    fun j hj₁ hj₂ =>
      have hF := w480970 s l m κ d r hd hr p h δ hh hδ τ hτ j hj₁ hj₂
      ⟨w282860 hF.1 (by exact_mod_cast hk), hF.2⟩

end w403962.w278415
