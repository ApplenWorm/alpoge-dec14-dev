import P.M63488

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : w300491 p κ (v129527 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → v129527 K fun _ : ι => n}

theorem w285398 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    w271546 p (fun _ : ι => n) K ω a ≤ w271546 p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact w606670.2 fun x hx => (w606670.1 hQ x hx).trans h

theorem w747801 {ω : ι → ℝ} {a b : ℝ} :
    w271546 p (fun _ : ι => n) K ω a * w271546 p (fun _ : ι => n) K ω b ≤ w271546 p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => w294710 hQ hR

theorem w833193 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem w979184 {j : ℕ} {x : v129527 K fun _ : ι => n} (h1 : x ∈ w271546 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ w271546 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U j) *
      w271546 p (fun _ : ι => n) K 1 k) :
    x ∈ w439130.null p K n k rr τ γ U (j + 1) := by
  rw [w439130.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem w287504 {d w219224 : ℕ} (F : ℕ → v129527 K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * w219224 ≤ k)
    (h0 : F 0 ∈ (w439130.null p K n k rr τ γ U 1 ⊔ w783971 p K n k rr) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔
      Submodule.span K {F j}) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ))
    (w795580 : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ w271546 p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ w271546 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ w439130.null p K n k rr τ γ U (d + 1) := by
  have w058584 : (w219224 : ℝ) ≤ k := by exact_mod_cast (by omega : w219224 ≤ k)
  have h2 : (w219224 : ℝ) + w219224 ≤ k := by exact_mod_cast (by omega : w219224 + w219224 ≤ k)
  have hD : w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) ≤ w271546 p (fun _ : ι => n) K 1 (k : ℝ) := w285398 w058584
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ w439130.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ w080892
      obtain ⟨w110546, w469865⟩ := w795580 (j + 1) (by omega) w080892
      refine w979184 w110546 w469865 fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : w783971 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : w439130.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1)) *
            w271546 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (w439130.null p K n k rr τ γ U 1 ⊔ w783971 p K n k rr) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ)
              ≤ (w439130.null p K n k rr τ γ U 1 ⊔ w783971 p K n k rr) * w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) *
                  w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) := w833193 hs0 le_rfl
            _ = (w439130.null p K n k rr τ γ U 1 ⊔ w783971 p K n k rr) * (w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) *
                  w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := w833193 (sup_le hC hB) (w747801.trans (w285398 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact w833193 hs1 hD
      have w264725 : (Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ Submodule.span K {F j}) *
          w271546 p (fun _ : ι => n) K 1 (w219224 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U (j + 1)) *
            w271546 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (w833193 hA hD) (w833193 hB hD)) hF
      exact w264725 (hs j (by omega) f)
  exact key d hd le_rfl
end

theorem w931194 : w348443 := by
  intro p _ d r m k w219224 τ γ g F hd hk h0 hs w795580
  exact w287504 (rr := w901910 p (w357961.w080701.w702044 p) d r m) (τ := fun x => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, w199037 p (w225893 d r m) (w357961.w080701.w702044 p) (X (w031609 r j, i))) ^ g j)
    F hd hk h0 (fun j hj _ => hs j hj) w795580

end w439130.A
