import P.M13995

set_option autoImplicit false
noncomputable section
namespace w399838.w881619.w523430
open Matrix w581521 w174642.B w174642.w370419 B.w625294 MvPolynomial
variable {D : w063846} {Γ Λ : Subgroup (w473129 D.n)} {k j r : ℕ} {f : w196953 D.L D.y₀ → ℂ} {θ : Fin r → w196953 D.L D.y₀ → ℂ} {J J' : w295602 D.n ℝ}
  {B B' : w196953 D.L D.y₀}
variable (Γ k) in
def v141761 : Submodule ℂ (w196953 D.L D.y₀ → ℂ) where
  carrier := {f | w232148 D.L D.y₀ Γ k f}
  add_mem' := w686981
  zero_mem' := w559472
  smul_mem' := fun c f h => by
    have := w186820 (f := fun _ => c) (k := 0) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖c‖ ^ 2, fun _ _ _ => by simp⟩ h
    rw [zero_add] at this
    exact this
theorem w079639 (l : Λ ≤ Γ) (h : w232148 D.L D.y₀ Γ k f) : w232148 D.L D.y₀ Λ k f := ⟨h.1, h.2, fun γ u => h.3 γ (l u), h.4⟩
theorem w211252 (h : ∀ i, w232148 D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    w232148 D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, P.coeff m • ∏ i ∈ m.support, θ i ^ m i from funext fun B => by simp [eval_eq]]
  refine (v141761 Γ (k * j)).sum_mem fun m u => (v141761 Γ _).smul_mem _ ?_
  rw [← show ∑ i ∈ m.support, m i = j from by_contra fun z => mem_support_iff.1 u (p.coeff_eq_zero z), Finset.mul_sum]
  exact w426605 _ fun i => w468676 (h i) _
def w550987 (f : w196953 D.L D.y₀ → ℂ) (J : w295602 D.n ℝ) : Prop := ∀ B, w012146 D.L D.y₀ J B → f B = 0
theorem v754230 (lv : F.w249175) (l : Λ ≤ Γ) (g : Γ ≤ D.w499190 1) (h : (Λ.subgroupOf (D.w499190 1)).FiniteIndex) : v724242 D.L D.y₀ Γ :=
  ⟨fun _ u => v568754.v905798 lv (g u), _, Set.finite_range fun q : D.w499190 1 ⧸ Λ.subgroupOf (D.w499190 1) => q.out.1, fun γ u =>
    ⟨_, ⟨(⟨γ, v568754.w648609 lv u⟩ : D.w499190 1), rfl⟩, l (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))⟩⟩
theorem fin (lv : F.w249175) (w357546 : v568754.w846000) (w131407 : w399838.B.w645653) (a : v724242 D.L D.y₀ Γ) {ι : Type} (g : ι → w196953 D.L D.y₀ → ℂ)
    (h : ∀ i, ∃ k, w232148 D.L D.y₀ Γ k (g i)) : ∃ s : Set ι, s.Finite ∧ ∀ J ∈ D.X, (∀ i ∈ s, w550987 (g i) J) → ∀ i, w550987 (g i) J := by
  obtain ⟨_, ⟨s, u, rfl⟩, m⟩ := (w131407 D Γ a).1.wf ((fun s : Set ι => {J ∈ D.X | ∀ i ∈ s, w550987 (g i) J}) '' {s | s.Finite})
    ⟨_, ∅, Set.finite_empty, rfl⟩ (Set.forall_mem_image.2 fun s _ => (w357546 D Γ (fun γ u => v568754.w648609 lv (a.1 γ u)) _).1
      ⟨g '' s, Set.forall_mem_image.2 fun i _ => h i, Set.ext fun J => and_congr_right fun _ =>
        ⟨fun z => Set.forall_mem_image.2 z, fun z i v => z _ ⟨i, v, rfl⟩⟩⟩)
  exact ⟨s, u, fun J x y i => (m ⟨insert i s, u.insert i, rfl⟩ (fun _ z => ⟨z.1, fun i v => z.2 i (.inr v)⟩) ⟨x, y⟩).2 i (.inl rfl)⟩
variable (fr : v568754.w640954)
include fr
theorem v224196 (u : w012146 D.L D.y₀ J B) (v : w012146 D.L D.y₀ J B') (k : ℕ) : ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ f, w232148 D.L D.y₀ Γ k f → f B' = s * f B := by
  obtain ⟨B₀, T, d, _, -, -, -, h⟩ := fr D
  obtain ⟨w, w579066, w247127, -⟩ := ((h J u.1).2.2.2.2.2 B u).2
  obtain ⟨w', w187560, w850106, -⟩ := ((h J u.1).2.2.2.2.2 B' v).2
  refine ⟨w.det ^ k / w'.det ^ k, div_ne_zero (pow_ne_zero k w579066) (pow_ne_zero k w187560), fun Γ f a => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k w187560), mul_comm (w.det ^ k)]
  exact ((congrArg (f · * _) w850106).trans (a.wt _ _ (h J u.1).1 w' w187560)).trans ((congrArg (f · * _) w247127).trans (a.wt _ _ (h J u.1).1 w w579066)).symm
variable (h : ∀ i, w232148 D.L D.y₀ Γ k (θ i))
include h
theorem w956462 (u : w012146 D.L D.y₀ J B) {x} : x ∈ v439092 D.L D.y₀ θ {J} ↔ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B :=
  ⟨by
    rintro ⟨_, rfl, B', v, s, s0, rfl⟩
    obtain ⟨t, t0, e⟩ := v224196 fr u v k
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => by rw [e Γ _ (h i), mul_assoc]⟩, fun e => ⟨J, rfl, B, u, e⟩⟩
theorem w063828 (σ : ℂ ≃+* ℂ) (u : w012146 D.L D.y₀ J B) (v : w012146 D.L D.y₀ J' B') {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, σ (θ i B) = s * θ i B') :
    (σ ∘ ·) '' v439092 D.L D.y₀ θ {J} = v439092 D.L D.y₀ θ {J'} := Set.ext fun x => by
  simp only [Set.mem_image, w956462 fr h u, w956462 fr h v]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, t0, rfl⟩, rfl⟩
    exact ⟨σ t * s, mul_ne_zero (by simpa using t0) s0, funext fun i => by simp [e, mul_assoc]⟩
  · rintro ⟨t, t0, rfl⟩
    exact ⟨_, ⟨σ.symm (t * s⁻¹), by simp [t0, s0], rfl⟩, funext fun i => by simp [e, mul_assoc, s0]⟩
end w399838.w881619.w523430
