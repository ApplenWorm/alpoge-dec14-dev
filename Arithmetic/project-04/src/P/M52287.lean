module

public import P.M43336
public import P.M22145

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w113337
open v746865 v747052.Sub Matrix
variable {A : v746865} {σ : w584766} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : v622112 A)
  {a : ℝ} {X X' : w467740 A σ} {t : X.v460876 ρ} {t' : X'.v460876 ρ}

def w907786 (X : w467740 A σ) (t : X.v460876 ρ) (J : ℕ) : ℝ := d.w921249 (X.S J) (t J)

def v359527 (X : w467740 A σ) (t : X.v460876 ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem w197264.v034729 (h : w197264 a X' t' X t) (full : v359527 X' t') : v359527 X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem w038050 (A : v746865) (ρ : Type) [Fintype ρ] : w322504.w553964 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [w322504.w038050, A.mass, mul_one]

theorem w197264.w406828 (h : w197264 a X' t' X t) (full : v359527 X' t') :
    w503960 σ (w907786 d X' t') fun J => w907786 d X t J + Fintype.card ρ * a * σ.u J := by
  have w350270 := h.v034729 full
  obtain ⟨g, n, h⟩ := h
  refine .v058612 (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, w350270, n ε hε, (X.w456294.add X'.w456294).w549371 hε] with J h full w350270 n w894435
  have := d.v454453 (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (v750146.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [v747052.Sub.v205885, v747052.Sub.v860310, w234840, w963817, (h x hx).2, sub_self])
    (full.trans w350270.symm)
  rw [w350270, w038050, Real.log_exp] at this
  unfold w907786
  linarith

theorem w197264.v414092 (h : w197264 a X' t' X t) (full : v359527 X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => w907786 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => w907786 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.w406828 d full).v414092 h' (by simpa only [add_div] using h''.add (w528323 σ _))

theorem w197264.w755879 (h : w197264 0 X' t' X t) (full : v359527 X' t') : w503960 σ (w907786 d X' t') (w907786 d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.w406828 d full

theorem w420718 {s : X'.v460876 ρ'} (w : X'.v460876 ρ) (full : v359527 X t) (w350270 : v359527 X' s) :
    w503960 σ (fun J => w907786 d X t J + w907786 d X' s J) (w907786 d (X.v678372 X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, w350270, (X.w456294.add X'.w456294).w549371 hε] with J full w350270 w894435
  have := d.w881442 (X.word J) (X'.word J) (w J) full w350270
  unfold w907786
  linarith

theorem w013190 {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.v968609 S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.w921249 S' t' = d.w921249 S t := by
  have key : ∀ z : ι → A.M.W, v089970 A.M.W (w223589 ℚ e) z = fun k => z (e.symm k) :=
    w216599 e.symm _ (fun k => by simp [w223589]) fun k i h => by simp [w223589, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = v639631 e S := w998530 fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.w135930 e (Equiv.refl ρ) hS]

theorem w748652 (φ : ℝ) : v359527 (w467740.top A σ ρ) (w893033 σ ρ φ) := .of_forall fun J => by
  classical
  rw [w893033, w583701 (w317509 _ _).ne'.isUnit, v747052.Sub.v117787]

theorem w409249 (φ : ℝ) :
    Tendsto (fun J => w907786 d (w467740.top A σ ρ) (w893033 σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((w320129 σ (-φ)).const_mul _).congr fun J => ?_
  have pos := w317509 (σ.u J) (-φ)
  rw [w907786, w893033, d.w372065 w515103 _ pos.ne', d.w092019 w515103, v747052.Sub.v117787, w038050, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem w197264.v994885 (t : X.v460876 ρ) (ϑ w769879 : ℝ) :
    w197264 (w769879 - ϑ) X (fun J => w990057 (σ.u J) w769879 • t J) X fun J => w990057 (σ.u J) ϑ • t J :=
  .v464556 ((w730006 σ w769879).mul (w153428 σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (w317509 _ _).ne']

theorem w088014 (φ φ' : ℝ) : w197264 (φ - φ') (w467740.top A σ ρ) (w893033 σ ρ φ') (w467740.top A σ ρ) (w893033 σ ρ φ) := by
  classical
  exact (w197264.v994885 (X := w467740.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem w771498.w688137 {c : ℝ} (h : w771498 σ c t) : w197264 0 X t (w467740.top A σ ρ) (w893033 σ ρ (-c)) := by
  refine ⟨_, (h.smul (w153428 σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨v900321 _, ?_⟩⟩
  rw [w808132, w744018, smul_smul, mul_inv_cancel₀ (w317509 _ _).ne', one_smul]

theorem w963898 {φ φ' : ℝ} (h : w197264 0 (w467740.top A σ ρ) (w893033 σ ρ φ) X t)
    (h' : w197264 0 X t (w467740.top A σ ρ) (w893033 σ ρ φ')) :
    Tendsto (fun J => w907786 d X t J / σ.u J) σ.𝒰 (𝓝 (w973788 σ.𝒰 fun J => w907786 d X t J / σ.u J)) :=
  w561805 (h.w755879 d (w748652 φ)) (h'.w755879 d (h.v034729 (w748652 φ)))
    (w409249 d φ) (w409249 d φ')

end w113337
end w357961
