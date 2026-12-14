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
  obtain ⟨g, -, hg⟩ := h
  filter_upwards [hg, full] with J hg w513829
  rw [eq_top_iff, ← w513829]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (hg x hx).1, (hg x hx).2.symm⟩
theorem w038050 (A : v746865) (ρ : Type) [Fintype ρ] : w322504.w553964 (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [w322504.w038050, A.mass, mul_one]
theorem w197264.w406828 (h : w197264 a X' t' X t) (full : v359527 X' t') :
    w503960 σ (w907786 d X' t') fun J => w907786 d X t J + Fintype.card ρ * a * σ.u J := by
  obtain ⟨g, hg, hS⟩ := id h
  refine w503960.v058612 (K := Fintype.card ρ + 1) (by positivity) fun ε hε => ?_
  filter_upwards [hS, full, h.v034729 full, hg ε hε, (w467740.w551685 X X').w549371 (div_pos hε three_pos)]
    with J hS hJ' w513829 w564648 w575453
  have := d.v454453 (X.word J) (X'.word J) (Real.exp_pos _) w564648
    (v750146.2 fun x hx => (hS x hx).1)
    (fun x hx => by simp [w234840, w963817, (hS x hx).2]) (hJ'.trans w513829.symm)
  rw [w513829, w038050, Real.log_exp] at this
  simp only [w907786, Fintype.card_sum] at *
  nlinarith
theorem w197264.v414092 (h : w197264 a X' t' X t) (full : v359527 X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => w907786 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => w907786 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.w406828 d full).v414092 h' <|
    (h''.add (w528323 σ _)).congr fun _ => (add_div _ _ _).symm
theorem w197264.w755879 (h : w197264 0 X' t' X t) (full : v359527 X' t') :
    w503960 σ (w907786 d X' t') (w907786 d X t) := by
  simpa using h.w406828 d full
theorem w420718 {s : X'.v460876 ρ'} (w : X'.v460876 ρ) (full : v359527 X t) (w350270 : v359527 X' s) :
    w503960 σ (fun J => w907786 d X t J + w907786 d X' s J)
      (w907786 d (X.v678372 X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, w350270, (w467740.w551685 X X').w549371 hε] with J w513829 hJ' w575453
  have := d.w881442 (X.word J) (X'.word J) (w J) w513829 hJ'
  simp only [w907786, Fintype.card_sum] at *
  linarith
theorem w013190 {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.v968609 S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.w921249 S' t' = d.w921249 S t := by
  classical
  have ha : w223589 ℚ e = w996693 ℚ e.symm := by ext; simp [w223589, w996693, Equiv.eq_symm_apply]
  obtain rfl : t' = t.submatrix id e.symm := by ext k i; simpa using ht k (e.symm i)
  rw [show S' = v639631 e S from v747052.Sub.ext fun x => by
    simp [hm, ha, -w747602, w491894, Equiv.comp_symm_eq]]
  exact d.w135930 e (.refl ρ) hS t

theorem w748652 (φ : ℝ) : v359527 (w467740.top A σ ρ) (w893033 σ ρ φ) := by
  classical
  exact .of_forall fun J => v747052.Sub.v554012 (s := (w990057 (σ.u J) (-φ))⁻¹ • 1)
    (by simp [w893033, (w317509 _ _).ne'])
theorem w409249 (φ : ℝ) :
    Tendsto (fun J => w907786 d (w467740.top A σ ρ) (w893033 σ ρ φ) J / σ.u J) σ.𝒰
      (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((w320129 σ (-φ)).const_mul (Fintype.card ρ : ℝ)).congr fun J => ?_
  rw [w907786, w893033, d.w372065 w515103 _ (w317509 _ _).ne', d.w092019 w515103, v747052.Sub.v117787,
    w038050, abs_of_pos (by exact_mod_cast w317509 _ _), zero_add, mul_div_assoc]
omit [Fintype ρ] in
theorem w197264.v994885 (t : X.v460876 ρ) (ϑ w769879 : ℝ) :
    w197264 (w769879 - ϑ) X (fun J => w990057 (σ.u J) w769879 • t J) X fun J => w990057 (σ.u J) ϑ • t J := by
  refine .v464556 (c := fun J => w990057 (σ.u J) w769879 * (w990057 (σ.u J) ϑ)⁻¹)
    (sub_eq_add_neg w769879 ϑ ▸ (w730006 σ w769879).mul (w153428 σ ϑ)) fun J => ?_
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ (w317509 _ _).ne', mul_one]
theorem w088014 (φ φ' : ℝ) :
    w197264 (φ - φ') (w467740.top A σ ρ) (w893033 σ ρ φ') (w467740.top A σ ρ) (w893033 σ ρ φ) := by
  classical
  exact (w197264.v994885 (X := w467740.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
theorem w771498.w688137 {c : ℝ} (h : w771498 σ c t) : w197264 0 X t (w467740.top A σ ρ) (w893033 σ ρ (-c)) := by
  classical
  refine ⟨fun J => (w990057 (σ.u J) c)⁻¹ • t J, by simpa using w771498.smul (w153428 σ c) h, ?_⟩
  exact .of_forall fun J x _ => ⟨v900321 _, by
    rw [w808132, neg_neg, w744018, smul_smul, mul_inv_cancel₀ (w317509 _ _).ne', one_smul]⟩
theorem w963898 {φ φ' : ℝ} (h : w197264 0 (w467740.top A σ ρ) (w893033 σ ρ φ) X t)
    (h' : w197264 0 X t (w467740.top A σ ρ) (w893033 σ ρ φ')) :
    Tendsto (fun J => w907786 d X t J / σ.u J) σ.𝒰 (𝓝 (w973788 σ.𝒰 fun J => w907786 d X t J / σ.u J)) :=
  w561805 (h.w755879 d (w748652 φ)) (h'.w755879 d (h.v034729 (w748652 φ)))
    (w409249 d φ) (w409249 d φ')
end w113337
end w357961
