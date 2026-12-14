import P.M72208
import P.M81736
import P.M37784

namespace w595962

open w242173.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : v748001 g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace v748001

private theorem v907411.add (h : X.v907411 F) (h' : X.v907411 G) : X.v907411 (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [w242173.K.v159054, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

private theorem w290905.add (h : X.w290905 σ F F') (h' : X.w290905 σ G G') :
    X.w290905 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

private theorem w290905.smul (h : X.w290905 σ F F') (c : ℂ) :
    X.w290905 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

private theorem w290905.symm (h : X.w290905 σ F F') : X.w290905 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

private theorem v907411.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.v907411 F) (h' : X.v907411 G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := w803867 (h.add (h'.smul (-1))).v262091 M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

private theorem w290905.v633342 (h : X.w290905 σ F F') (h' : X.w290905 σ F F'')
    (t : X.v907411 F') (t' : X.v907411 F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := w767608 σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def w526344 : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | X.v907411 F ∧ ∀ σ : Γ, ∃ F', X.v907411 F' ∧ X.w290905 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.v907411 0 := ⟨by simpa using X.w499241.w499379.smul 0, fun l _ => funext fun a => by simp [v159054]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

theorem w731751 (σ : Γ) (w : X.w526344) :
    ∃ w' : X.w526344, X.w290905 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem w917216 : ∃ a : Γ → X.w526344 →+ X.w526344, (∀ σ w, X.w290905 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using w731751 (X := X)
  have u : ∀ σ (w w' : X.w526344), X.w290905 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).v633342 h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

private theorem w773997.v251235 (M₀ : M ≠ 0) (h : X.w773997 M B F) (e : X.w290905 σ F F') :
    X.w773997 M B F' where
  w363672 n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := w767608 σ n₀ hx
    rw [e' _ _ e]
    exact (h.w363672 n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := w767608 σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end v748001

theorem v748001.w401965 (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.v149832 M B ω) {c : ℂ} (c₀ : c ≠ 0)
    (low : ∀ b, X.w773997 M B (c • X.v414582 b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 → σ.1 (c * X.v414582 b x) = c * X.v414582 b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → V (Fin g) → ℂ, X.w528823 ψ ∧
      ∀ i, X.w773997 M (w764789 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := w578874 h.orbit
  obtain ⟨a, ha, mul, lin⟩ := w917216 (X := X)
  let w : w529675 (Fin g) (16 * k) → X.w526344 := fun b =>
    c • ⟨X.v414582 b, w415959 b, fun σ => w848908 σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).w293580 M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : w529675 (Fin g) (16 * k) × Fin r → X.w526344 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (w529675 (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.w773997 M B (a (s j) (w b)).1 := fun b j => (low b).v251235 M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.w526344.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.v414582 b = c⁻¹ • X.w526344.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).v021012.pow _).mul ((lw _ j).w363672 n x n₀ hx)
  · beta_reduce
    rw [val]
    exact w623600.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end w595962
