import P.M90018

set_option autoImplicit false
noncomputable section

namespace w872523.P.v870906
open Matrix

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem mono {L : w911996 Γ ι} {L' : w911996 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (h : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := by
  obtain ⟨h1, h2⟩ := h
  show v930430 ℝ a * L.j = L'.j * v930430 ℝ a ∧ ∀ s ∈ Δ, v930430 w603599 a * L.ρ s = L'.ρ s * v930430 w603599 a
  exact ⟨h1, fun s _ => h2 s (Subgroup.mem_top s)⟩

theorem comp {L₁ : w911996 Γ ι} {L₂ : w911996 Γ κ} {L₃ : w911996 Γ μ} {Δ : Subgroup Γ} {a : Matrix μ κ ℤ}
    {b : Matrix κ ι ℤ} (ha : a ∈ Hom L₂ L₃ Δ) (hb : b ∈ Hom L₁ L₂ Δ) : a * b ∈ Hom L₁ L₃ Δ := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨w747348, w583709⟩ := hb
  show v930430 ℝ (a * b) * L₁.j = L₃.j * v930430 ℝ (a * b) ∧
    ∀ s ∈ Δ, v930430 w603599 (a * b) * L₁.ρ s = L₃.ρ s * v930430 w603599 (a * b)
  refine ⟨?_, fun s hs => ?_⟩
  · rw [w099627, Matrix.mul_assoc, w747348, ← Matrix.mul_assoc, a1, Matrix.mul_assoc]
  · rw [w099627, Matrix.mul_assoc, w583709 s hs, ← Matrix.mul_assoc, a2 s hs, Matrix.mul_assoc]

end w872523.P.v870906

open w872523 w872523.P.v870906 Matrix in
theorem w872523.P.v233583 (hS : w627975) : w369628 := by
  intro Γ ι _ _ _ L Δ X hF n H hH
  obtain ⟨L₁, T, hT, T', hT', h1, h2, hΛ⟩ := hS Γ ι L n H hH
  obtain ⟨N, hNX, w595136, hP⟩ := hF L₁ ⟨rfl, T, hT, n, n.pos, T', h1⟩
  refine ⟨N, w595136, hNX, fun x hx => ?_⟩
  have hq : ∀ i, ∃ q : ι → ℤ, x *ᵥ (fun b => T b i) = (n : ℕ) • (T *ᵥ q) := by
    intro i
    have hc : (fun b => T b i) = T *ᵥ Pi.single i 1 := by
      ext b; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨m', hm', he⟩ := hx (fun b => T b i) ((hΛ _).2 ⟨_, hc⟩)
    obtain ⟨q, rfl⟩ := (hΛ m').1 hm'
    exact ⟨q, he⟩
  choose q hq using hq
  let x₁ : Matrix ι ι ℤ := Matrix.of fun a i => q i a
  have w254762 : x * T = (n : ℕ) • (T * x₁) := by
    ext a i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, x₁] using congrFun (hq i) a
  have h3 : T * x₁ * T' = x := by
    have e : (n : ℕ) • (T * x₁ * T') = (n : ℕ) • x := by
      rw [← smul_mul_assoc, ← w254762, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.mul_one]
    ext a b
    have := congrFun (congrFun e a) b
    simpa [n.ne_zero] using this
  obtain ⟨y₁, hy₁, hy⟩ := hP x₁
  refine ⟨T * y₁ * T', comp (comp (mono hT) hy₁) (mono hT'), fun m hm => ?_, fun z hz => ?_⟩
  · obtain ⟨q', rfl⟩ := (hΛ m).1 hm
    refine ⟨T *ᵥ (y₁ *ᵥ q'), (hΛ _).2 ⟨_, rfl⟩, ?_⟩
    have e : T * y₁ * T' * T = (n : ℕ) • (T * y₁) := by
      rw [Matrix.mul_assoc (T * y₁), h1, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, e, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  · have hz₁ : T' * z * T ∈ Hom L₁ L₁ Δ := comp (comp (mono hT') hz) (mono hT)
    rw [← h3, show (N • (T * x₁ * T') - T * y₁ * T') * z = T * ((N • x₁ - y₁) * (T' * z)) by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, smul_mul_assoc, Matrix.mul_smul],
      Matrix.trace_mul_comm, Matrix.mul_assoc]
    exact hy _ hz₁
