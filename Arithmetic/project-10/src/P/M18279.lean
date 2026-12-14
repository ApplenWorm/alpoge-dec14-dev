module
public import P.M81287
public import P.M60707
public import P.M30294

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem w151527 : w137503 := by
  intro hE hO hC hA hL hT M f a c L hM hc ha hf hP
  obtain ⟨B, hBc, hB⟩ := hC M f a c L hM hc ha hf hP
  set K : ℝ := 4 * π ^ 2 * (c : ℝ) ^ 2 * w105180 f with hK
  have w035544 : 0 < w584664 L := (hL L (fun _ => 0) 0 aemeasurable_const).2.2
  have key : ∀ (k : ℕ) (w₀ : ℂ), w703991 M a c L k w₀ → (k : ℝ) * w584664 L ≤ K := by
    intro k w₀ h₀
    have hsub : Bᶜ ⊆ {w | w703991 M a c L k w} :=
      w760609 (hO M f a c L k hM hc ha hf) ⟨w₀, h₀⟩ hBc
        (hB k)
    exact w250747 hE hA hL hT f hM hc ha hf hP hBc fun w hw => hsub hw
  have hK0 : 0 ≤ K / w584664 L := by
    have h0 : w703991 M a c L 0 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have := key 0 0 h0
    simp only [Nat.cast_zero, zero_mul] at this
    positivity
  set N : ℕ := ⌊K / w584664 L⌋₊ with hN
  have hle : ∀ w : ℂ, {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * w924160 a τ - w ∈ L.lattice}.encard ≤ N := by
    intro w
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ((N + 1 : ℕ) : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
        ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * w924160 a τ - w ∈ L.lattice}.encard := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hlt
    have h2 := key (N + 1) w (w426807 h1)
    have h3 : ((N + 1 : ℕ) : ℝ) ≤ K / w584664 L := by
      rw [le_div_iff₀ w035544]
      exact h2
    have h4 := Nat.lt_floor_add_one (K / w584664 L)
    push_cast at h3 h4
    linarith
  have hD : w822249 (Gamma0 M) a c L ≤ N := iSup_le hle
  have htop : w822249 (Gamma0 M) a c L ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hD
  refine ⟨(w822249 (Gamma0 M) a c L).toNat, (ENat.natCast_toNat htop).symm, ?_⟩
  have hDN : (w822249 (Gamma0 M) a c L).toNat ≤ N := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]
    exact hD
  calc ((w822249 (Gamma0 M) a c L).toNat : ℝ) * w584664 L
      ≤ (N : ℝ) * w584664 L := by gcongr
    _ ≤ K / w584664 L * w584664 L := by
      gcongr
      exact Nat.floor_le hK0
    _ = K := div_mul_cancel₀ K w035544.ne'

end w387988
