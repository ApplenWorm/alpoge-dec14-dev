import P.M97374
import P.M69646

set_option autoImplicit false
noncomputable section
namespace w872523.P.w833579
open w630365 CategoryTheory AlgebraicGeometry MonObj w872523 Matrix

variable {K : w186652} {A B : w864268 K} {g g' : ℕ}

theorem w264820 (Φ : w196953 A g) (Φ' : w196953 B g') (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)) (hT : w434997 Φ.L Φ'.L X) :
    w739229 X A B := by
  obtain ⟨N, w595136, hNX, hN⟩ := hT
  refine ⟨N, w595136, hNX, fun n hn φ hφ w779677 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have w796801 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.w560527 m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := w398146 (Φ.t m) (Φ'.t m) (Φ.w560527 m).2 (Φ'.w560527 m).1 (Φ'.w560527 m).2 hφ
  have hc : ∀ s, M * w293067 m (Φ.L.ρ s) = w293067 m (Φ'.L.ρ s) * M := by
    intro s
    refine w063753 (Φ'.t m) (Φ'.w560527 m).1 fun p => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← Φ'.law, ← hM, ← Φ.law]
    exact w779677 s _ (w796801 p)
  obtain ⟨a, haU, ha⟩ := hN m M hc
  obtain ⟨f, hf⟩ := hD.mor a haU
  refine ⟨f, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.w560527 m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  refine (hf m p).trans ?_
  rw [ha, smul_mulVec, ofAdd_nsmul, map_pow, ← hM]

theorem w300957 (Φ : w196953 A g) (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤)) (hI : w671985 Φ.L X) :
    v693855 X A := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  obtain ⟨N, w595136, hNX, hN⟩ := hI m
  refine ⟨N, w595136, hNX, fun φ hφ w900903 => ?_⟩
  have w796801 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.w560527 m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := w398146 (Φ.t m) (Φ.t m) (Φ.w560527 m).2 (Φ.w560527 m).1 (Φ.w560527 m).2 hφ
  have hc : ∀ u ∈ Hom Φ.L Φ.L ⊤, M * v930430 (ZMod m) u = v930430 (ZMod m) u * M := by
    intro u hu
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine w063753 (Φ.t m) (Φ.w560527 m).1 fun p => ?_
    have h1 := hf m (M *ᵥ p)
    have h2 := hf m p
    have h3 := w900903 f (Φ.t m (Multiplicative.ofAdd p)) (w796801 p)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← h1, ← hM, ← h2]
    exact h3
  obtain ⟨l, hl⟩ := hN M hc
  refine ⟨l, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.w560527 m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  rw [hM, ← map_pow, ← ofAdd_nsmul, ← smul_mulVec, hl]
  clear hl
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_mulVec, ofAdd_add, map_mul]
    rw [ih, Φ.law]

end w872523.P.w833579

theorem w872523.P.w225839 : w872523.w112912 := fun _ _ _ _ _ _ Φ Φ' X =>
  ⟨w872523.P.w833579.w264820 Φ Φ' X, w872523.P.w833579.w300957 Φ X⟩
