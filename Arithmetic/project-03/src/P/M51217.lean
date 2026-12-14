module
public import P.M37285

@[expose] public section
namespace w439130.v875870.w230808
open w667230 w439130.V.w052580

private theorem v678537 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, v760769 hL]
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

theorem w371360 (hL : w110534) (hB : w558349) {k : Type} [Field k] [NumberField k]
    {V : w667230 k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : w462873 U t) {g h : V.K} {e : ℕ}
    (hg : ∀ y ∈ U.1, w078076 y g) (hgh : ∀ y ∈ U.1, w078076 y (g ^ e * h)) (N M : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F), P.pt ∈ U.1 →
      w078076 P.pt h → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.v080867 g) →
        w.norm (P.v080867 h) ≤ w.bound N' := by
  have w228127 : g ^ e * h ∈ Algebra.adjoin k (Set.range t) := (ht _).1 hgh
  obtain ⟨N₁, hN₁⟩ := hB k V (Fin s) t (g ^ e * h) w228127 N
  refine ⟨N₁ * M ^ e, fun F _ _ _ P w hP hh w187204 w998494 => ?_⟩
  have hreg : ∀ j, w078076 P.pt (t j) := fun j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hle := (hN₁ F P w hreg w187204).2
  have w220496 : w078076 P.pt g := hg _ hP
  rw [P.w289981 ((w461946 P.pt).pow_mem w220496 e) hh, w797314 P w220496] at hle
  have hnorm := (hL F).1 w
  have hbound := (hL F).2.1 w
  rw [(hnorm _ _).1, v678537 hL] at hle
  rw [(hbound N₁ (M ^ e)).2.1, w312872 hL]
  have hM : 0 ≤ w.bound M := zero_le_one.trans (hbound M 1).1
  have w313712 : 1 ≤ w.bound M ^ e * w.norm (P.v080867 g) ^ e := by
    rw [← mul_pow]
    exact one_le_pow₀ w998494
  calc w.norm (P.v080867 h) ≤ w.bound M ^ e * w.norm (P.v080867 g) ^ e * w.norm (P.v080867 h) :=
        le_mul_of_one_le_left (hnorm _ 0).2.2.1 w313712
    _ = w.bound M ^ e * (w.norm (P.v080867 g) ^ e * w.norm (P.v080867 h)) := mul_assoc _ _ _
    _ ≤ w.bound M ^ e * w.bound N₁ := mul_le_mul_of_nonneg_left hle (pow_nonneg hM e)
    _ = w.bound N₁ * w.bound M ^ e := mul_comm _ _

end w439130.v875870.w230808
