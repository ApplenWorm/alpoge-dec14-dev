module
public import P.M37285

@[expose] public section
namespace w439130.v875870.w230808
open w667230 w439130.V.w052580

theorem w057872 (hL : w110534) (hB : w558349) {k : Type} [Field k] [NumberField k]
    {V : w667230 k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : w462873 U t) {n : ℕ}
    (g c : Fin n → V.K) (hg : ∀ a, ∀ y ∈ U.1, w078076 y (g a)) (hc : ∀ a, ∀ y ∈ U.1, w078076 y (c a))
    (w783857 : ∑ a, c a * g a = 1) (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F), P.pt ∈ U.1 →
      (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) → ∃ a, 1 ≤ w.bound M * w.norm (P.v080867 (g a)) := by
  classical
  have hreg : ∀ y ∈ U.1, ∀ j, w078076 y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  choose N' hN' using fun a => hB k V (Fin s) t (c a) ((ht (c a)).1 (hc a)) N
  refine ⟨2 ^ n * ∏ a, N' a, ?_⟩
  intro F _ _ _ P w hP w700477
  have hcg : ∀ a, w078076 P.pt (c a * g a) := fun a => (w461946 P.pt).mul_mem (hc a _ hP) (hg a _ hP)
  have hsum : ∑ a, P.v080867 (c a) * P.v080867 (g a) = 1 := by
    have h1 : P.v080867 (∑ a, c a * g a) = 1 := by
      rw [w783857, ← map_one (algebraMap k V.K), P.v728586, map_one]
    rw [w963184 P _ hcg] at h1
    simpa only [P.w289981 (hc _ _ hP) (hg _ _ hP)] using h1
  obtain ⟨a, ha⟩ := w328921 hL w _ hsum
  refine ⟨a, ?_⟩
  obtain ⟨hmul, -, -, -, -⟩ := (hL F).1 w (P.v080867 (c a)) (P.v080867 (g a))
  have hg0 : 0 ≤ w.norm (P.v080867 (g a)) := ((hL F).1 w (P.v080867 (g a)) 0).2.2.1
  have h2 : 1 ≤ w.bound (2 ^ n) := ((hL F).2.1 w (2 ^ n) 1).1
  have hc' : w.norm (P.v080867 (c a)) ≤ w.bound (∏ b, N' b) :=
    ((hN' a F P w (hreg _ hP) w700477).2).trans (w317131 hL w N' a)
  rw [((hL F).2.1 w (2 ^ n) (∏ b, N' b)).2.1, mul_assoc]
  rw [hmul] at ha
  calc 1 ≤ w.bound (2 ^ n) * (w.norm (P.v080867 (c a)) * w.norm (P.v080867 (g a))) := ha
    _ ≤ w.bound (2 ^ n) * (w.bound (∏ b, N' b) * w.norm (P.v080867 (g a))) := by
      gcongr

end w439130.v875870.w230808
