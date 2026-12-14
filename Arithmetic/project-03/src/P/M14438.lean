module

public import P.M89266
public import P.M90152
import P.M78635

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace w357961.w080701.w011453
open w903466 w904492 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w120617 (u : M.tov747052.w775052ˣ) {x : M.F} {R : ℕ} (h : w327685 x R) : w327685 (w610807 u x) R := by
  refine ⟨fun a => by rw [w440119, w440119, ← h.1], ?_, ?_⟩
  · rw [w440119, h.2.1]
    exact w322504.w481802 le_top (w221558 u _).ge
  · rw [w440119, h.2.2, v747052.Sub.w257148]

theorem w844688 {S : w366606 M} {m : ℕ} (hS : S.tow067741.w083006 m) (n : ℕ) (l : OnePoint K) :
    w327685 (((2 * n : ℕ) : ℝ≥0) • S.w132972 l) (2 * n * m) := by
  rw [w366606.w132972, ← w777593]
  exact w120617 _ (hS.w155751 n)

theorem w894768 (S : w366606 M) (l : OnePoint K) : w225675 (S.w132972 l) = w225675 S.tow067741.v204373 := by
  rw [← sq_eq_sq₀ (w603083 _) (w603083 _), ← w206583, ← w206583, w366606.w132972, w767119]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem w920801 [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = v343061 p v) (z : OnePoint K → w559729 M)
    (D : v999155 M C.card) (hg : ∀ v, D.g v = w004295 (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (v343061 p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    w926984 p (C.map (v343061 p)) z (v343061 p s) = D.v565840.v892529 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • v343061 p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  rw [← w678198 p _ z _ γ⁻¹, back]
  refine w986345 p _ _ _ D (fun v => (b (C.equivFin.symm v) : OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply, back]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm u).2, rfl⟩, back _⟩
  · simp [v999155.v957874, hg, w004295, v749107]
  · rw [hz, inv_inv, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem w662444 (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → w559729 M) (hz : ∀ v ∈ C, ∃ R, w327685 (z (v343061 p v)) R) : ∃ D : v999155 M C.card,
      (∀ v, D.g v = w004295 (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (v343061 p (C.equivFin.symm v)) := by
  choose R hR using fun v : Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => w004295 (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w h => ?_, _, R, hR⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rw [w554659]; exact one_ne_zero
  · simpa [w004295, hb.eq_iff, Subtype.val_inj, eq_comm] using h

theorem w496992 {S : w366606 M} {m : ℕ} (hS : S.tow067741.w083006 m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (w814347 : w912014 (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → w559729 M} (int : ∀ v ∈ C, ∃ R, w327685 (z (v343061 p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.v240138 ((z (v343061 p v)).step a))
    (hz : ∀ v ∈ C, z' (v343061 p v) = ((2 * n v : ℕ) : ℝ≥0) • S.w132972 (v343061 p v) ⊞₂ z (v343061 p v)) (s : OnePoint (ZMod p)) :
    w926984 p (C.map (v343061 p)) z' (v343061 p s) = ((w203314 (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.w132972 (v343061 p (w689577 f g s)) ⊞₂ w926984 p (C.map (v343061 p)) z (v343061 p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := w229618 (algebraMap (ZMod p) K)
  have inj : Function.Injective b := fun v w h => (v343061 (K := K) p).injective (by
    rw [← show γ • (b v : OnePoint K) = v343061 p v from hb v, h]; exact hb w)
  obtain ⟨F, G, co, w938749, val, max⟩ := w050913 (algebraMap (ZMod p) K) w814347 γ (fun v => b v) hb
  obtain ⟨D, hg, hD⟩ := w662444 p C inj z int
  obtain ⟨D', hg', hD'⟩ := w662444 p C inj z' fun v w573381 => by
    obtain ⟨R, hR⟩ := int v w573381
    exact ⟨_, hz v w573381 ▸ (w844688 hS _ _).box hR⟩
  have idx := w298427 (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (v343061 p)
  have := S.w924053 hS D D' (fun v => b (C.equivFin.symm v)) (fun v => v343061 p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD, hD', hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx, idx]; exact (max F' G' h).trans w938749.ge) (b s)
  rw [w920801 p C hb z D hg hD, w920801 p C hb z' D' hg' hD', this, idx, val]
  exact congrArg (fun t : ℤ => (t.toNat : ℝ≥0) • _ ⊞₂ _) w938749

end w357961.w080701.w011453
