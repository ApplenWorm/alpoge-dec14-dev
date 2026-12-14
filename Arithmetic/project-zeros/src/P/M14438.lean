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
  obtain ⟨hint, htop, hbot⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [w440119, w440119, hint a]
  · rw [w440119, htop]
    exact w322504.w481802 le_top (w221558 u _).ge
  · rw [w440119, hbot, v747052.Sub.w257148]

theorem w844688 {S : w366606 M} {m : ℕ} (hS : S.tow067741.w083006 m) (n : ℕ) (l : OnePoint K) :
    w327685 (((2 * n : ℕ) : ℝ≥0) • S.w132972 l) (2 * n * m) := by
  rw [w366606.w132972, ← w777593]
  exact w120617 _ (hS.w155751 n)

theorem w894768 (S : w366606 M) (l : OnePoint K) : w225675 (S.w132972 l) = w225675 S.tow067741.v204373 := by
  have h := w767119 (S.ρ (w543479 l)) S.tow067741.v204373 S.tow067741.v204373
  rw [w206583, w206583] at h
  exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem w920801 [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = v343061 p v) (z : OnePoint K → w559729 M)
    (D : v999155 M C.card) (hg : ∀ v, D.g v = w004295 (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (v343061 p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    w926984 p (C.map (v343061 p)) z (v343061 p s) = D.v565840.v892529 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • v343061 (K := K) p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  have key := w678198 (p := p) (N := (C.map (v343061 p)).image (γ⁻¹ • ·)) (z := fun v => z (γ • v))
    (s := ((b s : K) : OnePoint K)) γ
  simp only [Finset.image_image, Function.comp_def, smul_inv_smul, Finset.image_id', hb] at key
  rw [key, w986345 (p := p) (D := D) (nd := fun v => (b (C.equivFin.symm v) : OnePoint K))]
  · rfl
  · intro w
    simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨v, w573381, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨v, w573381⟩, by simp [back]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm i).2, rfl⟩, back _⟩
  · intro v
    simp [v999155.v957874, hg, w004295, v749107]
  · intro v
    simp [hz, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem w662444 (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → w559729 M) (hz : ∀ v ∈ C, ∃ R, w327685 (z (v343061 p v)) R) : ∃ D : v999155 M C.card,
      (∀ v, D.g v = w004295 (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (v343061 p (C.equivFin.symm v)) := by
  choose! R hR using hz
  refine ⟨⟨fun v => w004295 (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w hvw => ?_,
    fun v => z (v343061 p (C.equivFin.symm v)), fun v => R (C.equivFin.symm v),
    fun v => hR _ (C.equivFin.symm v).2⟩, fun _ => rfl, fun _ => rfl⟩
  · simp [w004295, Matrix.det_fin_two]
  · intro h
    apply hb.ne fun e => hvw (C.equivFin.symm.injective (Subtype.ext e))
    simpa [w004295] using h.symm

theorem w496992 {S : w366606 M} {m : ℕ} (hS : S.tow067741.w083006 m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (w814347 : w912014 (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → w559729 M} (int : ∀ v ∈ C, ∃ R, w327685 (z (v343061 p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.v240138 ((z (v343061 p v)).step a))
    (hz : ∀ v ∈ C, z' (v343061 p v) = ((2 * n v : ℕ) : ℝ≥0) • S.w132972 (v343061 p v) ⊞₂ z (v343061 p v)) (s : OnePoint (ZMod p)) :
    w926984 p (C.map (v343061 p)) z' (v343061 p s) = ((w203314 (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.w132972 (v343061 p (w689577 f g s)) ⊞₂ w926984 p (C.map (v343061 p)) z (v343061 p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := w229618 (algebraMap (ZMod p) K)
  have hb' : ∀ v, γ • (b v : OnePoint K) = v343061 p v := hb
  have w958486 : Function.Injective b := fun v w h => (v343061 p).injective (by rw [← hb', ← hb', h])
  have w318804 : ∀ v ∈ C, ∃ R, w327685 (z' (v343061 p v)) R := fun v w573381 => by
    obtain ⟨R, hR⟩ := int v w573381
    rw [hz v w573381]
    exact ⟨_, (w844688 hS (n v) _).box hR⟩
  obtain ⟨D, hg, w201816⟩ := w662444 p C w958486 z int
  obtain ⟨D', hg', w737349⟩ := w662444 p C w958486 z' w318804
  obtain ⟨F, G, hFG, w328243, w107972, w113067⟩ :=
    w050913 (algebraMap (ZMod p) K) w814347 γ (fun v => (b v : OnePoint K)) hb
  have w775088 : ∀ v, v343061 (K := K) p v = v.map (algebraMap (ZMod p) K) := fun _ => rfl
  have w121142 := fun F' G' : K[X] => w298427 (fun v => 2 * n v) C (fun v => (b v : OnePoint K))
      (fun v => v.map (algebraMap (ZMod p) K)) F' G'
  have key := w366606.w924053 S hS D D' (fun v => b (C.equivFin.symm v))
    (fun v => (C.equivFin.symm v : OnePoint (ZMod p)).map (algebraMap (ZMod p) K))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v a => by rw [w201816]; exact hy _ (C.equivFin.symm v).2 a)
    (fun v => by rw [w737349, w201816, ← w775088]; exact hz _ (C.equivFin.symm v).2) hFG
    (fun f' g' h => by rw [w121142, w121142, w328243]; exact w113067 f' g' h) (b s)
  rw [w920801 p C hb' z' D' hg' w737349 s, w920801 p C hb' z D hg w201816 s, key, w121142, w328243, w107972, w775088]

end w357961.w080701.w011453
