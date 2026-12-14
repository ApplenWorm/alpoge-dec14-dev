module

public import P.M15920
public import P.M12783
public import P.M14346
public import P.M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w589619

theorem w335864 (E : w541013 L) {m r i : ℕ} {G : ℕ → w263970 L} (hG : E.v524605 m r G) (hi : i ≤ r) :
    E.v887503 m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (by omega), fun j hj => hG.2.2 j (by omega)⟩, rfl⟩

theorem w439238 (E : w541013 L) {m r i q : ℕ} {G : ℕ → w263970 L} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (w677183 : (m : ℝ) ≤ E.Z) (hG : E.v524605 m r G) (hi : i ≤ r) (hq : w668408 E.w E.sc m q) :
    E.w323743 m (E.v500975 (G i)) q :=
  ⟨hm, hmn, w677183, w094313.w918175 E (w335864 E hG hi), hq⟩

end w589619

theorem bound (hH : v690086.w416668 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L), w192698 E m r₁ r₂ F F' → ∃ C : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)]
        (X : ∀ z, w131897 → w778835 E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → w262670 E m r₁ r₂ t q → E.w295295 X →
        E.w039934 F F' t q X ≤ C := by
  intro κ
  obtain ⟨c, hc⟩ := w184827.w621385 (L := L)
  refine ⟨c, fun E hE m r₁ r₂ F F' hS => ⟨(E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|), ?_⟩⟩
  intro ι _ _ t q _ X hcard hP hX
  have w347133 : ∀ z, E.w323743 m (E.v500975 (F (t z).1)) (q z) := fun z =>
    w589619.w439238 E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.1 (hP.1 z).1 (hP.2.2 z)
  have w925322 : ∀ z, E.w323743 m (E.v500975 (F' (t z).2)) (q z) := fun z =>
    w589619.w439238 E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.2.1 (hP.1 z).2 (hP.2.2 z)
  have h1 := hc E hE m (fun z => E.v500975 (F (t z).1)) q X w347133 hX
  have h2 := hc E hE m (fun z => E.v500975 (F' (t z).2)) q X w925322 hX
  have w806963 : (0 : ℝ) ≤ E.Z ^ κ := (Nat.cast_nonneg _).trans hcard
  have hB : (Fintype.card ι : ℝ) * (E.Z * E.sc.T) ≤ E.Z ^ κ * |E.Z * E.sc.T| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
  unfold w541013.w039934
  calc w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X))
        (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X))
      ≤ |w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X))
          (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X))| := le_abs_self _
    _ ≤ w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) *
          w225675 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X)) := w248048 _ _
    _ ≤ (E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|) :=
        mul_le_mul (h1.trans hB) (h2.trans hB) (by unfold w225675; exact dist_nonneg) (mul_nonneg w806963 (abs_nonneg _))

theorem w077601 (E : w541013 L) {ι : Type} [Fintype ι] [IsEmpty ι] (F F' : ℕ → w263970 L)
    (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)) :
    E.w039934 F F' t q X = 0 := by
  have hu : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
  have h0 : ∀ a : ι → w354910 L, w225675 (E.S.v040221 (E.w158919 a q X)) = 0 := fun a => by
    rw [w379801.w704844.w659298]
    simp [w541013.w158919, hu, w381257, w225675]
  unfold w541013.w039934
  have h := w248048 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X))
    (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X))
  rw [h0, h0, zero_mul] at h
  exact abs_nonpos_iff.mp h

end w920300.w541013.w983074

end
