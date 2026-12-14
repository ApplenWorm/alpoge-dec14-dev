module

public import P.M97063
public import P.M89238
import P.M35296
import P.M53546

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace w357961.w521115
open v556251 v747052.Sub

variable {T : v556251} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem w217317 : T.o ∈ T.C Unit := v747052.Sub.w972527 T.o ▸ w909028

omit [Fintype ρ] in
theorem w191138 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : w803745 v) : w446596 v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem w762394 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.w857491 t (U.v345744 v) = (T.w857491 t U).v345744 v := w956639 t _ hU

theorem w081381 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.v609327 S ≤ T.v609327 S' :=
  w309285 hS (w253585 hS' ho).1 (le.trans (w253585 hS' ho).2.1)

theorem w031376 (h : T.v229830 S) : T.v609327 S = S := le_antisymm (w309285 h.1 h le_rfl) (w253585 h.1 h.2.1).2.1

theorem w837509 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.w282760 S φ / φ ≤ T.v857391 (T.v609327 S) := by
  obtain ⟨pure, le, -⟩ := w253585 hS ho
  rw [div_le_iff₀' hφ, ← (w482162 pure.1 pure.2.1).1 pure φ hφ.le]
  exact v517067.w332222 pure.2.1 le hφ.le

theorem w476043 (ho : S ≤ T.o.pow ρ) : T.v857391 S ≤ Fintype.card ρ :=
  (v517067.w332222 le_rfl ho zero_le_one).trans_eq w891229.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.v229830 (U i))
include hU

theorem w133102 : v814383 v U ≤ T.o.pow ρ := w083745.w337399 v fun i => (hU i).2.1.trans (v747052.Sub.w972527 _).le

theorem w584630 : T.v857391 (T.v609327 (v814383 v U)) ≤ ∑ i, T.v857391 (U i) := by
  have h := w083745.w203746 v hU (fun _ => w762388.1) fun _ => bot_le
  have e : v814383 v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((w083745.w337399 v fun _ => le_rfl).trans v747052.Sub.w263093.le)
  simpa only [e, w031376 w762388.1, w762388.2, sub_zero] using h

theorem w882974 [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.v857391 (U (c j)) ≤ T.w282760 (v814383 v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.v857391 (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using w476043 (hU i).2.1))
  have w247121 : T.rel (T.o.pow ρ) (T.w247121 φ (v814383 v U)) ≤ ENNReal.ofReal (∑ j, φ * (1 - T.v857391 (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← w698447]
    refine (w083745.w267162 T.tow924590 1 _ (V := fun j => T.w247121 φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [v556251.w247121, w943659 φ w217317, v747052.Sub.w972527]
      refine (v747052.Sub.v732127 _ _ _).trans_le (sup_le_sup ?_ (w083745.w084317 _ _))
      simpa only [hc, Matrix.one_apply, v345744] using w083745.w603152 v U (c j)
    · have h := w891229.1.w980270 (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, w891229.2, v747052.Sub.w972527, Fintype.card_unit, Nat.cast_one] at h
  have split := v517067.w231834 (w133102 (v := v) hU) φ
  rw [v517067.w695196 hφ.le, ← v517067.w212837 (w133102 hU) hφ.le] at split
  have real := split.le.trans (add_le_add w247121 le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (v517067.w916921 _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (v517067.w916921 _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem w256938 {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.w171192 (Set.range fun b => T.w857491 (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.w857491 (-b) ((A b).v345744 w) ≤ S) : U.v345744 w ≤ S := by
  refine w122697.2 ((h.2.2 _ (T.w088030 _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (w122697.1 ((w762394 (-b) w (hA b)).ge.trans (le b)))

end w357961.w521115
