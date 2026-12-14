module
public import P.M91773
public import P.M89238
public import P.M19577

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace w357961.w083745
open v747052 v747052.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem w603152 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).v345744 (fun j => v j i) ≤ v814383 v U :=
  Finset.le_sup (f := fun i => (U i).v345744 fun j => v j i) (Finset.mem_univ i)

theorem v199028 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : v814383 v U ≤ v814383 v V :=
  Finset.sup_mono_fun fun i _ => v747052.Sub.w766337 _ (h i)

theorem w084317 (v : ρ → R) (U : M.Sub Unit) : U.v345744 v ≤ U.pow ρ := by
  refine v747052.Sub.v186788.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := v747052.Sub.w972515.1 hx
  exact v747052.Sub.v998217.2 fun i => U.1.smul_mem (v i) hw

theorem w337399 (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    v814383 v U ≤ V.pow ρ :=
  Finset.sup_le fun i _ => (w084317 _ _).trans (v747052.Sub.w671133 (h i))

theorem w695713 [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : v814383 (Matrix.fromCols v 1) U = v814383 v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  have hp : V.pow ρ ≤ v814383 (1 : Matrix ρ ρ R) fun _ => V := by
    refine v747052.Sub.v186788.2 fun x hx => ?_
    rw [show x = ∑ j, fun k => (1 : Matrix ρ ρ R) k j • x j by funext k; simp [Matrix.one_apply]]
    exact Submodule.sum_mem _ fun j _ => v747052.Sub.v186788.1 (w603152 (1 : Matrix ρ ρ R) (fun _ => V) j)
      (v747052.Sub.w972515.2 ⟨x j, v747052.Sub.v998217.1 hx j, rfl⟩)
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rcases i with i | j
    · exact le_trans (by simpa using w603152 v (fun i => U (.inl i)) i) le_sup_left
    · exact le_trans (by rw [h j]; exact w084317 _ _) le_sup_right
  · refine sup_le (Finset.sup_le fun i _ => ?_) (hp.trans (Finset.sup_le fun j _ => ?_))
    · simpa using w603152 (Matrix.fromCols v 1) U (.inl i)
    · simpa [h j] using w603152 (Matrix.fromCols v 1) U (.inr j)
end PP

theorem w267162 {R : Type} [CommRing R] (M : w924590.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.tov747052.Sub Unit) {V : κ → M.tov747052.Sub Unit} {B : M.tov747052.Sub ρ}
    (h : ∀ i, (V i).v345744 (fun j => v j i) ≤ B) : M.rel (v814383 v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  suffices ∀ s : Finset κ, M.rel (s.sup fun i => (U i).v345744 fun j => v j i) B ≤ ∑ i ∈ s, M.rel (U i) (V i) from
    this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sup_empty, M.w644840 bot_le, Finset.sum_empty]
  · intro a s ha ih
    rw [Finset.sup_insert, Finset.sum_insert ha]
    refine le_self_add.trans ((M.w025143 _ _ _).trans (add_le_add ?_ ih))
    exact (M.w895721 _ (h a)).trans (M.w112482 _ _ _)

theorem w320594 {R : Type} [CommRing R] {M : w322504.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    w322504.w553964 (M := M) (v814383 v U) - w322504.w553964 (M := M) (v814383 v V) ≤ ∑ i, (w322504.w553964 (U i) - w322504.w553964 (V i)) := by
  have key := w267162 M.tow924590 v U (V := V) (B := v814383 v V) fun i => w603152 v V i
  rw [← w322504.w462199 (v199028 v h), ← Finset.sum_congr rfl fun i _ => w322504.w462199 (h i),
    ← ENNReal.toReal_sum fun i _ => w322504.w306537 _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => w322504.w306537 _ _) key

section Closed
variable {T : v556251} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem w057271 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.w857491 φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (v556251.w366062 φ (T.w217317 ρ))).2 (T.tow924590.w473026 ho _)

theorem w332222 (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.w282760 S φ ≤ T.w282760 S' φ :=
  ENNReal.toReal_mono (w057271 ho φ) (T.tow924590.w473026 le _)

theorem w871111 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.v857391 (T.v609327 S) ≤ T.v857391 (T.v609327 S') := by
  obtain ⟨hp, hle, -⟩ := v556251.w253585 hS' ho
  exact w332222 hp.2.1 (v556251.w309285 hS hp (le.trans hle)) 1

theorem w892834 : T.v857391 (T.v609327 (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (v556251.w309285 v556251.w909028 v556251.w891229.1 le_rfl) (v556251.w253585 v556251.w909028 le_rfl).2.1]
  exact v556251.w891229.2

theorem w743819 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.w282760 S φ / φ) (Set.Ioi 0) := by
  have h0 : T.w282760 S 0 = 0 := by
    rw [v556251.w282760, v556251.w033000 v556251.w909028, T.w644840 ho, ENNReal.toReal_zero]
  intro x hx y hy hxy
  have := (v556251.w825317 hS ho).secant_mono (a := 0) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hx))
    (Set.mem_Ici.2 (le_of_lt hy)) (ne_of_gt hx) (ne_of_gt hy) hxy
  simpa [h0] using this

theorem w203746 (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.v229830 (U i)) (hV : ∀ i, T.v229830 (V i))
    (h : ∀ i, V i ≤ U i) :
    T.v857391 (T.v609327 (v814383 v U)) - T.v857391 (T.v609327 (v814383 v V)) ≤ ∑ i, (T.v857391 (U i) - T.v857391 (V i)) := by
  have w965338 : T.o.pow Unit = T.o := v556251.w972527 _
  have w189081 : T.o ∈ T.C Unit := by simpa [w965338] using v556251.w909028 (T := T) (ι := Unit)
  have mem : ∀ W : κ → T.Sub Unit, (∀ i, T.v229830 (W i)) → v814383 v W ∈ T.C ρ ∧ v814383 v W ≤ T.o.pow ρ :=
    fun W hW => ⟨v556251.w603950 v fun i => (hW i).1, w337399 v fun i => (hW i).2.1.trans w965338.le⟩
  have d (i) : 0 ≤ T.v857391 (U i) - T.v857391 (V i) := sub_nonneg.2 (w332222 (hU i).2.1 (h i) 1)
  have step (φ : ℝ) (hφ : 0 ≤ φ) :
      T.w282760 (v814383 v U) φ ≤ φ * ∑ i, (T.v857391 (U i) - T.v857391 (V i)) + T.w282760 (v814383 v V) φ := by
    have hcol (i) : (T.w247121 φ (V i)).v345744 (fun j => v j i) ≤ T.w857491 φ (T.o.pow ρ) ⊔ v814383 v V := by
      rw [v556251.w247121, v747052.Sub.v345744, v747052.Sub.v732127, sup_comm]
      exact sup_le_sup ((w084317 _ _).trans_eq (by rw [w965338, v556251.w943659 φ w189081])) (w603152 v V i)
    have hi (i) : T.rel (U i) (T.w247121 φ (V i)) ≤ ENNReal.ofReal (φ * (T.v857391 (U i) - T.v857391 (V i))) := by
      have := (hU i).w980270 (hV i) hφ; rwa [inf_eq_right.2 (h i)] at this
    have w881442 := (T.tow924590.w668624 _ _ _).trans (add_le_add ((w267162 T.tow924590 v U hcol).trans
      ((Finset.sum_le_sum fun i _ => hi i).trans_eq (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hφ (d i)).symm))
      (T.tow924590.w513545 le_rfl (v814383 v V)).le)
    have fin := w057271 (mem V hV).2 φ
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, fin⟩) w881442).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg hφ (d i)), Finset.mul_sum]; rfl
  have := le_of_tendsto_of_tendsto (v556251.w253585 (mem U hU).1 (mem U hU).2).2.2
    ((v556251.w253585 (mem V hV).1 (mem V hV).2).2.2.const_add (∑ i, (T.v857391 (U i) - T.v857391 (V i)))) <| by
      filter_upwards [eventually_gt_atTop 0] with φ hφ
      rw [div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
      linarith [step φ hφ.le]
  linarith
end Closed

end w357961.w083745
