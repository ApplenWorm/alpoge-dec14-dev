module
public import P.M53721
import P.M00191
import P.M05780
import P.M00243
import P.M69555
import P.M24769

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace v359527

private theorem w288729 (Z : v359527) {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (β β' : ℝ) :
    Z.J (w911996.v224196 x β x' β') = ((Z.F x).v933416 β ⊔ (Z.F x').v933416 β').v463997 := by
  have w573381 : w803745 (w911996.v224196 x β x' β').v := fun _ => ⟨false, fun _ => by simp [w911996.v224196]⟩
  rw [← Z.rep.deg _ (w911996.w372783 hx hx' β β'), w694990, w754730 Z.rep.mass w573381,
    w076941 Z.rep.mass w573381]
  congr 1 with b
  simp [w051043, w104239, iSup_bool_eq, w911996.v224196, v747052.Sub.w872269, sup_comm]

namespace v349236
variable {Z : v359527} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.v349236 ℓ)
include hℓ

private theorem w246291 {x : w142571 v642603} (hx : x.v818032) : D.w546284.w945424 (Z.F x) (D.R.U x) := by
  simpa only [w530795.w945424, D.w820058 x _ hx] using
    D.R.w807556 w982588 (Z.model.w025881 hℓ).w727006 (Z.w344248 hℓ D.R) hx

private theorem w767111 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (β β' : ℝ) :
    D.R.T.tow738040.w907786 (D.R.T.w857491 (-β) (D.R.U x) ⊔ D.R.T.w857491 (-β') (D.R.U x')) =
      ((Z.F x).v933416 β ⊔ (Z.F x').v933416 β').v463997 := by
  rw [← w288729 Z hx hx', Z.model.v586620.w727006.w893381 hx hx', ← Z.w845403 hℓ D.R hx hx',
    ← (Z.model.w025881 hℓ).w727006.w893381 hx hx', ← D.R.value _ (w911996.w372783 hx hx' β β'),
    v747052.Sub.w824857]
  simp [w911996.v224196, v747052.Sub.w872269]

private theorem w363544 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (b b' t : ℝ) :
    D.w546284.w199037 ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.w025756 x b t ⊔ D.R.w025756 x' b' t := by
  obtain ⟨ξ, w218222⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = Real.exp t := ⟨⟨_, (Real.exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, w218222]
    positivity
  have step_eq : ∀ {z : w142571 v642603}, z.v818032 → ∀ c,
      (Z.F (z.v563462 (Real.exp t))).step (Real.exp t * c) = (Z.F z).step c := fun hz c => by
    rw [← w218222, Z.rep.w414092 w982588 Z.model hz hξ, w560912.w927538 hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := w982588.scale hx (Real.exp_pos t)
  have hX' := w982588.scale hx' (Real.exp_pos t)
  have h := ((w246291 hℓ D hX).v933416 (-(Real.exp t * b))).w323494 Z.rep.mass
    ((w246291 hℓ D hX').v933416 (-(Real.exp t * b'))) (w767111 hℓ D hX hX' _ _).ge
  simp only [w560912.w328518, zero_sub, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

private theorem w492868 {x : w142571 v642603} (hx : x.v818032) (b φ : ℝ) :
    D.R.T.tow924590.w623087 atTop (D.R.w025756 x b) fun _ => D.R.T.w247121 φ (D.R.w617739 x b) := by
  exact (v556251.w281191 (fun t => (D.R.T.C Unit).inf_mem
      (v556251.w972527 D.R.T.o ▸ v556251.w909028)
      (D.R.T.w647272 _ _ (D.R.mem _ (w982588.scale hx (Real.exp_pos t)))))
    (D.R.w094537 w982588 (Z.model.w025881 hℓ).w727006
    (Z.w344248 hℓ D.R) hx b)).2 φ

theorem w984169 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (b b' : ℝ) :
    D.w546284.w199037 ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.w546284.w199037 ((Z.F x).step b) ⊔ D.w546284.w199037 ((Z.F x').step b') := by
  refine le_antisymm ?_ (D.w546284.w199037.monotone.le_map_sup _ _)
  rw [D.w820058 x b hx, D.w820058 x' b' hx']
  have w815496 : ∀ {z : w142571 v642603}, z.v818032 → ∀ c, D.R.w617739 z c ∈ D.R.T.C Unit := fun hz c =>
    (D.R.w696797 w982588 (Z.model.w025881 hℓ).w727006 (Z.w344248 hℓ D.R) hz c).1.1
  refine v556251.w733473 (D.w546284.pure _).1.1 ((D.R.T.C Unit).sup_mem (w815496 hx b) (w815496 hx' b'))
    fun φ => w961244.w105734 D.R.T.tow961244 (l := atTop)
      (((w492868 hℓ D hx b φ).v479243 (w492868 hℓ D hx' b' φ)).mono
    (.of_forall (w363544 hℓ D hx hx' b b'))
    (.of_forall fun _ => (sup_sup_distrib_right _ _ _).ge))

theorem w133243 {m : ℕ} (c : w895936 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → w142571 v642603) (a : κ → ℝ) (h : ∀ i j, (x i j).w892331 (c.I j)) :
    D.R.T.v857391 (v747052.Sub.v814383 v fun i => D.R.w617739 (c.pow (x i)) (a i)) =
      D.R.T.v857391 (v747052.Sub.v814383 v fun i => D.R.w617739 (w142571.w849374 (List.ofFn (x i))) (a i)) := by
  let x₀ : Option κ → w142571 v642603 :=
      fun o => o.elim w142571.v665726 fun i => w142571.w849374 (List.ofFn (x i))
  let x₁ : Option κ → w142571 v642603 := fun o => o.elim w142571.v665726 fun i => c.pow (x i)
  have key := D.R.w012813 w982588 (Z.model.w025881 hℓ).w727006
    (Z.w344248 hℓ D.R) x₀ x₁ (fun o => o.rec w982588.zero fun i => (c.w908295 (h i)).2)
    (fun o => o.rec w982588.zero fun i => (c.w908295 (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · simp only [one_mul] at key
    exact key
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y : κ' → Fin m → w142571 v642603 := fun i j => ((a' i).elim w142571.v665726 fun k => x k j).v563462 (ξ i)
  have hy : ∀ i j, (y i j).w892331 (c.I j) := fun i j => by
    refine .v563462 ?_ (hξ i)
    cases a' i
    exacts [w142571.w413883, h _ j]
  have e : ∀ i, (x₁ (a' i)).v563462 (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).v563462 (ξ i) = w142571.w849374 (List.ofFn (y i)) := fun i => by
    simp only [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, w142571.w729646 (hξ i), c.v538153, c.w266082 (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.w455826 ℓ hℓ c v' y β hv' hy
end v349236
end v359527

end w357961
