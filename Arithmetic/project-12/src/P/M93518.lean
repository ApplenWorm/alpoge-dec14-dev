module

public import P.M03856
public import P.M92021
import P.M15542

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w248760

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, v879065 (𝒜 σ)} {t : R → ∀ σ, v879065 (𝒜 σ)} {r r' : w879198 C R}

theorem w411674 [𝒰.NeBot] (h : w180259 F 𝒰 s u t r) (h' : w180259 F 𝒰 s u t r') {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) : (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem w843704 [𝒰.NeBot] (h : w180259 F 𝒰 s u t r) (h' : w180259 F 𝒰 s u t r') (h'' : w180259 F 𝒰 s' u t r') :
    w180259 F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [w411674 h h']
  exact h'' b a m
end unique

attribute [local irreducible] w180259

structure w178017 (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, v879065 (𝒜 σ)) (c₀ : C) (r : w879198 C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  w570589 : w305079 (𝒱 : Filter S) u
  w140197 : w900533 F (𝒱 : Filter S) u fun (_ : Unit) σ => v879065.v425603 (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).w712604
  w192335 : w180259 F (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) 1 (w836529 u)
    (fun _ z => v879065.v425603 (𝒜 z.2)) r

section w076362
variable {A B : Type} [Fintype A] [Fintype B]

theorem w551072 : (v879065.v425603 A).w570589 = 0 := by simp [v879065.w570589, v879065.v425603]

theorem w967461 {e : v879065 A} (h : e.w712604) {t : ℝ} (ht : 0 ≤ t) : (e.v563462 t).w712604 :=
  ⟨(h.1.v563462 ht).trans (v879065.w967461 t).1, (v879065.w967461 t).2.trans (h.2.v563462 ht)⟩

theorem w679324 {e : v879065 A} {e' : v879065 B} (h : e.w712604) (h' : e'.w712604) : (e.mul e').w712604 :=
  ⟨(h.1.mul h'.1).trans v879065.w679324.1, v879065.w679324.2.trans (h.2.mul h'.2)⟩

theorem w955061 (F : Flat) [Nonempty A] {e : v879065 A} (h : e.w712604) :
    (v908891 1 (v879065.v425603 A) e).ex F 1 = 1 :=
  (le_antisymm ((w264072 (.v419109 _) h.1).w222813 F one_pos) ((w264072 (.v419109 _) h.2).w222813 F one_pos)).trans
    (w465424 F zero_le_one 1)
end w076362

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, v879065 (𝒜 σ)} {c₀ : C} {r : w879198 C Unit}

theorem w765089 (hF : F.w735106) (hu : w305079 (𝒱 : Filter S) u)
    (hb : w900533 F (𝒱 : Filter S) u fun (_ : Unit) σ => v879065.v425603 (𝒜 σ)) : ∃ r : w879198 C Unit, r.w633124 ∧
      ∀ s > (0 : ℝ), w180259 F (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) s (w836529 u)
        (fun _ z => v879065.v425603 (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := w733465 hF hu (fun _ => ⟨0, Eventually.of_forall fun _ => w551072.le⟩) hb
  exact ⟨r, hr, fun s hs => w180259.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.v419109 _, .v419109 _⟩)
    fun _ => Eventually.of_forall fun _ => v879065.w967461 _⟩

namespace w178017
variable (hF : F.w735106) (W : w178017 F 𝒱 u c₀ r)
include W

include hF in
theorem w884923 {s : ℝ} (hs : 0 < s) : w180259 F (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) s
    (w836529 u) (fun _ z => v879065.v425603 (𝒜 z.2)) r := by
  obtain ⟨r', -, h⟩ := w765089 hF W.w570589 W.w140197
  exact w843704 W.w192335 (h 1 one_pos) (h s hs)

include hF in
theorem w820753 {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', w017790, h⟩ := w765089 hF W.w570589 W.w140197
  rw [w411674 W.w192335 (h 1 one_pos), w411674 W.w192335 (h 1 one_pos), ← w017790.col]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem w031110 : ∀ᶠ z in (v480059 v706521 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  w489524.2 (Eventually.of_forall fun _ => W.nonempty)

theorem w249709 : ∀ᶠ z in (v480059 v706521 𝒱 : Filter (ℕ × S)), (w836529 u c₀ z).w712604 :=
  w489524.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => w967461 h (by positivity))

theorem v433296 : r.v122109 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (W.w192335.v122109 F c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.w249709, W.w031110] with z hz hA
  exact (w955061 F hz).symm

include hF in
theorem v070603 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have frob := v635372 F W.w031110 W.w570589.w973558 W.w249709 h0 h1 (W.w884923 hF h0)
    W.w192335 a v
  have hD : (0 : ℝ) ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      r.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := r.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun w713276 => hi (Matrix.one_apply_ne w713276)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith

include hF in
theorem v636127 : ∃ r₂ : w879198 (C × C) Unit,
    w178017 F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have w570589 : w305079 (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.w570589 c.1
    obtain ⟨B', hB'⟩ := W.w570589 c.2
    exact ⟨max B B', (hB.and hB').mono fun σ h => (v879065.w540595 ..).trans_le (max_le_max h.1 h.2)⟩
  have w140197 : w900533 F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => v879065.v425603 (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.w140197 c.1 ()
    obtain ⟨B', hB'⟩ := W.w140197 c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (w930260.w068577 ..) ((w930260.w068577 ..).trans h.1))
    rw [← w462091, w323304.w374550]
    exact (w264072 ((v879065.w967461 η).1.trans (w679324 (v879065.w967461 η) (v879065.w967461 η)).2)
      (.v419109 _)).w222813 F one_pos
  obtain ⟨r₂, -, h₂⟩ := w765089 hF w570589 w140197
  refine ⟨r₂, ⟨W.nonempty.mono fun _ _ => inferInstance, w570589, w140197, W.plain.mono fun _ h => w679324 h h,
    h₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have w973558 : w023300 (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => v879065.v425603 (𝒜 z.2) := fun _ => by simpa only [w551072] using tendsto_const_nhds
  have pulled : w180259 F (A := fun z : ℕ × S => 𝒜 z.2 × 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) 1
      (fun (c : C × C) z => (w836529 u c.1 z).mul (w836529 u c.2 z))
      (fun (_ : Unit × Unit) z => (v879065.v425603 (𝒜 z.2)).mul (v879065.v425603 (𝒜 z.2)))
      (r₂.pull (Tag.v878620 id) (Tag.v878620 fun _ => ())) := by
    refine w180259.congr F one_pos ((h₂ 1 one_pos).pull F id fun _ => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨v879065.w679324.2, v879065.w679324.1⟩
    rw [w836529, w836529, ← w323304.w374550]
    exact ⟨.v419109 _, .v419109 _⟩
  have product := w180259.mul F one_pos W.w192335 W.w192335 pulled
    W.w570589.w973558 w973558 W.w570589.w973558 w973558 (W.w031110.mono fun _ h => ⟨h, h⟩)
    (fun _ => ⟨(), 0⟩) a v (fun _ => ⟨(), 0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(), h⟩) _ _) (add_zero 0).symm).trans product
end w178017

end w357961.v174784.w248760
