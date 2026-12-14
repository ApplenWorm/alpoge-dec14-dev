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

theorem w411674 [𝒰.NeBot] (h : w180259 F 𝒰 s u t r) (h' : w180259 F 𝒰 s u t r') {ι κ : Type}
    [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem w843704 [𝒰.NeBot] (h : w180259 F 𝒰 s u t r) (h' : w180259 F 𝒰 s u t r')
    (h'' : w180259 F 𝒰 s' u t r') : w180259 F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [w411674 h h' b a m]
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

theorem w551072 : (v879065.v425603 A).w570589 = 0 := by
  simp [v879065.w570589, v879065.v425603]

theorem w967461 {e : v879065 A} (h : e.w712604) {t : ℝ} (ht : 0 ≤ t) : (e.v563462 t).w712604 :=
  ⟨(h.1.v563462 ht).trans (v879065.w967461 t).1, (v879065.w967461 t).2.trans (h.2.v563462 ht)⟩

theorem w679324 {e : v879065 A} {e' : v879065 B} (h : e.w712604) (h' : e'.w712604) : (e.mul e').w712604 :=
  ⟨(h.1.mul h'.1).trans v879065.w679324.1, v879065.w679324.2.trans (h.2.mul h'.2)⟩

end w076362

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, v879065 (𝒜 σ)} {c₀ : C} {r : w879198 C Unit}

theorem w765089 (hF : F.w735106) (hu : w305079 (𝒱 : Filter S) u)
    (hb : w900533 F (𝒱 : Filter S) u fun (_ : Unit) σ => v879065.v425603 (𝒜 σ)) :
    ∃ r : w879198 C Unit, r.w633124 ∧
      ∀ s > (0 : ℝ), w180259 F (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) s
        (w836529 u) (fun _ z => v879065.v425603 (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := w733465 hF hu (t := fun (_ : Unit) σ => v879065.v425603 (𝒜 σ))
    (fun _ => ⟨0, .of_forall fun _ => w551072.le⟩) hb
  exact ⟨r, hr, fun s hs => w180259.congr F hs (h s hs)
    (fun _ => .of_forall fun _ => ⟨.v419109 _, .v419109 _⟩)
    fun _ => .of_forall fun _ => v879065.w967461 _⟩

namespace w178017
variable (hF : F.w735106) (W : w178017 F 𝒱 u c₀ r)
include W

include hF in
theorem w884923 {s : ℝ} (hs : 0 < s) :
    w180259 F (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S)) s
      (w836529 u) (fun _ z => v879065.v425603 (𝒜 z.2)) r := by
  obtain ⟨_, _, h⟩ := w765089 hF W.w570589 W.w140197
  exact w843704 W.w192335 (h 1 one_pos) (h s hs)

include hF in
theorem w820753 {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C)
    (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', hr', h⟩ := w765089 hF W.w570589 W.w140197
  simp only [w411674 W.w192335 (h 1 one_pos)]
  simpa [Function.comp_def, Tag.up] using hr'.col b (fun i => ⟨a i, 0⟩) m c

theorem w031110 : ∀ᶠ z in (v480059 v706521 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  w489524.2 (.of_forall fun _ => W.nonempty)

theorem w249709 : ∀ᶠ z in (v480059 v706521 𝒱 : Filter (ℕ × S)), (w836529 u c₀ z).w712604 :=
  w489524.2 <| .of_forall fun _ => W.plain.mono fun _ h => w967461 h (by positivity)

theorem v433296 : r.v122109 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (w180259.v122109 F W.w192335 c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.w249709, W.w031110] with z hp hn
  have := hn
  exact (w465424 F zero_le_one 1).symm.trans (le_antisymm
    (w930260.w671985.w222813 F (w264072 (.v419109 _) hp.2) one_pos)
    (w930260.w671985.w222813 F (w264072 (.v419109 _) hp.1) one_pos))

include hF in
theorem v070603 {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have hq : ∀ i i', Matrix.fromRows (1 : Matrix ι ι ℚ) (0 : Matrix ρ ι ℚ) i i' ≠ 0 →
      a i' ≤ Sum.elim a (fun _ : ρ => (⟨c₀, 0⟩ : Tag C)) i := by
    rintro (i | i) i' h <;> simp [Matrix.one_apply] at h
    subst h
    exact le_rfl
  have hD : (r.N (fun _ : ρ => ⟨(), 0⟩) a v : ℝ) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) := by
    have h := r.col (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) _ a (Matrix.fromCols v 1) _ hq
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at h
    exact_mod_cast h
  have hf := v635372 F W.w031110 W.w570589.w973558 W.w249709 h0 h1 (W.w884923 hF h0)
    W.w192335 a v
  simp only [div_one] at hf
  have hm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) (sub_nonneg.2 hD) (sub_add_cancel 1 l)
  linarith

include hF in
theorem v636127 : ∃ r₂ : w879198 (C × C) Unit,
    w178017 F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ) (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have w062432 : w305079 (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.w570589 c.1
    obtain ⟨B', hB'⟩ := W.w570589 c.2
    exact ⟨max B B', (hB.and hB').mono fun _ h => (v879065.w540595 _ _).trans_le (max_le_max h.1 h.2)⟩
  have w286148 : w900533 F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => v879065.v425603 (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.w140197 c.1 ()
    obtain ⟨B', hB'⟩ := W.w140197 c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    dsimp only
    rw [w323304.w374550]
    refine (w930260.w671985.w222813 F (w264072 ((v879065.w679324 (A := 𝒜 σ) (B := 𝒜 σ)).2.v563462 hη.1.le)
      (.v419109 _)) one_pos).trans ?_
    rw [w323304.w374550, w462091 F]
    exact mul_le_mul h.1 h.2 (w930260.w068577 ..) ((w930260.w068577 ..).trans h.1)
  obtain ⟨r₂, -, hr₂⟩ := w765089 hF w062432 w286148
  refine ⟨r₂, ⟨W.nonempty.mono fun _ ⟨x⟩ => ⟨(x, x)⟩, w062432, w286148,
    W.plain.mono fun _ h => w679324 h h, hr₂ 1 one_pos⟩, fun {ι ρ ι' ρ'} _ _ _ _ a v a' v' => ?_⟩
  have w800729 : w023300 (A := fun z : ℕ × S => 𝒜 z.2) (v480059 v706521 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => v879065.v425603 (𝒜 z.2) :=
    fun _ => tendsto_const_nhds.congr fun _ => w551072.symm
  have h₂ := w180259.congr F one_pos (w180259.pull F (hr₂ 1 one_pos) id fun _ : Unit × Unit => ())
    (u' := fun c z => (w836529 u c.1 z).mul (w836529 u c.2 z))
    (t' := fun _ z => (v879065.v425603 (𝒜 z.2)).mul (v879065.v425603 (𝒜 z.2)))
    (fun _ => .of_forall fun _ => by
      simp only [Function.comp_apply, id, w836529, w323304.w374550]
      exact ⟨.v419109 _, .v419109 _⟩)
    fun _ => .of_forall fun z => ⟨(v879065.w679324 (A := 𝒜 z.2) (B := 𝒜 z.2)).2, v879065.w679324.1⟩
  have hm := w180259.mul F one_pos W.w192335 W.w192335 h₂ W.w570589.w973558 w800729 W.w570589.w973558 w800729
    (W.w031110.mono fun _ h => ⟨h, h⟩) (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
    (fun _ : ρ' => (⟨(), 0⟩ : Tag Unit)) a' v'
  simp only [Tag.mul, add_zero] at hm ⊢
  exact hm
end w178017

end w357961.v174784.w248760
