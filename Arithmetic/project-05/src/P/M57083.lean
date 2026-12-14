module

public import P.M19709
public import P.M69934
public import P.M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w910652
open w903466

section Graph
variable {K : Type} [Field K] {M N : w322504.{0} K}
def w100056 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  w322504.w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => v r i) ((y i).step (a i)))

theorem w578896 (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F) (a : κ → ℝ), (∀ i, z i ∈ R) →
      w100056 v (fun i => (z i).1) a = w100056 v (fun i => (z i).2) a) :
    ∃ (M₀ : w322504.{0} K) (φ : M₀.tov747052.Hom M.tov747052) (ψ : M₀.tov747052.Hom N.tov747052)
      (hφ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := M) (φ.app Unit S) = w322504.w553964 S)
      (hψ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := N) (ψ.app Unit S) = w322504.w553964 S),
      ∀ z ∈ R, ∃ x, w322504.w842033 φ hφ x = z.1 ∧ w322504.w842033 ψ hψ x = z.2 := by
  let tag : Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰 : Set (M.Sub Unit) := Set.range fun j : R × ℝ => j.1.1.1.step j.2
  have mem : ∀ j : R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.w831806 𝒰).app Unit) := fun j =>
    (M.w192982 𝒰).2 (M.w274566 𝒰 (.gen ⟨j, rfl⟩))
  have inj := w322504.w166532 (ι := Unit) _ (M.w568828 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, w465502, hψ⟩ := w322504.v134199 (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (w560912.w747297 le_rfl))) (w560912.w747297 le_rfl)
    (fun ι _ => w322504.w407930 (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.w568828 𝒰, w322504.w315712]
      simp only [v747052.Hom.w294839, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.w831806 𝒰, ψ, M.w568828 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := w322504.w156381 _ (M.w568828 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, w560912.ext (funext fun a => ?_)⟩
  have : x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [w322504.w829031, this]
  exact w465502 (some (⟨z, hz⟩, a))
end Graph

theorem w943272 {p : ℕ} [Fact p.Prime] {M₀ M N : w322504.{0} (w702044 p)} (φ : M₀.tov747052.Hom M.tov747052)
    (ψ : M₀.tov747052.Hom N.tov747052) (hφ) (hψ) : w123835 (Set.range fun x => (w322504.w842033 φ hφ x, w322504.w842033 ψ hψ x)) where
  zero := ⟨0, Prod.ext (w608777 φ hφ) (w608777 ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (w919229 φ hφ c x) (w919229 ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨x ⊞₂ y, Prod.ext (w127528 φ hφ x y) (w127528 ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (w673103 φ hφ).dist_eq, (w673103 ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node : ∀ v ∈ C.map (v343061 p), Function.invFun (v343061 (K := w702044 p) p) v ∈ C := fun v w573381 => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
      rwa [Function.leftInverse_invFun (v343061 p).injective]
    refine ⟨v812354 p C x s, Prod.ext ?_ ?_⟩
    · exact (w761758 p _ _ _ φ hφ).symm.trans (w771558 p _ _ _ _ fun v w573381 => congrArg Prod.fst (hx _ (node v w573381)))
    · exact (w761758 p _ _ _ ψ hψ).symm.trans (w771558 p _ _ _ _ fun v w573381 => congrArg Prod.snd (hx _ (node v w573381)))

section Power
variable {K : Type} [Field K] {W : w058570 K}
theorem w089118 {J : Type} (s : Finset J) (x : J → w142571 v642603) (A : J → Finset v642603) (h : ∀ j, (x j).w892331 (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (w142571.v078602 s x) = w381257 s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (w142571.v078602 l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, w142571.v022271, W.w646749]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, w142571.v801870, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (w142571.w534032 _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, w381257] using list _ s.nodup_toList

theorem v719382 {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → w142571 v642603}
    (h : ∀ i ≠ j, x i = w142571.v665726) : w142571.v078602 Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → w142571.v078602 s x = w142571.v665726 := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact w142571.v022271 x
    | insert i s _ ih =>
      rw [w142571.v801870, ih fun h' => hs (Finset.mem_insert_of_mem h'), w142571.w020905]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), w142571.v801870, zero _ (Finset.notMem_erase _ _), w142571.w020905]

theorem w003367 {m : ℕ} (c : w895936 m) (j : Fin m) {x : w142571 v642603} (hx : x.w892331 (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .v665726) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • w381257 Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).w892331 (c.I' j k) := fun k => hx.move (c.w727026 j k) (c.w249021 j k)
  have w821279 : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.w038914 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [w895936.pow, w142571.w110504, v719382 j fun i hi => ?_, Function.update_self, w142571.w110504, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, w142571.w534032 _ _ _ (fun k _ => on k) fun _ _ _ _ ne => w821279 ne⟩,
    w089118 _ _ _ on w821279]
  · exact congrArg _ (w660159 fun k _ => (w515599 _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, w142571.w903153]
    rw [w142571.w110504, v719382 ⟨0, c.pos i⟩ fun _ _ => rfl, w142571.w729646 (pos i)]

theorem w441989 {σ : Type} [Fintype σ] {I : σ → Finset v642603} (w821279 : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → w328301} {I' : ∀ α, Fin (q α) → Finset v642603}
    (w727026 : ∀ α k, (w253013 (I α)).move (g α k).1 = w253013 (I' α k) ∧ (v187697 (I α)).move (g α k).1 = v187697 (I' α k))
    (w038914 : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, w142571.w892331 x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun k => g α k • W.F x)) :
    w100056 v (fun i => (z i).1) a = w100056 v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : w895936 (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => w821279 (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (w727026 _ k).1, fun j k => (w727026 _ k).2,
    fun _ _ ne => w038914 (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have w780036 : ∀ i, ∃ x : Fin (Fintype.card σ) → w142571 v642603, (∀ j, (x j).w892331 (c.I j)) ∧
      (z i).1 = W.F (w142571.w849374 (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .v665726, fun _ => w142571.w413883, by rw [c.v538153.2, W.w646749], by rw [c.v538153.1, W.w646749]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .v665726) j x, fun j' => ?_, ?_, (w003367 c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact w142571.w413883
    · rw [w142571.w110504, v719382 j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using w780036
  simp only [w100056, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

end w357961.w080701.w910652
