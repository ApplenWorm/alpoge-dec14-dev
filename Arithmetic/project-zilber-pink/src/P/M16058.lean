module

public import P.M43883
public import P.M69934
public import P.M94857

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w515599)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w910652
open _root_.w357961 _root_.w357961.w080701

open w903466

section Graph

variable {K : Type} [Field K] {M N : w322504.{0} K}

def w100056 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  w322504.w553964 (M := M) (⨆ i, v747052.Sub.v345744 (fun r => v r i) ((y i).step (a i)))

theorem w578896 (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) → w100056 v (fun i => (z i).1) a = w100056 v (fun i => (z i).2) a) :
    ∃ (M₀ : w322504.{0} K) (φ : M₀.tov747052.Hom M.tov747052) (ψ : M₀.tov747052.Hom N.tov747052)
      (hφ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := M) (φ.app Unit S) = w322504.w553964 S)
      (hψ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := N) (ψ.app Unit S) = w322504.w553964 S),
      ∀ z ∈ R, ∃ x, w322504.w842033 φ hφ x = z.1 ∧ w322504.w842033 ψ hψ x = z.2 := by
  classical
  let T := {t : (M.F × N.F) × ℝ // t.1 ∈ R}
  let w083519 : Set (M.Sub Unit) := Set.range fun t : T => t.1.1.1.step t.1.2
  let φ := M.w831806 w083519
  have hφ : ∀ (ι : Type) [Fintype ι] (A : (M.gen w083519).Sub ι), w322504.w553964 (φ.app ι A) = w322504.w553964 A :=
    fun _ _ => w322504.w568828 M w083519
  choose S hS using fun t : T => (w322504.w192982 M w083519).2
    (w322504.w274566 M w083519 (.gen ⟨t, rfl⟩))
  let U : Option T → (M.gen w083519).Sub Unit := fun o => o.elim ⊤ S
  let V : Option T → N.Sub Unit := fun o => o.elim ⊤ fun t => t.1.1.2.step t.1.2
  have hgen : ∀ (ι : Type) [Fintype ι], (M.gen w083519).w056596 (Set.range U) ι = Set.univ := fun ι _ =>
    w322504.w407930 fun _ ⟨t, ht⟩ => ⟨S t, ⟨some t, rfl⟩, (hS t).trans ht⟩
  let pair : Option T → M.F × N.F := fun o => o.elim (0, 0) fun t => t.1.1
  let level : Option T → ℝ := fun o => o.elim 0 fun t => t.1.2
  have w286148 : ∀ o, pair o ∈ R := by rintro (_ | t); exacts [h0, t.2]
  have hU : ∀ o, φ.app Unit (U o) = (pair o).1.step (level o) := by
    rintro (_ | t)
    exacts [by simpa [U, pair, level, w560912.w767154] using φ.w922136, hS t]
  have hV : ∀ o, V o = (pair o).2.step (level o) := by
    rintro (_ | t) <;> simp [V, pair, level, w560912.w767154]
  have w477261 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι K),
      w322504.w553964 (⨆ i, v747052.Sub.v345744 (fun k => t k i) (U (a i))) =
        w322504.w553964 (⨆ i, v747052.Sub.v345744 (fun k => t k i) (V (a i))) := by
    intro ι κ _ _ a t
    rw [← hφ κ (⨆ i, v747052.Sub.v345744 (fun k => t k i) (U (a i))), w322504.w315712]
    simp only [v747052.Hom.w294839, hU, hV]
    exact h t (fun i => pair (a i)) (fun i => level (a i)) fun i => w286148 (a i)
  obtain ⟨ψ, w465502, hψ⟩ := w322504.v134199 (M.gen w083519) N U V rfl rfl hgen w477261
  refine ⟨M.gen w083519, φ, ψ, hφ Unit, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := w322504.w156381 φ (hφ Unit) (y := z.1) fun a => ⟨S ⟨(z, a), hz⟩, hS _⟩
  exact ⟨x, hx, w560912.ext (funext fun a => (congrArg (ψ.app Unit) (w322504.w166532 φ (hφ Unit)
    ((congrArg (w560912.step · a) hx).trans (hS ⟨(z, a), hz⟩).symm))).trans (w465502 (some ⟨(z, a), hz⟩)))⟩

end Graph

theorem w943272 {p : ℕ} [Fact p.Prime] {M₀ M N : w322504.{0} (w702044 p)} (φ : M₀.tov747052.Hom M.tov747052)
    (ψ : M₀.tov747052.Hom N.tov747052) (hφ) (hψ) :
    w123835 (Set.range fun x => (w322504.w842033 φ hφ x, w322504.w842033 ψ hψ x)) := by
  refine
    { zero := ⟨0, Prod.ext (w322504.w608777 φ hφ) (w322504.w608777 ψ hψ)⟩
      smul := ?_, box := ?_, closed := ?_, fib := ?_ }
  · rintro c _ _ ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (w322504.w919229 φ hφ c x) (w322504.w919229 ψ hψ c x)⟩
  · rintro _ _ _ _ ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨w903466.box x y, Prod.ext (w322504.w127528 φ hφ x y) (w322504.w127528 ψ hψ x y)⟩
  · exact (Isometry.of_dist_eq fun x y => by
      rw [Prod.dist_eq, (w322504.w483992 φ hφ).dist_eq, (w322504.w483992 ψ hψ).dist_eq,
        max_self]).isClosedEmbedding.isClosed_range
  · classical
    intro nodes z z' s hz
    choose x hx using hz
    let y : OnePoint (ZMod p) → M₀.F := fun v => if h : v ∈ nodes then x v h else 0
    refine ⟨v812354 p nodes y s, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [v812354, v812354, ← w761758] <;>
      refine w771558 p _ _ _ _ fun v w573381 => ?_ <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381 <;>
      rw [Function.leftInverse_invFun (v343061 p).injective u] <;>
      simp [y, hu, Prod.mk.inj (hx u hu)]

section Power

variable {K : Type} [Field K] {W : w058570 K}

private theorem v293834 {J : Type} [DecidableEq J] (s : Finset J) {x : J → w142571 v642603}
    (hx : ∀ i ∈ s, x i = w142571.v665726) : w142571.v078602 s x = w142571.v665726 := by
  induction s using Finset.induction_on with
  | empty => exact w142571.v022271 x
  | insert j s hj ih => rw [w142571.v801870, hx j (Finset.mem_insert_self j s),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi), w142571.w020905]

private theorem v043397 {J : Type} [DecidableEq J] (x : J → w142571 v642603) (l : List J)
    (hl : l.Nodup) : w142571.v078602 l.toFinset x = l.foldr (fun j y => (x j).add y) w142571.v665726 := by
  induction l with
  | nil => exact w142571.v022271 x
  | cons j l ih => rw [List.toFinset_cons, w142571.v801870, ih hl.of_cons, List.foldr_cons]

private theorem w607787 {J : Type} [DecidableEq J] (x : J → w142571 v642603) (A : J → Finset v642603)
    (hx : ∀ j, (x j).w892331 (A j)) (hA : Pairwise fun i j => Disjoint (A i) (A j)) (l : List J)
    (hl : l.Nodup) : W.F (l.foldr (fun j y => (x j).add y) w142571.v665726) =
      (l.map fun j => W.F (x j)).foldr w903466.box 0 := by
  induction l with
  | nil => exact W.w646749
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.1 hl).1
    have w220781 : (l.foldr (fun j y => (x j).add y) w142571.v665726).w892331 (l.toFinset.biUnion A) := by
      rw [← v043397 x l hl.of_cons]
      exact w142571.w534032 _ x A (fun i _ => hx i) fun i _ k _ ne => hA ne
    have hdisj : Disjoint (A j) (l.toFinset.biUnion A) := Finset.disjoint_biUnion_right _ _ _
      |>.2 fun i hi => hA fun e => hj (e ▸ List.mem_toFinset.1 hi)
    rw [List.foldr_cons, W.add _ _ _ _ (hx j) w220781 hdisj, ih hl.of_cons, List.map_cons,
      List.foldr_cons]

theorem w089118 {J : Type} (s : Finset J) (x : J → w142571 v642603) (A : J → Finset v642603)
    (h : ∀ j, (x j).w892331 (A j)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    W.F (w142571.v078602 s x) = w381257 s fun j => W.F (x j) := by
  classical
  conv_lhs => rw [← Finset.toList_toFinset s]
  rw [v043397 x _ s.nodup_toList, w607787 x A h hd _ s.nodup_toList]
  rfl

theorem v719382 {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → w142571 v642603}
    (h : ∀ i ≠ j, x i = w142571.v665726) : w142571.v078602 Finset.univ x = x j := by
  rw [← Finset.insert_erase (Finset.mem_univ j), w142571.v801870,
    v293834 _ fun i hi => h i (Finset.ne_of_mem_erase hi), w142571.w020905]

theorem w003367 {m : ℕ} (c : w895936 m) (j : Fin m) {x : w142571 v642603} (hx : x.w892331 (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .v665726) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • w381257 Finset.univ fun k => c.g j k • W.F x := by
  have w462571 : c.pow (Function.update (fun _ => w142571.v665726) j x) =
      (w142571.v078602 Finset.univ fun k => x.move (c.g j k).1).v563462 (1 / √(c.q j : ℝ)) := by
    rw [w895936.pow, w142571.w110504, v719382 j fun i hi => ?_]
    · rw [Function.update_self, w142571.w110504]
    · rw [Function.update_of_ne hi, w142571.w110504]
      simp only [w142571.w903153]
      rw [v293834 _ fun _ _ => rfl, w142571.w729646
        (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos i))))]
  have w621592 : ∀ k, (x.move (c.g j k).1).w892331 (c.I' j k) := fun k =>
    hx.move (c.w727026 j k) (c.w249021 j k)
  have hd : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.w038914 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  have hcoe : ((NNReal.sqrt (c.q j))⁻¹ : NNReal) = (1 / √(c.q j : ℝ) : ℝ) := by simp
  rw [w462571, ← hcoe,
    W.scale _ _ (by simpa using (c.pos j).ne')
      ⟨_, w142571.w534032 _ _ _ (fun k _ => w621592 k) fun k _ k' _ ne => hd ne⟩,
    w089118 _ _ (c.I' j) w621592 hd]
  congr 2
  funext k
  exact (w515599 (c.g j k) ⟨_, hx⟩).symm

private noncomputable def w250026 {σ : Type} [Fintype σ] {I : σ → Finset v642603}
    (hI : Pairwise fun α β => Disjoint (I α) (I β)) {q : σ → ℕ} (hq : ∀ α, 0 < q α)
    {g : ∀ α, Fin (q α) → w328301}
    {I' : ∀ α, Fin (q α) → Finset v642603}
    (hg : ∀ α k, (w253013 (I α)).move (g α k).1 = w253013 (I' α k) ∧
      (v187697 (I α)).move (g α k).1 = v187697 (I' α k))
    (hI' : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2)) :
    w895936 (Fintype.card σ) where
  I j := I ((Fintype.equivFin σ).symm j)
  w821279 j j' ne := hI ((Fintype.equivFin σ).symm.injective.ne ne)
  q j := q ((Fintype.equivFin σ).symm j)
  pos j := hq _
  g j k := g _ k
  I' j k := I' _ k
  w727026 j k := (hg _ k).1
  w249021 j k := (hg _ k).2
  w038914 := by
    rintro ⟨a, k⟩ ⟨b, l⟩ ne
    refine hI' (i := ⟨_, k⟩) (j := ⟨_, l⟩) fun e => ne ?_
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := (Fintype.equivFin σ).symm.injective e₁
    rw [eq_of_heq e₂]

theorem w441989 {σ : Type} [Fintype σ] {I : σ → Finset v642603}
    (w821279 : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → w328301} {I' : ∀ α, Fin (q α) → Finset v642603}
    (w727026 : ∀ α k, (w253013 (I α)).move (g α k).1 = w253013 (I' α k) ∧
      (v187697 (I α)).move (g α k).1 = v187697 (I' α k))
    (w038914 : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, w142571.w892331 x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun k => g α k • W.F x)) :
    w100056 v (fun i => (z i).1) a = w100056 v (fun i => (z i).2) a := by
  classical
  set c := w250026 w821279 pos w727026 w038914
  have w599524 : ∀ i, ∃ x : Fin (Fintype.card σ) → w142571 v642603, (∀ j, (x j).w892331 (c.I j)) ∧
      z i = (W.F (w142571.w849374 (List.ofFn x)), W.F (c.pow x)) := by
    intro i
    rcases hz i with w579418 | ⟨α, x, hx, hzi⟩
    · refine ⟨fun _ => w142571.v665726, fun _ => w142571.w413883, ?_⟩
      rw [w579418, c.v538153.1, c.v538153.2, W.w646749]
    · obtain ⟨j, rfl⟩ := (Fintype.equivFin σ).symm.surjective α
      refine ⟨Function.update (fun _ => w142571.v665726) j x, fun j' => ?_, ?_⟩
      · by_cases h : j' = j <;> simp [h, w142571.w413883]
        exact hx
      · rw [hzi, w142571.w110504, v719382 j fun i hi => Function.update_of_ne hi _ _,
          Function.update_self, w003367 c j hx]
        rfl
  choose x hx hzx using w599524
  simp only [hzx]
  exact (W.power c v x a hx).symm

end Power

end w357961.w534253.w357961.w080701.w910652
