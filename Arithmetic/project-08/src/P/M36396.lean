module

public import P.M55688

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.v317288
variable {B Z W V A Z' W' : Type} {X X' : V → Type}

theorem w825182 {T : w889322 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.w857491 n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

theorem w085598 {S : w889322 B Z W V X} {T : w889322 B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.w595371 T ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hS
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 hT
  obtain ⟨w', hw'⟩ := Function.ne_iff.1 hz'
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b, z' b)) (fun b => (w b, w' b)) fun v => (x v, x' v))

variable [Fintype B] [DecidableEq B] [Fintype Z]

theorem w204870 {T : w889322 B Z W V X} (h0 : T ≠ 0) :
    ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ T.v038025 u θ ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => ?_, fun h => hw ?_⟩
  · by_cases e : z' = z b <;> simp [e]
  · funext x
    simpa [w889322.v038025, Fintype.prod_boole, ← funext_iff] using congrFun h x

def w154686 (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → w933840 X (fun _ : A => Z × W) p) →
    w933840 (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem w239071 (T : w889322 B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n → w933840 X (fun _ : A => Z × W) p) :
    w857491 n (T.v276697 node) x = (T.w857491 n).v276697 node fun p => w154686 X Z W A n p (x p) := by
  classical
  simp only [w857491, w889322.v276697]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem w144028 (F : Flat) (T : w889322 B Z W V X) (node : A → B) (n : ℕ) (y : V ⊕ A → v297605) :
    n * F.val (w156992 (T.v276697 node) y) ≤ F.val (w156992 ((T.w857491 n).v276697 node) y) :=
  F.pow (T.v276697 node) y n ▸ F.v163401 (v949032.sub' (w154686 X Z W A n) (w239071 T node n)) y

section w237764
variable {D : w974874 B} {ε γ₀ : ℝ}

omit [Fintype B] [DecidableEq B] in
theorem w009009 (D : w974874 B) (b : B) : (D.v048733 b).Finite := (Set.toFinite _).image _

omit [Fintype B] [DecidableEq B] in
theorem w316018 (D : w974874 B) (t : D.J → ℝ) (b : B) : (D.w268908 t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

omit [Fintype B] in
theorem w431261 (hD : D.w767388 ε γ₀) (b : B) : (D.v048733 b).Nonempty :=
  let ⟨a, ha⟩ := hD.w069986 b
  ⟨_, a, ha, rfl⟩

omit [Fintype B] in
theorem w549707 (hD : D.w767388 ε γ₀) (hγ : 0 < γ₀) (t : D.J → ℝ) (b : B) : (D.w268908 t b).Nonempty := by
  obtain ⟨a, ha⟩ := hD.w069986 b
  rcases hc : D.w263723 a with _ | i
  · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.w160781 i)).ne'
  refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
  exact (hD.w066481 _ _ (hD.w434994 j)).trans <| (mem_filter.1 hj).2 ▸ (hD.w066481 a i hc).symm.trans ha

omit [Fintype B] in
theorem w840305 (hD : D.w767388 ε γ₀) {t : D.J → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (b : B) :
    D.w268908 t b ⊆ convexHull ℝ (D.v048733 b) := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
  · have hk : D.pos (D.w392221 j) ∈ D.v048733 (D.w860584 j) := ⟨_, rfl, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.w839152 j) (ht j)

omit [Fintype B] [DecidableEq B] in
theorem w565372 {R : Set v297605} {K S : B → Set v297605} (hK : w485098 R K) (hfin : ∀ b, (S b).Finite)
    (w713276 : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    w485098 R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(w713276 b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

omit [Fintype B] [DecidableEq V] in
theorem w672144 (hD : D.w767388 ε γ₀) {y : V → v297605} (hR : ∀ b, D.v048733 b ⊆ w349048 y) :
    Flat.w844658 (D.w357705 y) ≤ Flat.w844658 y := by
  refine w451163 _ _ ?_
  rintro (v | a | j | j)
  · exact (w186413 y v).2
  · exact hR _ ⟨a, rfl, rfl⟩
  · exact hR _ ⟨D.w392221 j, rfl, rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.w839152 j)

end w237764

end w357961.v174784.v317288
