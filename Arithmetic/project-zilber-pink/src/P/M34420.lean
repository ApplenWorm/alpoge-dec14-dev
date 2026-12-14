import P.M18682
import P.M24192
import P.M56106

set_option autoImplicit false
noncomputable section
namespace w228282.w753698
open Matrix Complex w810138 w228282.LT.w605654
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem w405115 (h4 : w781981) (𝔮 𝔟 w271382 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, w155687 A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : w271382 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)),
      (∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ w271382, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = w496204 A A') ∧
      ∀ X, w668408 𝔥 X ↔ ∃ T T', X = w228578 T T' ∧ w668408 𝔮 T ∧ w668408 w271382 T' ∧ T' ∈ v460018 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ w271382, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = w496204 A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, w649876.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, w560602, rfl⟩ ⟨B, w747348, B', w583709, w462446, w810668, rfl⟩
        exact ⟨_, add_mem a1 w747348, _, add_mem a2 w583709, add_sub_add_comm A' B' A B ▸ add_mem a3 w462446,
          fun j => by rw [add_mulVec, add_mulVec, w560602, w810668], w682522 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, w560602, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, w271382.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, w560602], w410701 ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, w560602, rfl⟩ ⟨B, w747348, B', w583709, w462446, w810668, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 w747348, _, w271382.lie_mem a2 w583709, ?_,
          fun j => (z _ (hq a2) _ (hq w583709) j).trans (z _ a1 _ w747348 j).symm, by
            rw [Ring.lie_def, w600590, w600590, w097241]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ w462446) ((𝔟.mem_normalizer_iff _).1 (hn (hq w583709)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun _ => Iff.rfl, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, w560602⟩ : ∃ Y ∈ v015092 𝔮, ∃ Y' ∈ v015092 w271382, Y' - Y ∈ v015092 𝔟 ∧ w779923 X = w496204 Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ v015092 𝔮, ∃ Y' ∈ v015092 w271382, Y' - Y ∈ v015092 𝔟 ∧ M = w496204 Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, w649876.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, w320275 A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, w747348, B', w583709, w462446, rfl⟩
        exact ⟨_, add_mem a1 w747348, _, add_mem a2 w583709, add_sub_add_comm A' B' A B ▸ add_mem a3 w462446, w682522 ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (v015092 𝔮).smul_mem c a1, _, (v015092 w271382).smul_mem c a2, smul_sub c A' A ▸ (v015092 𝔟).smul_mem c a3, w410701 ..⟩
    obtain ⟨T, T', rfl⟩ := w683382 h4 h.1 w560602
    obtain ⟨rfl, rfl⟩ := w592851 ((w787954 h4 T T' h.1).symm.trans w560602)
    obtain ⟨w747348, w583709⟩ := (w505129 T T').1 h.1
    exact ⟨T, T', rfl, ⟨w747348, hP, a1⟩, ⟨w583709, fun A hA => hP A (hq hA), a2⟩, w583709, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (w505129 T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, w101330.2 fun f => ⟨_, w101330.1 a1.2.2 f, _, w101330.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (w779923 T') (w779923 T) ▸ w101330.1 a3.2 f, fun j => ?_, by
        rw [w787954 h4 T T' hm, w360105 _ f.map_zero]⟩⟩
    · rintro _ ⟨A, w747348, A', w583709, -, w810668, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A w747348
      exact ⟨w177391.2 ⟨c1, (hP A' (hq w583709)).1⟩, c, (w015647 c).2 ⟨c2, fun j => (w810668 j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ w982834 g r, (w779923 T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (w329511 _ _ j).2 fun y => by
          rw [Matrix.map_apply, (w329511 _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem w385629 {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {U : Submodule ℚ V} (φ : V →ₗ[ℚ] ℚ) {B₀ B : V}
    (h0 : φ B₀ ≠ 0) (h : ∀ A ∈ S, φ B₀ • A - φ A • B₀ ∈ U) (hB : B ∈ Submodule.span ℚ S) (e : φ B = 0) : B ∈ U := by
  have : φ B₀ • B - φ B • B₀ ∈ U := by
    clear e
    induction hB using Submodule.span_induction with
    | mem A a => exact h A a
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, smul_add, add_smul, add_sub_add_comm]; exact add_mem a b
    | smul t _ _ a => rw [map_smul, smul_comm, smul_assoc, ← smul_sub]; exact U.smul_mem t a
  rwa [e, zero_smul, sub_zero, U.smul_mem_iff h0] at this

def w281099 (γ : w467740 G) (N : ℕ) (A : v460876 G ℚ) : Prop :=
  ∃ B : v460876 G ℤ, (∀ i j, |B i j| ≤ N) ∧ v886128 B = v886128 γ.1 * A * v886128 γ⁻¹.1
theorem w439204 (γ : w467740 G) : v886128 γ⁻¹.1 * v886128 γ.1 = 1 := by
  rw [← w228282.w231131, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w035324 (γ : w467740 G) : v886128 γ.1 * v886128 γ⁻¹.1 = 1 := by
  rw [← w228282.w231131, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem w951664 {γ : w467740 G} {𝔩 w431854 : Lie G} {N : ℕ} (c : w773707 (v886128 γ.1) 𝔩 w431854) (h : w591806 w431854.toSubmodule N) (A : v460876 G ℚ)
    (a : A ∈ 𝔩) : A ∈ Submodule.span ℚ {A ∈ 𝔩 | w281099 γ N A} := by
  have e : ∀ X, v886128 γ.1 * (v886128 γ⁻¹.1 * X * v886128 γ.1) * v886128 γ⁻¹.1 = X := fun X => by
    rw [mul_assoc, mul_assoc, w035324, mul_one, ← mul_assoc, w035324, one_mul]
  have k : ∀ X ∈ Submodule.span ℚ
      {A ∈ w431854.toSubmodule | ∃ B : v460876 G ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A},
      v886128 γ⁻¹.1 * X * v886128 γ.1 ∈ Submodule.span ℚ {A ∈ 𝔩 | w281099 γ N A} := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem X x =>
      obtain ⟨x, B, w747348, w583709⟩ := x
      exact Submodule.subset_span ⟨(c _).2 (by rw [← w228282.w973586, e]; exact x), B, w747348, w583709.trans (e X).symm⟩
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | smul t _ _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ t a
  have := k _ (h ((c A).1 a))
  rwa [← w228282.w973586, mul_assoc, mul_assoc, w439204, mul_one, ← mul_assoc, w439204, one_mul] at this

theorem w546246 (l : w326116) {𝔮 𝔟 w271382 : Lie (g + r)} {𝔥 : Lie ((g + g) + (r + r))} {γ : w467740 (g + r)} (hγ : w419489 γ)
    (hP : ∀ A ∈ 𝔮, w155687 A) (hb : 𝔟 ≤ 𝔮) (hq : w271382 ≤ 𝔮)
    (w707706 : ∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ w271382, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = w496204 A A')
    {R N : ℕ} (h1 : R ≤ N) (h2 : R * R + R * R ≤ N) (w582664 : ∀ A ∈ 𝔟, A ∈ Submodule.span ℚ {A ∈ 𝔟 | w281099 γ R A})
    (sq : ∀ A ∈ w271382, A ∈ Submodule.span ℚ {A ∈ w271382 | w281099 γ R A}) : w117227 𝔥 N := by
  obtain ⟨δ, hδ, e1, -⟩ := (l.w055765 g r g r).2.1 γ γ hγ hγ
  have hα := ((l.w051665 g r).2.2.1 γ hγ).1.2
  have hβ := ((l.w051665 g r).2.2.1 _ (w228282.w208700 l hγ)).1.2
  have e2 : v886128 δ.1 = w496204 (v886128 γ.1) (v886128 γ.1) := by rw [e1]; exact w360105 _ Int.cast_zero _ _
  have w694113 : v886128 δ⁻¹.1 = w496204 (v886128 γ⁻¹.1) (v886128 γ⁻¹.1) := by
    rw [w228282.w973586 δ, e2]; exact Matrix.inv_eq_left_inv (by rw [w600590, w439204, w544837])
  have gen : ∀ A A', w281099 γ N A → w281099 γ N A' → w281099 δ N (w496204 A A') := by
    rintro A A' ⟨B, w747348, w583709⟩ ⟨B', w462446, w810668⟩
    refine ⟨w496204 B B', fun x y => ?_, by
      rw [e2, w694113, w600590, w600590, ← w583709, ← w810668]; exact w360105 _ Int.cast_zero _ _⟩
    obtain ⟨u, rfl⟩ := (w950498 g r g r).surjective x
    obtain ⟨v, rfl⟩ := (w950498 g r g r).surjective y
    rw [w580255]
    rcases u with u | u <;> rcases v with v | v
    exacts [w747348 u v, by simp, by simp, w462446 u v]
  have up : ∀ A, w281099 γ R A → w281099 γ N A := fun A ⟨B, w747348, w583709⟩ => ⟨B, fun i j => (w747348 i j).trans (by exact_mod_cast h1), w583709⟩
  let U := Submodule.span ℚ {X ∈ 𝔥 | w281099 δ N X}
  let d1 : v460876 (g + r) ℚ →ₗ[ℚ] v460876 ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => w496204 A A, fun _ _ => (w682522 ..).symm⟩, fun _ _ => (w410701 ..).symm⟩
  let d2 : v460876 (g + r) ℚ →ₗ[ℚ] v460876 ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => w496204 A 0, fun _ _ => by rw [w682522, add_zero]⟩, fun _ _ => by simp only [RingHom.id_apply, w410701, smul_zero]⟩
  have w456038 : ∀ A ∈ w271382, A ∈ U.comap d1 := fun A a => (Submodule.span_le (p := U.comap d1)).2 (fun B b =>
    show w496204 B B ∈ U from Submodule.subset_span ⟨(w707706 _).2 ⟨B, hq b.1, B, b.1, by rw [sub_self]; exact zero_mem _,
      fun _ => rfl, rfl⟩, gen _ _ (up _ b.2) (up _ b.2)⟩) (sq A a)
  have w450000 : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → w281099 γ N A → A ∈ U.comap d2 := fun A a z s =>
    show w496204 A 0 ∈ U from Submodule.subset_span ⟨(w707706 _).2 ⟨A, hb a, 0, zero_mem _, sub_mem (zero_mem _) a,
      fun j => by rw [z, zero_mulVec], rfl⟩, gen _ _ s ⟨0, by simp, by simp [v886128]⟩⟩
  have w475049 : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → A ∈ U.comap d2 := fun A a z => by
    by_cases H : ∃ B ∈ 𝔟, w281099 γ R B ∧ ∃ j, B *ᵥ low ℚ g j ≠ 0
    swap
    · exact (Submodule.span_le (p := U.comap d2)).2
        (fun B b => w450000 B b.1 (fun j => by_contra fun n => H ⟨B, b.1, b.2, j, n⟩) (up _ b.2)) (w582664 A a)
    obtain ⟨B₀, w277002, ⟨C₀, c1, c2⟩, j, n0⟩ := H
    let k : w613553 (g + r) := .inl (Fin.natAdd g j)
    let φ : v460876 (g + r) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun A => (v886128 γ.1 * A * v886128 γ⁻¹.1) k k, fun _ _ => by rw [mul_add, add_mul]; rfl⟩,
      fun _ _ => by simp only [mul_smul_comm, smul_mul_assoc]; rfl⟩
    have hφ : ∀ A c, A *ᵥ low ℚ g j = c • low ℚ g j → φ A = c := fun A c h =>
      ((w329511 (v886128 γ.1 * A * v886128 γ⁻¹.1) c j).1
        (by rw [← mulVec_mulVec, ← mulVec_mulVec, hβ, h, mulVec_smul, hα]) k).trans (if_pos rfl)
    have hφ' : ∀ A ∈ 𝔟, ∀ i, A *ᵥ low ℚ g i = φ A • low ℚ g i := fun A a i => by
      obtain ⟨-, c, h⟩ := hP A (hb a)
      rw [hφ A c (h j), h]
    have t : ∀ a b : ℤ, |a| ≤ R → |b| ≤ R → |a * b| ≤ R * R := fun a b h h' => by
      rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _)
    refine w385629 φ (B₀ := B₀) (fun e => n0 (by rw [hφ' B₀ w277002, e, zero_smul])) ?_ (w582664 A a) (hφ A 0 (by rw [z, zero_smul]))
    rintro B ⟨b, C, w915672, w905775⟩
    refine w450000 _ (sub_mem (𝔟.smul_mem _ b) (𝔟.smul_mem _ w277002))
      (fun i => by rw [sub_mulVec, smul_mulVec, smul_mulVec, hφ' B b, hφ' B₀ w277002, smul_comm, sub_self])
      ⟨of fun x y => C₀ k k * C x y - C k k * C₀ x y, fun x y => (abs_sub _ _).trans
        ((add_le_add (t _ _ (c1 _ _) (w915672 _ _)) (t _ _ (w915672 _ _) (c1 _ _))).trans (by exact_mod_cast h2)), ?_⟩
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      show φ B₀ = C₀ k k from (congrFun₂ c2 k k).symm, show φ B = C k k from (congrFun₂ w905775 k k).symm, ← c2, ← w905775]
    ext x y
    simp [v886128]
  refine ⟨δ, hδ, fun X x => ?_⟩
  obtain ⟨A, a, A', a', b, z, rfl⟩ := (w707706 X).1 x
  rw [show w496204 A A' = w496204 A' A' - w496204 (A' - A) 0 by rw [w097241, sub_sub_cancel, sub_zero]]
  exact U.sub_mem (w456038 A' a') (w475049 _ b fun j => by rw [sub_mulVec, z, sub_self])

end w228282.w753698

namespace w056784.S
open w810138 w228282 Matrix MvPolynomial
open w228282.C (w203803)
open w299695 (w524132 E Le)
attribute [local irreducible] w299695.E w299695.w731930

theorem w585587 {σ τ : Type} {w : τ → ℕ} {f : σ → τ} {P : MvPolynomial σ ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (w ∘ f) k) :
    (rename f P).IsWeightedHomogeneous w k := fun d hd => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← h hu, Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) fun _ _ _ => add_smul ..

theorem w597324 (l : w326116) (w747348 : w971503) (w841755 : w701186) (w656176 : w638137) (w082701 : w686870) : w382575 := by
  intro g M lv r R w785716 𝔮 𝔟 w271382 w200115 γ a sl ha hγ hs
  have hR : w524132 R := (lv.w744622.E 95).mono w785716.1
  have b := w841755 g r M _ _ (w656176 g M (lv.mono (by norm_num) le_rfl)).good
  have b₂ := w841755 (g + g) (r + r) M _ _ (w656176 (g + g) M (lv.v863677.mono (by norm_num) le_rfl)).good
  obtain ⟨a', hw, ha', -⟩ := sl.ex a ha
  obtain ⟨𝔥, w746137, w707706⟩ := w228282.w753698.w405115 l.w751528 𝔮 𝔟 w271382 ha.2.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (w707706 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, w592866⟩ := (w747348 g r).2 g r M
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs w271382 (.inr (.inr rfl))
  have n0 : Le 98 R (R * R) := Le.mul (.v570375 le_rfl) (.v570375 le_rfl)
  have w570428 : g + r + (g + r) ≤ E 10 R := w299695.up (w299695.w938564 hR (Le.add (.v570375 w785716.2) (.v570375 w785716.2)))
  obtain ⟨μ, hμ, ρ, 𝒢, p1, p2, w042049⟩ := w082701 (g + g) M lv.v863677 (r + r) (E 10 R) ⟨w299695.w718892 10 w785716.1, by omega⟩ 𝔥 _ a₂
    (w228282.w753698.w546246 l hγ ha.2.1 sl.le.1 sl.le.2.2.1 w746137 (w299695.w633640 10 R) (w299695.up (w299695.w938564 hR (n0.add n0)))
      (w228282.w753698.w951664 c1 s1) (w228282.w753698.w951664 c2 s2))
  clear n0
  rw [w299695.w579519] at hμ p1 p2
  have w382937 := fun p p' => ((l.w055765 g r g r).1 p p').1.2
  refine ⟨μ, hμ, ρ, rename (Sum.map id fun k => (π₁ k, π₂ k)) '' 𝒢, ?_, p2, fun p hp p' hp' =>
    Iff.trans (b := w228578 p p' ∈ w059429 (w457624 (g + g) (r + r) M) (w228282.v460018 𝔥 (w228578 a a'))) ?_ ⟨?_, ?_⟩⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨w087246, k, w105579⟩ := p1 F hF
    refine ⟨fun t x h1 h2 => ?_, k, w585587 (by rw [Sum.elim_comp_map]; exact w105579)⟩
    rw [aeval_rename]
    exact w087246 _ x h1 fun i => h2 _
  · rw [w042049, Set.forall_mem_image, v996760, Set.mem_sep_iff, funext (hπ p hp p' hp')]
    simp only [aeval_rename, Sum.elim_comp_map]
    exact ⟨fun h => ⟨w382937 p p' ⟨hp, hp'⟩, h⟩, fun h => h.2⟩
  · rintro ⟨δ, hδ, z, hz, e'⟩
    obtain ⟨s, s0, e⟩ := ((b₂.mem δ).1 hδ).2 z hz.1
    rw [← e'] at e
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (w707706 z).1 (a₂.w784722.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → w228282.co M p k * w228282.co M p' k' = s * (w228282.co M x k * w228282.co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := w592866 k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (w203803 ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', w694113⟩ := b.sep p' hp' y a2.1 (w203803 ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, w694113 ▸ a2, e2 ▸ w694113 ▸ a3⟩
  · rintro ⟨δ, hδ, δ', w472162, a1, a2, a3⟩
    obtain ⟨s, s0, e⟩ := ((b.mem δ).1 hδ).2 p hp
    obtain ⟨t, t0, e'⟩ := ((b.mem δ').1 w472162).2 p' hp'
    obtain ⟨ε, hε, e2⟩ := b₂.sep _ (w382937 _ _ ⟨a1.1, a2.1⟩) _ (w382937 p p' ⟨hp, hp'⟩) (w203803 ⟨s * t, mul_ne_zero s0 t0,
      funext fun k => by
        rw [Pi.smul_apply, hπ _ a1.1 _ a2.1, hπ p hp p' hp', e, e']
        exact mul_mul_mul_comm _ _ _ _⟩)
    exact ⟨ε, hε, _, a₂.w784722.2 ((w707706 _).2 ⟨_, _, rfl, a1, a2, a3⟩), e2⟩

end w056784.S
