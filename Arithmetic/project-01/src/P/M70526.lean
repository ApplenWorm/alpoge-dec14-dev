import P.M20782
import P.M65103
set_option autoImplicit false

open MvPolynomial
namespace w675311
open w341306 (Over)
open w341306.w007136
theorem w000506.v122109 (el : w629461) (w582664 : w800738) (gi : w296071) (w302158 : w238359) (sl : w962545) {s n c₀ d : ℕ} {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [IsAlgClosed L]
    [Algebra k L] (j : K →+* L) {F : w572068 s n L} (hF : w294144 d F) {O : ValuationSubring L} (o : Over k O) {F' : w572068 s n K} {g' : GL (Fin n) L}
    (w113447 : w966096 c₀ d (O.comap j) F') (e : map j F' = w547636 g'.val F) : ∃ (g : GL (Fin n) L) (B : Set L), (∃ I, v107955 k ⊤ F g I) ∧ B.Finite ∧ B ⊆ O ∧
      ∀ O' : ValuationSubring L, Over k O' → B ⊆ O' → w966096 c₀ d O' (w547636 g.val F) ∧ ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O'.comap j).valuation (z i) = 1) ∧
        ∀ α, ∃ c : Fin q' → L, (∀ i, c i ∈ O') ∧ ∀ D : Derivation k L L, D ((w547636 g.val F).coeff α) = ∑ i, c i * (D (j (z i)) / j (z i)) := by
  obtain ⟨ε⟩ := el s n c₀ d
  have h1 : w294144 d (map j F') := e ▸ ((w582664 s n L F).2.2.2.1 d hF).1 _
  have g1 : w966096 c₀ d O (map j F') := by
    obtain ⟨u, l, v⟩ := (ε.good K _ F' ((support_map_of_injective F' j.injective).ge.trans h1)).1 w113447
    obtain ⟨v0, v1, v2⟩ := v791575.1 v
    refine (ε.good L O _ h1).2 ⟨fun α => (congrArg (· ∈ O) (coeff_map j F' α)).mpr (u α), l, ?_⟩
    rw [((w582664 s n K F').2.2.2.2.2.1 L j).2.2.2.1]
    exact v791575.2 ⟨(_root_.map_ne_zero j).2 v0, v1, (congrArg (· ∈ O) (map_inv₀ j _)).mp v2⟩
  obtain ⟨g, I, s1, s2, w624511⟩ := w302158 s n c₀ d k L O _ o g1
  have h2 := ((w582664 s n L _).2.2.2.1 d h1).1 g.val
  obtain ⟨c2, l, hl⟩ := (ε.good L O _ h2).1 (gi s n c₀ d L O _ g h1 s1 g1)
  have w659517 : w547636 (g' * g).val F = w547636 g.val (map j F') := by rw [e, (w582664 s n L F).2.1, Units.val_mul]
  obtain ⟨a0, a1, a2⟩ := v791575.1 w624511
  obtain ⟨w277002, w747348, w583709⟩ := v791575.1 hl
  refine ⟨g' * g, (Set.range (fun α => (map j F').coeff α) ∪ Set.range fun α => (w547636 g.val (map j F')).coeff α) ∪
      (Set.range (fun p : _ × _ => g.val p.1 p.2) ∪ Set.range fun p : _ × _ => (g⁻¹).val p.1 p.2) ∪ ({_, _} ∪ {_, _}),
    ⟨I, fun _ _ => ⟨trivial, trivial⟩, by rw [w659517]; exact s2, by rw [w659517]; exact v791575.2 ⟨a0, trivial, trivial⟩⟩,
    (((fin _).union (fin _)).union ((Set.finite_range _).union (Set.finite_range _))).union ((Set.toFinite _).union (Set.toFinite _)),
    Set.union_subset (Set.union_subset (Set.union_subset (Set.range_subset_iff.2 ((ε.good L O _ h1).1 g1).1) (Set.range_subset_iff.2 c2))
      (Set.union_subset (Set.range_subset_iff.2 fun p => (s1 _ _).1) (Set.range_subset_iff.2 fun p => (s1 _ _).2))) (Set.union_subset (Set.pair_subset a1 a2) (Set.pair_subset w747348 w583709)),
    fun O' _ m => ?_⟩
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.pair_subset_iff] at m
  obtain ⟨⟨⟨m1, w066881⟩, w894543, w258653⟩, w743280, w399601⟩ := m
  rw [w659517]
  obtain ⟨q, z, w617143, w020316⟩ := w310956 (k := k) (O := O') j (map j F').support (a := fun β => F'.coeff β) fun β => (congrArg (· ∈ O') (coeff_map j F' β)).mp (m1 β)
  refine ⟨(ε.good L O' _ h2).2 ⟨w066881, l, v791575.2 ⟨w277002, w399601⟩⟩, q, z, w617143, fun α => ?_⟩
  obtain ⟨c, u, w⟩ := (sl s n k L O' _ g I ⟨fun a b => ⟨w894543 (a, b), w258653 (a, b)⟩, s2, v791575.2 ⟨a0, w743280⟩⟩ m1).1 α
  exact (w020316 c u).imp fun c' h => ⟨h.1, fun D => (w D).trans ((Finset.sum_congr rfl fun β _ => by rw [coeff_map]).trans (h.2 D))⟩

theorem w225786 : w566127 → w629461 → w296071 → w238359 → w962545 → w341306.w364395 → w283895 := by
  intro w091031 el gi w302158 sl w276667 s n c₀ d k K _ _ _ _ F 𝒯 hF f h
  have := fun O : {O : ValuationSubring (AlgebraicClosure K) // Over k O ∧ v379426 c₀ d (O.comap (algebraMap K _)) F} =>
    w000506.v122109 el w091031.w547636 gi w302158 sl (algebraMap K (AlgebraicClosure K)) (((w091031.w547636 s n K F).2.2.2.2.2.1 _ _).2.2.2.2 d hF) O.2.1 O.2.2.choose_spec.choose_spec.1 O.2.2.choose_spec.choose_spec.2
  choose g B h1 h2 h3 h4 using this
  obtain ⟨q, e, he⟩ := v738330 f (fun T (O : ValuationSubring (AlgebraicClosure K)) =>
      Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T ⊆ O) (fun i O => B i ⊆ O) fun T m => by
    refine w276667 _ _ (Set.range (algebraMap k (AlgebraicClosure K)) ∪ algebraMap K (AlgebraicClosure K) '' T) B h2 fun O u => ?_
    rw [Set.union_subset_iff, Set.range_subset_iff, Set.image_subset_iff] at u
    exact ⟨⟨O, u.1, h T m _ (fun a => (congrArg (· ∈ O) (IsScalarTower.algebraMap_apply k K _ a)).mp (u.1 a)) u.2⟩, h3 _⟩
  exact ⟨q, fun j => g (e j), fun j => h1 _, fun O o ⟨T, m, u⟩ =>
    (he O T m (Set.union_subset (Set.range_subset_iff.2 o) (Set.image_subset_iff.2 u))).imp fun j b => h4 _ O o b⟩
end w675311
