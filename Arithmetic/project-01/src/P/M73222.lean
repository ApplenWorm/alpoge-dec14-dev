import P.M02595
import P.M69248
import P.M66252
import P.M35401
import P.M04546
import P.M88735

namespace w595962

open w807688 IntermediateField NumberField w823596.w686899

theorem w684216 {α δ z : w340002} {l : List w340002} (int : ∀ x ∈ l, w557413 0 x {v | v ∈ [1]}) {κ : Type}
    [NumberField ℚ⟮α, z⟯] (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)) (mem : ∀ i, ((b i : ℚ⟮α, z⟯) : w340002) ∈ l) :
    w655541 ℚ⟮α⟯ δ z ↔ ∀ γ : RingAut w340002, γ α = α → γ z = z ∨ w500549 δ 1 {w | w ∈ l.map fun x => γ x - x} := by
  have fix (γ : RingAut w340002) {s : Set w340002} (h : ∀ x ∈ s, γ x = x) : ∀ x ∈ adjoin ℚ s, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  refine ⟨fun h γ hγ => or_iff_not_imp_left.2 fun ne p _ ι u => ?_, fun h p _ ι γ u f => ?_⟩
  · obtain ⟨i, hi⟩ := w983457 (ι := ι) (adjoin.mono ℚ {α} {α, z} (by simp)) (fun s f => fix s.1 (by
      rintro _ (rfl | rfl)
      exacts [s.2 _ (mem_adjoin_simple_self ℚ _), h p ι s u f])) b (γ := ⟨γ, fix γ (by simpa using hγ)⟩)
      (subset_adjoin ℚ _ (by simp)) ne
    exact ⟨_, List.mem_map_of_mem (mem i), fun o => by norm_num [show γ _ - _ = 0 from o] at hi, by simpa using hi⟩
  refine (h γ.1 (γ.2 _ (mem_adjoin_simple_self ℚ α))).resolve_right fun d => ?_
  obtain ⟨_, m, -, le⟩ := d p ι u
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, m, -, le'⟩ := int x hx p ι (Fact.out : p.Prime).pos
  rw [List.mem_singleton.1 m] at le'
  rw [map_one, norm_one] at le le'
  exact le.not_gt (by simpa using f x le')

theorem w073023 : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (L : w870640) [NumberField L] β n, L ≤ ℚ⟮β⟯ → β ∈ w823596.w199237 n →
    ∃ (κ : Type) (b : Module.Basis κ ℤ (𝓞 L)), ∀ i,
      ((b i : L) : w340002) ∈ w823596.w199237 (H n) ∧ w557413 0 (b i : L) {v | v ∈ [1]} := by
  obtain ⟨Φ, ⟨hΦ, -⟩, w739387⟩ := w823596.w680562
  obtain ⟨Ψ, ⟨hΨ, -⟩, basis⟩ := w823596.w755915
  refine ⟨fun n => Ψ (n + Φ n), by fun_prop, fun L _ β n le ⟨P, p₁, p₂, p₃, p₄⟩ => ?_⟩
  obtain ⟨d₁, d₂⟩ := w739387 ℚ⟮β⟯ n (AdjoinSimple.gen ℚ β) (lift_injective _ ((lift_adjoin_simple ℚ _ _).trans
    (lift_top ℚ _).symm)) ⟨P, p₁, p₂, p₃, Subtype.ext ((Polynomial.aeval_algHom_apply
      (algebraMap ℚ⟮β⟯ w340002).toIntAlgHom _ P).symm.trans p₄)⟩
  let _ := (inclusion le).toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := basis L (n + Φ n) (le_add_right ((finrank_le_of_le_right le).trans d₁)) (le_add_left
    ((Int.natAbs_le_of_dvd_ne_zero (discr_dvd_discr L ℚ⟮β⟯) (discr_ne_zero _)).trans d₂))
  exact ⟨_, b, fun i => ⟨(hb i).imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
    (Polynomial.aeval_algHom_apply (algebraMap L w340002).toIntAlgHom _ P).trans (by rw [k.2.2.2, map_zero])⟩,
    fun p _ ι _ => ⟨1, List.mem_cons_self, one_ne_zero, by simpa using w823596.w438978 (m := 1) (z := ι (b i : L)) (by
      rw [Nat.cast_one, one_mul]
      exact map_isIntegral_int (ι.comp (algebraMap L w340002)) (b i).2)⟩⟩⟩

attribute [local irreducible] Computable w557413 w500549

attribute [local irreducible] adjoin in
theorem w630208 [Primcodable w340002] [w064767] :
    ∃ G : w340002 × w340002 → w340002, Computable G ∧ ∀ x, x.1 ∈ ℚ⟮G x⟯ ∧ x.2 ∈ ℚ⟮G x⟯ := by
  have w688782 := w823596.w046291.w796212 w823596.w779189
  have h₁ := w536098 w688782 (g := fun x : (w340002 × w340002) × w340002 => (x.2, x.1.1)) (by fun_prop)
  have h₂ := w536098 w688782 (g := fun x : (w340002 × w340002) × w340002 => (x.2, x.1.2)) (by fun_prop)
  refine w196189 (r := fun (x : w340002 × w340002) (β : w340002) => x.1 ∈ ℚ⟮β⟯ ∧ x.2 ∈ ℚ⟮β⟯) (w912576 h₁ h₂) fun x => ?_
  have : FiniteDimensional ℚ ℚ⟮x.1, x.2⟯ := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨β, e⟩ := Field.exists_primitive_element ℚ ℚ⟮x.1, x.2⟯
  have := (lift_top ℚ _).symm.trans ((congrArg lift e.symm).trans (lift_adjoin_simple ℚ _ β))
  exact ⟨β, this.le (subset_adjoin ℚ _ (by simp)), this.le (subset_adjoin ℚ _ (by simp))⟩

theorem w070377 [Primcodable w340002] [w064767] : ∃ l : w340002 × w340002 → List w340002, Computable l ∧ ∀ α z,
    (∀ x ∈ l (α, z), w557413 0 x {v | v ∈ [1]}) ∧ ∃ (κ : Type) (_ : NumberField ℚ⟮α, z⟯)
      (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)), ∀ i, ((b i : ℚ⟮α, z⟯) : w340002) ∈ l (α, z) := by
  classical
  have field (α z : w340002) : NumberField ℚ⟮α, z⟯ := { to_finiteDimensional := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral }
  obtain ⟨G, hG, gen⟩ := w630208
  obtain ⟨S, hS, short⟩ := w823596.w046291.w604295
  obtain ⟨R, hR, list⟩ := w823596.w046291.w402655
  obtain ⟨H, hH, basis⟩ := w073023
  have int := w536098 w083426 (g := fun x : (w340002 × w340002) × w340002 => (0, x.2, [1])) (by fun_prop)
  have all : Computable fun x => R (H (S [G x]).2) := by fun_prop
  refine ⟨_, v753035 all (h := fun _ w => decide (w557413 0 w {v | v ∈ [1]})) int.decide,
    fun α z => ⟨fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2, ?_⟩⟩
  obtain ⟨κ, b, hb⟩ := basis ℚ⟮α, z⟯ _ _ (adjoin_le_iff.2 (Set.pair_subset (gen (α, z)).1 (gen (α, z)).2))
    (((short [G (α, z)]).2 _).1 ((short _).1 _ List.mem_cons_self))
  exact ⟨κ, field α z, b, fun i => List.mem_filter.2 ⟨(list _ _).2 (hb i).1, decide_eq_true (hb i).2⟩⟩

theorem w699719 [Primcodable w340002] (field : w196296) :
    ComputablePred fun x : w340002 × w340002 × w340002 => w655541 ℚ⟮x.1⟯ x.2.1 x.2.2 := by
  have : w064767 := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := w823596.w046291.w252069 w823596.w779189
  obtain ⟨l, hl, h⟩ := w070377
  have test : ComputablePred fun x : w340002 × w340002 × w340002 => ∀ t ∈ I ([x.1], x.2.2 :: l (x.1, x.2.2)),
      w497969 (x.2.2 :: l (x.1, x.2.2)) t x.2.2 = x.2.2 ∨ w500549 x.2.1 1
        {w | w ∈ (l (x.1, x.2.2)).map fun y => w497969 (x.2.2 :: l (x.1, x.2.2)) t y - y} := by
    refine w409585 ?_ (by fun_prop)
    exact w639121 (w432057 (by fun_prop) (by fun_prop)) (w536098 w626293
      (g := fun x : (w340002 × w340002 × w340002) × List w340002 => (x.1.2.1, 1, (l (x.1.1, x.1.2.2)).map fun y =>
        w497969 (x.1.2.2 :: l (x.1.1, x.1.2.2)) x.2 y - y)) (by fun_prop))
  refine test.of_eq fun ⟨α, δ, z⟩ => ?_
  obtain ⟨int, κ, _, b, mem⟩ := h α z
  rw [w684216 int b mem]
  dsimp only
  generalize l (α, z) = l
  have key (γ : RingAut w340002) : w497969 (z :: l) ((z :: l).map γ) z = γ z ∧
      (l.map fun x => w497969 (z :: l) ((z :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨w200499 γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [w200499 γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ hγ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, by simpa using hγ, rfl⟩)
  obtain ⟨γ, hγ, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ (hγ α List.mem_cons_self)

end w595962
