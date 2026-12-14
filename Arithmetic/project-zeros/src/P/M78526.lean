module

public import P.M74226

@[expose] public section

noncomputable section

namespace w357961.w080701.w910652

variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem w782537 {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : v954643 p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem w289225 (φ : w042895 p) {x : v954643 p} (hx : ∀ m, x (ι m) = 0) : w946462 ι φ x = 0 :=
  (congrArg φ
    (Finsupp.ext hx : Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) ι ι.injective x = 0)).trans
    (map_zero φ)

theorem w055446 (φ : w042895 p) {n : ℕ} (h : n ∉ Set.range ι) : w946462 ι φ (e p n) = 0 :=
  w289225 φ fun m => by simp [e, show n ≠ ι m from fun k => h ⟨m, k.symm⟩]

theorem w649239 (h : Disjoint (Set.range ι) (Set.range ι')) (φ : w042895 p) (v : v954643 p) :
    w946462 ι φ (w166090 ι' v) = 0 :=
  w289225 φ fun m => Finsupp.mapDomain_of_notMem_range _ _ (Set.disjoint_left.1 h ⟨m, rfl⟩)

theorem w577917 {v : v954643 p} (h : v ≠ 0) : w166090 ι v ≠ 0 := fun h0 =>
  h (Finsupp.mapDomain_injective ι.injective (h0.trans Finsupp.mapDomain_zero.symm))

theorem w333781 {g : w921064 p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n))
    (v : v954643 p) : g.1 (w166090 ι v) = w166090 ι v :=
  LinearMap.congr_fun (w782537 (f := g.1.toLinearMap ∘ₗ w166090 ι) (g := w166090 ι) fun n => by
    simp [w331788, h]) v

def v976404 (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : w921064 p →* w921064 p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (w166090 (t l) v) = w166090 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev w355524 (t : L → ℕ ↪ ℕ) : Prop :=
  Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem w859952 {t : L → ℕ ↪ ℕ} (ht : w355524 t) (s : Finset L) :
    ∃ δ : w921064 p →* w921064 p, v976404 t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun n _ => rfl⟩⟩
  | insert a s w994966 ih =>
    obtain ⟨δ, hδ⟩ := ih
    obtain ⟨ρ, hρ⟩ := w148487 (p := p) (t a)
    have w865852 : ∀ g v, (δ g).1 (w166090 (t a) v) = w166090 (t a) v := fun g =>
      w333781 fun k => (hδ g).2 _ fun l hl =>
        Set.disjoint_right.1 (ht (ne_of_mem_of_not_mem hl w994966)) ⟨k, rfl⟩
    have w598732 : ∀ g, ∀ l ∈ s, ∀ v, (ρ g).1 (w166090 (t l) v) = w166090 (t l) v := fun g l hl =>
      w333781 fun k => (hρ g).2 _ (Set.disjoint_left.1 (ht (ne_of_mem_of_not_mem hl w994966)) ⟨k, rfl⟩)
    have hcomm : ∀ g h, ρ h * δ g = δ g * ρ h := by
      intro g h
      refine Subtype.ext (LinearEquiv.toLinearMap_injective (w782537 fun n => ?_))
      change (ρ h).1 ((δ g).1 _) = (δ g).1 ((ρ h).1 _)
      by_cases hna : n ∈ Set.range (t a)
      · obtain ⟨m, rfl⟩ := hna
        rw [← w331788, w865852, (hρ h).1, w865852]
      · by_cases hns : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := hns
          rw [(hρ h).2 _ hna, ← w331788, (hδ g).1 l hl, w598732 h l hl]
        · push Not at hns
          rw [(hδ g).2 _ hns, (hρ h).2 _ hna, (hδ g).2 _ hns]
    refine ⟨{ toFun := fun g => ρ g * δ g, map_one' := by simp, map_mul' := fun g h => ?_ },
      fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · simp only [map_mul, mul_assoc, ← mul_assoc (ρ h), hcomm g h]
    · change (ρ g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [w865852, (hρ g).1]
      · rw [(hδ g).1 l hl, w598732 g l hl]
    · change (ρ g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl),
        (hρ g).2 n (hn a (Finset.mem_insert_self a s))]

theorem v976404.w246182 [Fintype L] {t : L → ℕ ↪ ℕ} (ht : w355524 t) {δ : w921064 p →* w921064 p}
    (h : v976404 t Finset.univ δ)
    (g : w921064 p) (l : L) (φ : w042895 p) : w246182 (δ g) (w946462 (t l) φ) = w946462 (t l) (w246182 g φ) := by
  refine w782537 fun n => ?_
  show w946462 (t l) φ ((δ g)⁻¹.1 (e p n)) = w946462 (t l) (w357961.w080701.w246182 g φ) (e p n)
  rw [← map_inv]
  by_cases hb : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := hb
    rw [← w331788, (h g⁻¹).1 l' (Finset.mem_univ l')]
    by_cases hl : l = l'
    · subst hl; rw [w442896, w442896]; rfl
    · rw [w649239 (ht hl), w649239 (ht hl)]
  · push Not at hb
    rw [(h g⁻¹).2 n fun l' _ => hb l']; simp [w055446 _ (hb l)]

end w357961.w080701.w910652
