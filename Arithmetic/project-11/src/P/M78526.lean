module

public import P.M74226

@[expose] public section

noncomputable section
namespace w357961.w080701.w910652
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem w782537 {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : v954643 p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem w055446 (φ : w042895 p) {n : ℕ} (h : n ∉ Set.range ι) : w946462 ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [w946462, LinearMap.comp_apply, this, map_zero]

theorem w649239 (h : Disjoint (Set.range ι) (Set.range ι')) (φ : w042895 p) (v : v954643 p) :
    w946462 ι φ (w166090 ι' v) = 0 :=
  LinearMap.congr_fun (f := w946462 ι φ ∘ₗ w166090 ι') (g := 0) (w782537 fun n => by
    rw [LinearMap.comp_apply, w331788]
    exact w055446 φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem w577917 {v : v954643 p} (h : v ≠ 0) : w166090 ι v ≠ 0 := fun e => h (w581928 ι (e.trans (map_zero _).symm))

theorem w333781 {g : w921064 p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : v954643 p) : g.1 (w166090 ι v) = w166090 ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ w166090 ι) (g := w166090 ι) (w782537 fun n => by simpa using h n) v

def v976404 (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : w921064 p →* w921064 p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (w166090 (t l) v) = w166090 (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev w355524 (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem w859952 {t : L → ℕ ↪ ℕ} (ht : w355524 t) (s : Finset L) : ∃ δ : w921064 p →* w921064 p, v976404 t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (w166090 (t a) v) = w166090 (t a) v := fun g => w333781 fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have w570199 : ∀ g, ∀ l ∈ s, ∀ v, (w121142 p (t a) g).1 (w166090 (t l) v) = w166090 (t l) v := fun g l hl => w333781 fun n =>
      w829897 _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (w121142 p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (w782537 fun n => by
        change (w121142 p (t a) g).1 ((δ h).1 _) = (δ h).1 ((w121142 p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← w331788, new, w364255, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← w331788, (hδ h).1 l hl, w570199 g l hl, w570199 g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, w829897 _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => w121142 p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (w121142 p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, w364255]
      · rw [(hδ g).1 l hl, w570199 g l hl]
    · change (w121142 p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), w829897 _ g (hn a (Finset.mem_insert_self a s))]

theorem v976404.w246182 [Fintype L] {t : L → ℕ ↪ ℕ} (ht : w355524 t) {δ : w921064 p →* w921064 p} (h : v976404 t Finset.univ δ)
    (g : w921064 p) (l : L) (φ : w042895 p) : w246182 (δ g) (w946462 (t l) φ) = w946462 (t l) (w246182 g φ) := w782537 fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change w946462 (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← w331788, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [w442896, w442896]; rfl
    · rw [w649239 (ht ne), w649239 (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, w055446 _ fun h' => h₁ ⟨l, h'⟩,
      w055446 _ fun h' => h₁ ⟨l, h'⟩]

end w357961.w080701.w910652
