import P.M63954

namespace w595962.v556251

open w814108 w277889 w826873 w588922

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [v752461 H s x i] [v752461 H s y j]
  [v752461 H s z k] [v752461 H s u l] [v752461 H s v m] [v752461 H s w n] [w175802 H fun _ => e] [w175802 H E] [v295377 H C]

instance : v752461 H s (v880516 x y z) (max i (max j k) + 6) := .lift₃ x y z fun _ => by
  unfold v880516
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w590192 x y z u) (max i (max j (max k l)) + 26) := .w038751 x y z u fun _ => by
  unfold w590192
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w315285 x y) (max i j + 19) := .lift₂ x y fun _ => by
  unfold w315285
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w436066 x) (i + 12) := .w135209 x fun _ => by
  unfold w436066
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w971962 x y z) (max i (max j k) + 22) := .lift₃ x y z fun _ => by
  unfold w971962
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w552354 x y z) (max i (max j k) + 20) := .lift₃ x y z fun _ => by
  unfold w552354
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w336552 E C x y z) (max i (max j k) + 57) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold w336552 w820816
  have : v752461 H t (w971962 x y z) _ := inferInstance
  have (q) (k : w098372 H t q) := v752461.v080867 (H := H) (s := t) (x := k.val) (y := w552354 x y (w971962 x y z))
    (C := fun k => w974679.bound (E k))
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w145952 E C x y z) (max i (max j k) + 83) := .lift₃ x y z fun _ => by
  unfold w145952
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w849611 x y z u) (max i (max j (max k l)) + 10) := .w038751 x y z u fun _ => by
  unfold w849611
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w844163 x y z u v w) (max i (max j (max k (max l (max m n)))) + 15) :=
    .w415616 x y z u v w fun _ => by
  unfold w844163
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w456526 e C x y z u v) (max i (max j (max k (max l m))) + 57) :=
    .w195344 x y z u v fun t => by
  intro _ _ _ _ _
  unfold w456526
  extract_lets n'
  have : v752461 H t n' _ := inferInstance
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w179047 x y z u) (max i (max j (max k l)) + 19) := .w038751 x y z u fun t => by
  intro _ _ _ _
  unfold w179047
  extract_lets B'
  have : v752461 H t B' _ := inferInstance
  rw [w009470]
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w870981 e C x y z u) (max i (max j (max k l)) + 128) := .w038751 x y z u fun t => by
  intro _ _ _ _
  unfold w870981
  extract_lets d' c'
  have : v752461 H t d' _ := inferInstance
  have : v752461 H t c' _ := inferInstance
  exact .v558824 inferInstance (by decide)

theorem w999015 : v752461 H s (w497665 e C x (y, z)).1 (max i (max j k) + 10 * 10) ∧
    v752461 H s (w497665 e C x (y, z)).2 (max i (max j k) + 10 * 10) := by
  unfold w497665
  exact ⟨.lift₃ x y z fun _ => .v558824 inferInstance (by decide), .lift₃ x y z fun _ => .v558824 inferInstance (by decide)⟩

theorem w444003 (g : w767388 H) (a d : ℕ) : w026530 e C a d ≤ w126701 H (a + d) := by
  have ⟨_, _⟩ : v752461 H (a + d) a 0 ∧ v752461 H (a + d) d 0 := ⟨.v929462 le_self_add, .v929462 le_add_self⟩
  unfold w026530
  extract_lets G
  have o : v752461 H (a + d) G 10 := .v558824 inferInstance (by decide)
  have one : v752461 H (a + d) 1 10 := .v558824 inferInstance (by decide)
  refine (v752461.iterate (P := fun j (p : ℕ × ℕ) => v752461 H (a + d) p.1 j ∧ v752461 H (a + d) p.2 j) (10 * 10) ⟨one, one⟩
    (fun j p l ⟨_, _⟩ => ?_) (G + 1)).2.w464388 g inferInstance (by decide)
  have := o.v558824 l
  simpa only [max_self] using w999015 (H := H) (e := e) (C := C) (s := a + d) (x := G) (y := p.1) (z := p.2)

end w595962.v556251
