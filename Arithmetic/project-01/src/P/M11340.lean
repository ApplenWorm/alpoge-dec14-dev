import P.M02267

namespace w823596.w046291

open w686899 Polynomial
open w454763

variable [Primcodable w340002]

theorem w402655 [w064767] :
    ∃ R : ℕ → List w340002, Computable R ∧ ∀ b z, z ∈ R b ↔ z ∈ w199237 b := by
  classical
  obtain ⟨R, h1, h2⟩ := w469537
  have hq : Computable fun f : List ℤ => decide (∃ a ∈ f, a ≠ 0) :=
    (w288997 (r := fun _ (a : ℤ) => a ≠ 0) (w432057 (by fun_prop) (by fun_prop)).not (by fun_prop)).decide
  refine ⟨fun b => ((w592268 (w682678.w399788 b) (b + 1)).filter fun f => decide (∃ a ∈ f, a ≠ 0)).flatMap
    fun f => R (f.map fun a : ℤ => (a : w340002)),
    v622743 (v753035 (by fun_prop) (hq.comp Computable.snd)) (by fun_prop), fun b z => ?_⟩
  rw [w728140]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun ⟨a, ha, h0⟩ => ?_
  exact h2 _ ⟨a, List.mem_map.2 ⟨a, ha, rfl⟩, by simpa using h0⟩ z

theorem w604295 [w064767] : ∃ S : List w340002 → List w340002 × ℕ, Computable S ∧ ∀ xs,
    (∀ z ∈ xs, z ∈ (S xs).1) ∧ ∀ z, z ∈ (S xs).1 ↔ z ∈ w199237 (S xs).2 := by
  obtain ⟨R, h1, h2⟩ := w402655
  obtain ⟨b, w456038, w475049⟩ := w196189 (r := fun (xs : List w340002) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (by w462320) fun xs => by simpa [h2] using w938724 xs
  exact ⟨fun xs => (R (b xs), b xs), by fun_prop, fun xs => ⟨w475049 xs, h2 _⟩⟩

theorem w197702 (hc : w012093) {A : Type} [Primcodable A] {l l' : A → List w340002} (hl : Computable l)
    (hl' : Computable l') : ComputablePred fun a => ∃ g : RingAut w340002, (l a).map g = l' a :=
  w536098 hc (hl.pair hl')

theorem w252069 [w064767] (hc : w012093) :
    ∃ I : List w340002 × List w340002 → List (List w340002), Computable I ∧ ∀ fixed xs w660904,
      w660904 ∈ I (fixed, xs) ↔ ∃ g : RingAut w340002, (∀ z ∈ fixed, g z = z) ∧ xs.map g = w660904 := by
  classical
  obtain ⟨R, h1, h2⟩ := w402655
  obtain ⟨b, w456038, w475049⟩ := w196189 (r := fun (xs : List w340002) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (w409585 (r := fun (y : List w340002 × ℕ) z => z ∈ R y.2) (w132371 (by fun_prop) (by fun_prop))
      (by fun_prop)) fun xs => by simpa [h2] using w938724 xs
  refine ⟨fun x => (w592268 (R (b x.2)) x.2.length).filter fun w660904 =>
      decide (∃ g : RingAut w340002, (x.1 ++ x.2).map g = x.1 ++ w660904),
    v753035 (by fun_prop) (w536098 hc
      (g := fun y : (List w340002 × List w340002) × List w340002 => (y.1.1 ++ y.1.2, y.1.1 ++ y.2))
      (by fun_prop)).decide, fun fixed xs w660904 => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq, w934436, w922530]
  refine and_iff_right_of_imp ?_
  rintro ⟨g, -, rfl⟩
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact (h2 _ _).2 (w645472 g ((h2 _ _).1 (w475049 xs z hz)))

theorem w796212 [w064767] (hc : w012093) :
    ComputablePred fun x : w340002 × w340002 => x.2 ∈ gen x.1 := by
  obtain ⟨I, h1, h2⟩ := w252069 hc
  refine (w409585 (r := fun (x : w340002 × w340002) w660904 => w660904 = [x.2]) (w432057 (by fun_prop) (by fun_prop))
    (l := fun x => I ([x.1], [x.2])) (by fun_prop)).of_eq fun x => ?_
  simp only [w516886, h2]
  constructor
  · intro h g hg
    simpa using h _ ⟨g, by simpa using hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    simpa using h g (by simpa using hg)

theorem w058363 [w064767] (hc : w012093) :
    ∃ I : w340002 × List w340002 → List (List w340002), Computable I ∧ ∀ α xs w660904,
      w660904 ∈ I (α, xs) ↔ ∃ g : v419327 (gen α), xs.map g.1 = w660904 := by
  obtain ⟨I, h1, h2⟩ := w252069 hc
  refine ⟨fun x => I ([x.1], x.2), by fun_prop, fun α xs w660904 => (h2 _ _ _).trans ?_⟩
  exact ⟨fun ⟨g, a, b⟩ => ⟨⟨g, w712455.2 (a α (by simp))⟩, b⟩,
    fun ⟨g, b⟩ => ⟨g.1, by simpa using w712455.1 g.2, b⟩⟩

end w823596.w046291
