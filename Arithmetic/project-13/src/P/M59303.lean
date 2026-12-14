module
public import P.M00706
import P.M76041

@[expose] public section
noncomputable section
namespace w357961.w560388
open w080701
variable {p m : ℕ} [Fact p.Prime] {N N₀ : w943200 p m}

private theorem w684164 (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (w617383 p m)).Finite := w738029.1 hN
  refine w901268.w566990 (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem w707779 (d : ℕ) : low p m d = v930599 (1 : w234091 p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, w901268.gen (1 : w234091 p m) (fun _ => m + 1) l = v663444 l := fun l => by
    rw [w901268.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (w901268.w523857.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (w901268.w809505 1 _ ⟨l, hl⟩)

theorem w859952 {d : ℕ} (h : N ≤ low p m d) : ∃ (g : w234091 p m) (j : Fin d → ℕ),
    w666990.w231743 g d ∧ w666990.w231743 g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = v930599 g j := by
  have chain := w684164 (w458535 d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, w703576.w008213 d, w703576.w435398 (w703576.w008213 d), fun _ => le_rfl, w707779 d⟩
  | head w511153 _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := w901268.w005695 hj w511153
    refine ⟨g * g', _, w703576.w051850 hg hg', w703576.w435398 (w703576.w051850 hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem w480725.w528022 (h : w480725 N) : ∃ g, v265048 g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := w049001.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := w859952 hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := w859952 (N := N ⊓ low p m d) inf_le_right
    have w118672 : w278090 g d = w278090 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [w118672, ← eq]; exact w024065 hd)⟩

theorem w617117 (hN : N.FG) (le : N₀ ≤ N) {P : w943200 p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : w234091 p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ v930599 g j →
      P (v930599 g j) → P (v930599 g (Function.update j l (j l + 1)))) : P N := by
  have chain := w684164 hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain w511153 ih =>
    have below := ih (w938530 hN w511153.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := w049001.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := w859952 hd
    obtain ⟨g', l, -, pos, w118672, rfl⟩ := w901268.w005695 hj w511153
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← w118672] at up

end w357961.w560388
