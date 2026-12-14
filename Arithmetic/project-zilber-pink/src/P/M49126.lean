module
public import P.M71284
public import P.M81457
public import P.M63963

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 v767560 w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {w700772 : Type} [Fintype w700772]

def w618067 (cls : w700772 → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → w700772) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
def w504988 (cls : w700772 → OnePoint K) (w501155 : w700772 → w559729 M) {k : ℕ} (x : Fin k → w700772) : w250134 p M :=
  v090231 p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then w501155 (x h.choose) else 0

variable {p}

open Classical in
theorem w085861 [Nonempty w700772] (cls : w700772 → OnePoint K) (w501155 : w700772 → w559729 M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → w250134 p M → ℝ) {ℓ w336998 ε : ℝ} (w833458 : ∀ θ, w225675 (w501155 θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ w336998 * dist w w') (w534591 : 0 ≤ w336998) (hε : 0 ≤ ε)
    (hyp : ∀ w : w250134 p M, w225675 w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then w628217.v748064 (cls θ) (w501155 θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → w700772, if w618067 cls A x then w225675 (w504988 p cls w501155 x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → w700772, if w618067 cls A x then
          (∑ j, Ψ (cls (x j)) (w504988 p cls w501155 x)) - (w504988 p cls w501155 x).v201174 else 0) +
        k * (ε + ℓ ^ 2 + ℓ * w336998) := by
  classical
  have hℓ : 0 ≤ ℓ := (w603083 _).trans (w833458 (Classical.arbitrary w700772))
  have hc0 : 0 ≤ ℓ ^ 2 + ℓ * w336998 := by positivity
  set T : Fin k → (Fin k → w700772) → ℝ := fun j x =>
    w628217.v748064 (cls (x j)) (w501155 (x j)) (w504988 p cls w501155 x) - Ψ (cls (x j)) (w504988 p cls w501155 x) with hT
  have w167635 : ∀ x : Fin k → w700772, (if w618067 cls A x then w225675 (w504988 p cls w501155 x) ^ 2 else 0) =
      (if w618067 cls A x then (∑ j, Ψ (cls (x j)) (w504988 p cls w501155 x)) - (w504988 p cls w501155 x).v201174
        else 0) + ∑ j, (if w618067 cls A x then T j x else 0) := by
    intro x
    by_cases hg : w618067 cls A x
    · simp only [if_pos hg]
      have w641150 : w504988 p cls w501155 x = w585096 p cls w501155 x := by
        unfold w504988 w585096
        congr
        funext v
        unfold w207014
        congr
      have H : w628217.w421156 (Finset.univ.image (cls ∘ x)) (w207014 cls w501155 x) (w585096 p cls w501155 x) :=
        w518792 p (Finset.univ.image (cls ∘ x)) (w207014 cls w501155 x)
      rw [← w641150] at H
      have hs : ∑ v ∈ Finset.univ.image (cls ∘ x), w628217.v748064 v (w207014 cls w501155 x v) (w504988 p cls w501155 x) =
          ∑ i, w628217.v748064 (cls (x i)) (w501155 (x i)) (w504988 p cls w501155 x) :=
        w192950 w501155 hg.1 (fun v z => w628217.v748064 v z (w504988 p cls w501155 x))
      have e1 : w225675 (w504988 p cls w501155 x) ^ 2 =
          (∑ i, w628217.v748064 (cls (x i)) (w501155 (x i)) (w504988 p cls w501155 x)) - (w504988 p cls w501155 x).v201174 := by
        rw [← H.eq]
        unfold w628217.w943908
        rw [hs]
      rw [e1]
      simp only [hT]
      rw [Finset.sum_sub_distrib]
      ring
    · simp [if_neg hg]
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → w700772, if w618067 cls A x then T j x else 0) ≤
      ε + (ℓ ^ 2 + ℓ * w336998) := by
    intro j
    rw [← w694708 j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans
      (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
    set y : {i // i ≠ j} → w700772 := fun i => x i with hy
    set w := w585096 p cls w501155 y with hw
    set w366161 : Prop := Function.Injective (cls ∘ y) ∧ ∀ i, cls (y i) ∈ A with w121071
    set A' : Set (OnePoint K) := if w366161 then A \ Set.range (cls ∘ y) else ∅ with hA'
    have w292845 : A' ⊆ A := by
      simp only [hA']
      split_ifs
      · exact Set.diff_subset
      · exact Set.empty_subset _
    have w220781 : ∀ θ, (fun i : {i // i ≠ j} => Function.update x j θ i) = y :=
      fun θ => funext fun i => Function.update_of_ne i.2 _ _
    have w926297 : ∀ θ, w618067 cls A (Function.update x j θ) ↔ cls θ ∈ A' := by
      intro θ
      constructor
      · rintro ⟨hinj, w660186⟩
        have hG : w366161 := by
          refine ⟨fun a b hab => Subtype.ext (@hinj a b ?_), fun i => ?_⟩
          · simpa [hy, Function.comp, Function.update_of_ne a.2, Function.update_of_ne b.2] using hab
          · simpa [hy, Function.update_of_ne i.2] using w660186 i
        simp only [hA', if_pos hG]
        refine ⟨by simpa using w660186 j, ?_⟩
        rintro ⟨i, hi⟩
        apply i.2
        apply hinj
        simpa [hy, Function.comp, Function.update_of_ne i.2] using hi
      · intro hθ
        by_cases hG : w366161
        · simp only [hA', if_pos hG] at hθ
          obtain ⟨w211035, w602897⟩ := hθ
          obtain ⟨hinj, w660186⟩ := hG
          refine ⟨fun a b hab => ?_, fun i => ?_⟩
          · by_cases ha : a = j <;> by_cases hb : b = j
            · rw [ha, hb]
            · exfalso
              apply w602897
              refine ⟨⟨b, hb⟩, ?_⟩
              subst ha
              simpa [hy, Function.comp, Function.update_of_ne hb] using hab.symm
            · exfalso
              apply w602897
              refine ⟨⟨a, ha⟩, ?_⟩
              subst hb
              simpa [hy, Function.comp, Function.update_of_ne ha] using hab
            · have := @hinj ⟨a, ha⟩ ⟨b, hb⟩
                (by simpa [hy, Function.comp, Function.update_of_ne ha, Function.update_of_ne hb] using hab)
              exact congrArg Subtype.val this
          · by_cases hi : i = j
            · subst hi
              simpa using w211035
            · simpa [hy, Function.update_of_ne hi] using w660186 ⟨i, hi⟩
        · simp only [hA', if_neg hG] at hθ
          exact hθ.elim
    have hwn : w225675 w ≤ k * ℓ := by
      refine (w006789 cls y hℓ w833458).trans (mul_le_mul_of_nonneg_right ?_ hℓ)
      exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin k))
    have w153396 : ∀ θ, (if w618067 cls A (Function.update x j θ) then T j (Function.update x j θ) else 0) ≤
        (if cls θ ∈ A' then w628217.v748064 (cls θ) (w501155 θ) w - Ψ (cls θ) w else 0) +
          (if cls θ ∈ A' then ℓ ^ 2 + ℓ * w336998 else 0) := by
      intro θ
      by_cases hg : w618067 cls A (Function.update x j θ)
      · have hθ : cls θ ∈ A' := (w926297 θ).1 hg
        rw [if_pos hg, if_pos hθ, if_pos hθ]
        have hxj : Function.update x j θ j = θ := by simp
        have hd : dist (w504988 p cls w501155 (Function.update x j θ)) w ≤ w225675 (w501155 θ) := by
          have h1 := w790926 (p := p) w501155 hg.1 j
          rw [w220781 θ, hxj] at h1
          have w641150 : w504988 p cls w501155 (Function.update x j θ) = w585096 p cls w501155 (Function.update x j θ) := by
            unfold w504988 w585096
            congr
            funext v
            unfold w207014
            congr
          rw [w641150]
          exact h1
        have hd' : dist (w504988 p cls w501155 (Function.update x j θ)) w ≤ ℓ := hd.trans (w833458 θ)
        simp only [hT, hxj]
        have c1 := w628217.w168996 (w504988 p cls w501155 (Function.update x j θ)) w (cls θ) (w501155 θ)
        have c2 := hΨ (cls θ) w (w504988 p cls w501155 (Function.update x j θ))
        rw [dist_comm] at c2
        have m1 : w225675 (w501155 θ) * dist (w504988 p cls w501155 (Function.update x j θ)) w ≤ ℓ * ℓ :=
          mul_le_mul (w833458 θ) hd' dist_nonneg hℓ
        have w066881 : w336998 * dist (w504988 p cls w501155 (Function.update x j θ)) w ≤ w336998 * ℓ :=
          mul_le_mul_of_nonneg_left hd' w534591
        have w694113 : ℓ ^ 2 + ℓ * w336998 = ℓ * ℓ + w336998 * ℓ := by ring
        rw [w694113]
        linarith
      · have hθ : cls θ ∉ A' := fun h => hg ((w926297 θ).2 h)
        rw [if_neg hg, if_neg hθ, if_neg hθ, add_zero]
    calc (𝔼 θ, if w618067 cls A (Function.update x j θ) then T j (Function.update x j θ) else 0)
        ≤ 𝔼 θ, ((if cls θ ∈ A' then w628217.v748064 (cls θ) (w501155 θ) w - Ψ (cls θ) w else 0) +
            (if cls θ ∈ A' then ℓ ^ 2 + ℓ * w336998 else 0)) := Finset.expect_le_expect fun θ _ => w153396 θ
      _ = (𝔼 θ, if cls θ ∈ A' then w628217.v748064 (cls θ) (w501155 θ) w - Ψ (cls θ) w else 0) +
            𝔼 θ, (if cls θ ∈ A' then ℓ ^ 2 + ℓ * w336998 else 0) := Finset.expect_add_distrib _ _ _
      _ ≤ ε + (ℓ ^ 2 + ℓ * w336998) := by
          gcongr
          · exact hyp w hwn A' w292845
          · refine (Finset.expect_le_expect fun θ _ => ?_).trans
              (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
            split_ifs
            · exact le_rfl
            · exact hc0
  calc (𝔼 x : Fin k → w700772, if w618067 cls A x then w225675 (w504988 p cls w501155 x) ^ 2 else 0)
      = 𝔼 x : Fin k → w700772, ((if w618067 cls A x then (∑ j, Ψ (cls (x j)) (w504988 p cls w501155 x)) -
          (w504988 p cls w501155 x).v201174 else 0) + ∑ j, (if w618067 cls A x then T j x else 0)) :=
        Finset.expect_congr rfl fun x _ => w167635 x
    _ = (𝔼 x : Fin k → w700772, if w618067 cls A x then (∑ j, Ψ (cls (x j)) (w504988 p cls w501155 x)) -
          (w504988 p cls w501155 x).v201174 else 0) + ∑ j, 𝔼 x : Fin k → w700772, (if w618067 cls A x then T j x else 0) := by
        rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    _ ≤ (𝔼 x : Fin k → w700772, if w618067 cls A x then (∑ j, Ψ (cls (x j)) (w504988 p cls w501155 x)) -
          (w504988 p cls w501155 x).v201174 else 0) + ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * w336998)) := by
        gcongr with j
        exact hj j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end w883580
