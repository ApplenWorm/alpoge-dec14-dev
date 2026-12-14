module

public import P.M03774

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w190916
open w930260

section w088085
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ} {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem w844210 {x : ∀ l, X i l} (h0 : ∀ j l, j ≠ i → z ⟨j, l⟩ = none) (h : ∀ l, z ⟨i, l⟩ = some (x l)) :
    w088085 i T z = T x := by
  rw [w088085, ite_eq_left h0, sum_eq_single x (fun x' _ hx' => ite_eq_right fun h' => hx' ?_) (by simp),
    ite_eq_left h]
  exact funext fun l => Option.some_injective _ ((h' l).symm.trans (h l))

theorem w644858 (h : w088085 i T z ≠ 0) (p : Σ i, L i) : z p ≠ none ↔ i = p.1 := by
  classical
  obtain ⟨h0, h1⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨j, l⟩ := p
  refine ⟨fun hz => by_contra fun hj => hz (h0 j l (Ne.symm hj)), ?_⟩
  rintro rfl
  rw [(ite_ne_right_iff.1 hx).1 l]
  exact Option.some_ne_none _
end w088085

section compress
variable {A : Type} {n k : ℕ}

def v005280 (P : Finset (Fin n)) (h : #P = k) (η : Fin n → Option A) (ξ : Fin k → A) : Prop :=
  (∀ i ∉ P, η i = none) ∧ ∀ j, η (P.orderEmbOfFin h j) = some (ξ j)

variable {P : Finset (Fin n)} {h : #P = k} {η η' : Fin n → Option A} {ξ w005195 : Fin k → A}

theorem w863017 (h : #P = k) {i : Fin n} (hi : i ∈ P) : ∃ j, P.orderEmbOfFin h j = i :=
  (P.range_orderEmbOfFin h).ge hi

theorem v005280.v956345 (hc : v005280 P h η ξ) (i : Fin n) : η i ≠ none ↔ i ∈ P := by
  refine ⟨fun hi => by_contra fun hP => hi (hc.1 i hP), fun hi => ?_⟩
  obtain ⟨j, rfl⟩ := w863017 h hi
  rw [hc.2]
  exact Option.some_ne_none _

theorem v005280.v813901 (hc : v005280 P h η ξ) (hc' : v005280 P h η' ξ) : η = η' := by
  funext i
  by_cases hi : i ∈ P
  · obtain ⟨j, rfl⟩ := w863017 h hi
    rw [hc.2, hc'.2]
  · rw [hc.1 i hi, hc'.1 i hi]

theorem v005280.v291865 (hc : v005280 P h η ξ) (hc' : v005280 P h η w005195) : ξ = w005195 :=
  funext fun j => Option.some_injective _ ((hc.2 j).symm.trans (hc'.2 j))

theorem w962053 (h : #P = k) (ξ : Fin k → A) : ∃ η, v005280 P h η ξ :=
  ⟨Function.extend (P.orderEmbOfFin h) (fun j => some (ξ j)) fun _ => none,
    fun _ hi => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ P.orderEmbOfFin_mem h j),
    (P.orderEmbOfFin h).injective.extend_apply _ _⟩

theorem w446489 (h : #P = k) (hη : ∀ i, η i ≠ none ↔ i ∈ P) : ∃ ξ, v005280 P h η ξ := by
  choose ξ hξ using fun j => Option.ne_none_iff_exists'.1 ((hη _).2 (P.orderEmbOfFin_mem h j))
  exact ⟨ξ, fun i hi => not_not.1 fun h' => hi ((hη i).1 h'), hξ⟩

@[to_additive] theorem prod_orderEmb {R : Type} [CommMonoid R] (h : #P = k) (g : Fin n → R) :
    ∏ i ∈ P, g i = ∏ j, g (P.orderEmbOfFin h j) := by
  conv_lhs => rw [← P.map_orderEmbOfFin_univ h]
  exact prod_map ..

theorem v005280.v017624 (hc : v005280 P h η ξ) (w : A → ℝ) : ∑ i, (η i).elim 0 w = ∑ j, w (ξ j) := by
  rw [← sum_subset (subset_univ P) fun i _ hi => by rw [hc.1 i hi, Option.elim_none], sum_orderEmb h]
  exact sum_congr rfl fun j _ => by rw [hc.2, Option.elim_some]
end compress

variable {M : Type} [Fintype M] {n : ℕ} (Y : M → w930260)

open Classical in
def v892529 (ω : Fin n → M) (m : M) : Finset (Fin n) := {i | ω i = m}

omit [Fintype M] in
theorem w168149 {ω : Fin n → M} {m : M} {i : Fin n} : i ∈ v892529 ω m ↔ ω i = m := by simp [v892529]

variable {ω : Fin n → M} {k : M → ℕ} (h : ∀ m, #(v892529 ω m) = k m)
  {η : ∀ p : Σ m, (Y m).V, Fin n → Option ((Y p.1).X p.2)} {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, v005280 (v892529 ω p.1) (h p.1) (η p) (ξ p))
include hc

theorem w083809 : ∏ i, w088085 (X := fun m => (Y m).X) (ω i) (Y (ω i)).T (fun p => η p i) =
    (v361912 fun m => pow (Y m) (k m)).T ξ := by
  classical
  rw [← prod_fiberwise univ ω]
  refine prod_congr rfl fun m _ => ?_
  refine (prod_orderEmb (h m) _).trans (prod_congr rfl fun j _ => ?_)
  have hj : ω ((v892529 ω m).orderEmbOfFin (h m) j) = m := w168149.1 (orderEmbOfFin_mem ..)
  rw [hj]
  exact w844210 (fun m' l hm' => (hc ⟨m', l⟩).1 _ fun hi => hm' ((w168149.1 hi).symm.trans hj))
    fun l => (hc ⟨m, l⟩).2 j

theorem w520243 : ∑ i, ((Y (ω i)).w579066 + ∑ p : Σ m, (Y m).V, (η p i).elim 0 ((Y p.1).wt p.2)) =
    (v361912 fun m => pow (Y m) (k m)).v764731 ξ := by
  rw [sum_add_distrib, sum_comm, w508539 (fun m => m) ω fun m => (Y m).w579066, add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun p _ => (hc p).v017624 _)
    (sum_congr rfl fun m _ => (mul_comm ..).trans (congrArg (fun r : ℕ => r * (Y m).w579066) (h m)))

end w357961.v174784.w190916
