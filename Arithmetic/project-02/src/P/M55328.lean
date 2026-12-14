import P.M36312

noncomputable section
namespace w439130.w906888.w080456
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev w451582 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def v530034 (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (w451582 j) 1

def w532678 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem w537144 (J : Finset (Fin (r * k))) (i : Fin r) :
    v530034 J i = (J.filter fun j => w451582 j = i).card := by
  simp [v530034, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem w611063 (J : Finset (Fin (r * k))) : (v530034 J).degree = J.card := by
  simp [v530034, map_sum]

theorem w468136 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (v530034 J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (w451582 j) := by
  rw [v530034, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem w511828 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    v530034 (w532678 (k := k) μ) = μ := by
  ext i
  rw [w537144]
  have : ((w532678 (k := k) μ).filter fun j => w451582 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [w532678, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

section w090445
variable {F : Type} [Field F]

def w231151 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * w733528 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def w128203 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (v530034 J) (c J)

theorem w102015 (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    w576920 s (monomial (v530034 J) a) =
      ∑ I ∈ J.powerset, monomial (v530034 I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (w451582 j)) := by
  rw [w576920, aeval_monomial, w468136]
  have w081924 : ∀ j : Fin (r * k),
      (C (s (w451582 j)) + X (w451582 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (w451582 j) + C (s (w451582 j)) := fun _ => add_comm _ _
  simp only [w081924]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (w451582 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (v530034 I) 1 := by
    rw [v530034, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem w437918 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    w576920 s (w128203 c) = ∑ I, monomial (v530034 I) (w231151 s c I) := by
  have h1 : w576920 s (w128203 c) = ∑ J, w576920 s (monomial (v530034 J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [w102015, w231151, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have w462571 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [w462571, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold w733528
  split_ifs
  · rfl
  · simp

theorem w335946 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    v080867 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (w128203 c) := by
  rw [v080867, w128203, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, w468136, w733528, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

end w090445

end w439130.w906888.w080456
