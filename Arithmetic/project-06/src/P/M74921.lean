module
public import P.M04412
public import P.M20419

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open MvPolynomial w439130.V.v756704
open w439130.w966260.Core (v827334)
open w439130.w966260.w738162 (w875186)

namespace w206877

theorem w319761 {σ : Type} (W : Polynomial (MvPolynomial σ ℤ)) (hW : W.Monic) (D : ℕ)
    (hD : ∀ k, (W.coeff k).totalDegree ≤ D) : ∀ (n E : ℕ) (q : Polynomial (MvPolynomial σ ℤ)), q.natDegree ≤ n →
      (∀ k, (q.coeff k).totalDegree ≤ E) → ∃ t r : Polynomial (MvPolynomial σ ℤ), q = W * t + r ∧
        r.natDegree ≤ W.natDegree ∧ ∀ k, (r.coeff k).totalDegree ≤ E + D * n := by
  intro n
  induction n with
  | zero =>
    intro E q hq hE
    exact ⟨0, q, by ring, by omega, fun k => by simpa using hE k⟩
  | succ n ih =>
    intro E q hq hE
    by_cases hm : n + 1 ≤ W.natDegree
    · exact ⟨0, q, by ring, by omega, fun k => (hE k).trans (Nat.le_add_right _ _)⟩
    set j := n + 1 - W.natDegree
    set q' := q - Polynomial.C (q.coeff (n + 1)) * (Polynomial.X ^ j * W) with hq'
    have hc : ∀ k, q'.coeff k = q.coeff k - q.coeff (n + 1) * (if j ≤ k then W.coeff (k - j) else 0) := by
      intro k
      rw [hq', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have w795580 : q'.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hc N]
      simp only [show j ≤ N by omega, ↓reduceIte]
      rcases Nat.lt_or_ge (n + 1) N with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < N),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < N - j)]
        ring
      · have hN' : N = n + 1 := by omega
        subst hN'
        rw [show n + 1 - j = W.natDegree by omega, hW.coeff_natDegree]
        ring
    have w745764 : ∀ k, (q'.coeff k).totalDegree ≤ E + D := by
      intro k
      rw [hc k]
      refine (totalDegree_sub _ _).trans (max_le ((hE k).trans (Nat.le_add_right _ _)) ?_)
      refine (totalDegree_mul _ _).trans (Nat.add_le_add (hE _) ?_)
      split_ifs
      · exact hD _
      · simp
    obtain ⟨t, r, hqr, hr, hrk⟩ := ih (E + D) q' w795580 w745764
    refine ⟨t + Polynomial.C (q.coeff (n + 1)) * Polynomial.X ^ j, r, ?_, hr, fun k => ?_⟩
    · linear_combination hqr - hq'
    · calc (r.coeff k).totalDegree ≤ E + D + D * n := hrk k
        _ = E + D * (n + 1) := by ring

def w565234 (g : ℕ) : ℕ := g + g * (2 * g) + 1

section Frame
open w482132
variable {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)
  (𝓜 : v827334 γ s Φ B) {g : ℕ} (hg : w674945 g 𝓜) {I : Ideal (MvPolynomial γ ℤ)} (w644785 : w072041 𝓜 I)
  (hc : w094771 I c)
include hg w644785 hc

theorem v513519 (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ w565234 g) ∧
      aeval (fun i => w482132.gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * w482132.gen c 𝓜 x * v384309 c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => w482132.gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * v384309 c 𝓜 ^ (b : ℕ) := by
  obtain ⟨-, -, ⟨w040182, w292249⟩, w298783, -⟩ := hg
  have hq : (𝓜.el x * Polynomial.X ^ (a : ℕ)).natDegree ≤ 2 * g := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (w298783 x).1
    have h2 : (Polynomial.X ^ (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)).natDegree ≤ g :=
      (Polynomial.natDegree_X_pow_le _).trans (by omega)
    omega
  have hE : ∀ k, ((𝓜.el x * Polynomial.X ^ (a : ℕ)).coeff k).totalDegree ≤ g := by
    intro k
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((w298783 x).2 _).1
    · simp
  obtain ⟨t, r, hqr, hr, hrk⟩ := w319761 𝓜.W 𝓜.monic.1 g (fun k => (w292249 k).1) (2 * g) g _ hq hE
  refine ⟨fun b => w666359 c (r.coeff b), fun b => (w350139 c _).trans ?_, ?_⟩
  · exact (hrk b).trans (by unfold w565234; omega)
  · simp only [den, w724682 c 𝓜 w644785 hc]
    have h1 : (𝓜.el x).eval₂ (v377247 c 𝓜) (v384309 c 𝓜) * v384309 c 𝓜 ^ (a : ℕ) =
        (𝓜.el x * Polynomial.X ^ (a : ℕ)).eval₂ (v377247 c 𝓜) (v384309 c 𝓜) := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [w448723, h1, hqr, Polynomial.eval₂_add, Polynomial.eval₂_mul, w351569, zero_mul, zero_add,
      Polynomial.eval₂_eq_sum_range' (v377247 c 𝓜) (Nat.lt_succ_of_le hr), Finset.sum_range]

def w542192 : w875186 Λ (v209447 c 𝓜) s (w565234 g) 𝓜.W.natDegree Φ B :=
  { w482132.w542192 c 𝓜 w644785 hc with
    deg := fun β => by
      have h1 := w350139 c (𝓜.P β)
      have h2 := hg.2.2.2.2 β
      have h3 := h2.1
      show (w666359 c (𝓜.P β)).totalDegree < w565234 g
      unfold w565234
      omega
    w657911 := by
      refine ⟨(w482132.w542192 c 𝓜 w644785 hc).w657911.1, ?_⟩
      have h1 := w350139 c 𝓜.dl
      have h2 := hg.2.1.1
      show (w666359 c 𝓜.dl).totalDegree ≤ w565234 g
      unfold w565234
      omega
    table := v513519 c 𝓜 hg w644785 hc }

theorem v135744 : w517946 𝓜 c (w542192 c 𝓜 hg w644785 hc) :=
  w482132.v135744 c 𝓜 w644785 hc

end Frame

theorem w591424 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : w565234 g + g ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold w565234
  rcases Nat.eq_zero_or_pos g with h | h
  · subst h; norm_num
  · have h3 : (g + 2) ^ 3 = (g + 2) * (g + 2) * (g + 2) := by ring
    calc g + g * (2 * g) + 1 + g ≤ (g + 2) ^ 3 := by rw [h3]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  have w759487 : id ≤ G := fun x =>
    ((by omega : x ≤ x + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.1.2 x)
  rw [show 99 = 98 + 1 from rfl, Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le w759487 98 (G b)

end w206877

open w206877 in
theorem w998232 : w206877 := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 g hg
  refine ⟨w565234 g, 𝓜.W.natDegree, ?_, fun I w644785 Λ _ c hc => ?_⟩
  · have h1 := w591424 hG.1 g
    have h2 := w499395 hG g
    have h3 := hg.2.2.1.1
    omega
  · exact ⟨w482132.v209447 c 𝓜, inferInstance, inferInstance, w542192 c 𝓜 hg w644785 hc, v135744 c 𝓜 hg w644785 hc⟩

end w439130.V.w618655.v477383
