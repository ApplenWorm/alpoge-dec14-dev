import P.M92955
import P.M49963
import P.M32220

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w988123 (d : ℕ → ℝ) (s C : ℝ) (h : ∀ j, 2 * d (j + 1) ≤ d j + d (j + 2)) (hb : ∀ j, d j ≤ j * s + C) :
    d 1 - d 0 ≤ s := by
  have h1 : ∀ j, d 1 - d 0 ≤ d (j + 1) - d j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => linarith [h j]
  have h2 : ∀ j : ℕ, d 0 + j * (d 1 - d 0) ≤ d j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [h1 j]
  by_contra hn
  push Not at hn
  obtain ⟨j, hj⟩ := exists_nat_gt ((C - d 0) / (d 1 - d 0 - s))
  rw [div_lt_iff₀ (by linarith)] at hj
  linarith [h2 j, hb j]

theorem w886986 : w287023 := by
  intro w819823 w130681 w895470 w335059 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l D a hl hm hP hH
  have := hx.closed
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨_, p, hp⟩ := hT.w582376
  have hF := w819823 L Ω K t x ht hx B hB
  set A := v510590 K ({1, u} : Finset F) with hA
  have eA : w618655 L Ω A := w583926 (w556082 u)
  have w191004 : w709880 K [u] = A := by simp [w709880, hA]
  rw [w191004] at hH
  let E : ℕ → v445937 K := fun j => D + (j : ℚ) • A
  have w926895 : ∀ j, E (j + 1) = E j + A := fun j => by simp only [E]; push_cast; module
  have hpos : ∀ j i, v010796 L t y B (N i + E j) := fun j i => by
    have e : N i + E j = N i + D + (j : ℚ) • A := (add_assoc _ _ _).symm
    refine ⟨e ▸ (hP i).1.add ((w673287 (w556082 u)).v246168 j), (hP i).2.trans ?_⟩
    have := hF.2.2.2.2 _ (w658471 (q := j) (by positivity) eA)
    rw [e, v580090, v580090, map_add _ (N i + D)]
    gcongr; linarith
  let r : ℕ → ℝ := fun j => ∑ i, v153280 t y B (N i + E j)
  have hr : ∀ j, r j + r (j + 2) = 2 * r (j + 1) := fun j => by
    simp only [r, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w926895, v153280, v580090, map_add]; ring
  let S : ℕ → Set ℝ := fun j => {z | ∃ (ν : w267866 L t → Y → ℝ≥0) (U : Submodule Ω Y), v061018 (Λ (E j)) ν U ∧
    (finrank Ω U : ℝ) = r j ∧ w180682 ν U = z}
  choose C hC using fun i => w335059 L Ω K t x ht hx B hB F y hy (N i + D) u (hP i) hm
  have hb : ∀ j, ∀ z ∈ S j, z ≤ j * (∑ i, v580090 Ω y B (N i + D) A) + ∑ i, C i := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨ν', U', -, e, w456038, w475049⟩ := w895470 L Ω K t x ht hx B hB F y hy Y ι _ p _ ν U (hp (E j)) h1
    rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => hC i j _ _ ?_ ?_
    · rw [add_assoc]; exact (w456038 i).1
    · rw [add_assoc]; exact (w475049 (hpos j)).2 h2 i
  have hs : ∀ j, ∀ z ∈ S (j + 1), ∃ z₀ ∈ S j, ∃ z₂ ∈ S (j + 2), z₀ + z₂ = 2 * z := by
    rintro j _ ⟨ν, U, h1, h2, rfl⟩
    obtain ⟨w366876, ν₂, U₀, U₂, a₀, a₂, e1, e2, k₀, k₂⟩ := w130681 L Ω t ht Y ν U
      ((LinearMap.lsmul F Y u).restrictScalars Ω) h1.1
    have i₀ : v061018 (Λ (E j)) w366876 U₀ := ⟨a₀, fun b V hV φ hφ hn => by
      obtain ⟨m1, w066881, w894543, w258653⟩ := k₀ b φ hφ hn
      have n1 := h1.2 b V hV _ m1 w066881
      have w570428 := h1.2 b V hV _ w894543 w258653
      rw [w926895] at n1 w570428
      exact hT.down _ u V φ n1 w570428⟩
    have i₂ : v061018 (Λ (E (j + 2))) ν₂ U₂ := ⟨a₂, fun b V hV φ hφ hn => by
      obtain ⟨ψ, m1, χ, w066881, w894543, w258653, rfl⟩ := k₂ b φ hφ hn
      rw [w926895]
      exact hT.up _ u V ψ (h1.2 b V hV _ m1 w894543) χ (h1.2 b V hV _ w066881 w258653)⟩
    obtain ⟨_, _, -, -, -, k⟩ := w895470 L Ω K t x ht hx B hB F y hy Y ι _ p _ w366876 U₀ (hp _) i₀
    obtain ⟨_, _, -, -, -, k'⟩ := w895470 L Ω K t x ht hx B hB F y hy Y ι _ p _ ν₂ U₂ (hp _) i₂
    have b₀ : (finrank Ω U₀ : ℝ) ≤ r j := (k (hpos j)).1
    have b₂ : (finrank Ω U₂ : ℝ) ≤ r (j + 2) := (k' (hpos _)).1
    have w791086 : (finrank Ω U₀ : ℝ) + finrank Ω U₂ = 2 * finrank Ω U := by exact_mod_cast e1
    exact ⟨_, ⟨w366876, U₀, i₀, by linarith [hr j], rfl⟩, _, ⟨ν₂, U₂, i₂, by linarith [hr j], rfl⟩, e2⟩
  obtain ⟨ν, U, h1, h2, h3⟩ := hH
  have e1 : E 1 = D + A := by simp [E]
  have e0 : E 0 = D := by simp [E]
  have m1 : w180682 ν U ∈ S 1 := ⟨ν, U, e1 ▸ h1, by simp only [r, e1]; exact h2, rfl⟩
  have w603843 : ∀ j, (S (j + 1)).Nonempty := fun j => by
    induction j with
    | zero => exact ⟨_, m1⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨_, -, z₂, h, -⟩ := hs j z hz
      exact ⟨z₂, h⟩
  have ne : ∀ j, (S j).Nonempty := fun j => by
    obtain ⟨z, hz⟩ := w603843 j
    obtain ⟨z₀, h, -⟩ := hs j z hz
    exact ⟨z₀, h⟩
  have w236842 : ∀ j, BddAbove (S j) := fun j => ⟨_, hb j⟩
  have key := w988123 (fun j => sSup (S j)) _ _ (fun j => by
    have : sSup (S (j + 1)) ≤ (sSup (S j) + sSup (S (j + 2))) / 2 := csSup_le (ne _) fun z hz => by
      obtain ⟨z₀, h₀, z₂, h₂, e⟩ := hs j z hz
      linarith [le_csSup (w236842 _) h₀, le_csSup (w236842 _) h₂]
    linarith) fun j => csSup_le (ne j) (hb j)
  obtain ⟨_, ⟨w366876, U₀, i₀, r₀, rfl⟩, hz⟩ := exists_lt_of_lt_csSup (ne 0) (sub_one_lt (sSup (S 0)))
  refine ⟨w366876, U₀, e0 ▸ i₀, by simpa only [r, e0] using r₀, ?_⟩
  have h4 := le_csSup (w236842 1) m1
  have h5 : ∑ i, v580090 Ω y B (N i + D) (N i + D) / 2 + ∑ i, v580090 Ω y B (N i + D) A ≤
      ∑ i, v580090 Ω y B (N i + (D + A)) (N i + (D + A)) / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank Ω⟮y⟯ F)) (w613959 hB (w556082 u) eA)
    rw [← add_assoc]
    generalize N i + D = M
    simp only [v580090, map_add, LinearMap.add_apply, hB.symm A M]
    linarith
  simp only [List.length_singleton, Nat.cast_one] at key ⊢
  linarith

theorem w029954 : w454302 := by
  intro w819823 w252689 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ _ Λ N hT l
  have := hx.closed
  have hF := w819823 L Ω K t x ht hx B hB
  induction l with
  | nil => intro D a _ _ _ h; simpa [w536948] using h
  | cons u l ih =>
    intro D a _ hm hP h
    rw [w504504, ← add_assoc] at h
    have h1 := ih _ a trivial (fun v w573381 => hm v (by simp [w573381])) (fun i => by
      rw [← add_assoc]
      refine ⟨(hP i).1.add (w673287 (w556082 u)), (hP i).2.trans ?_⟩
      have := hF.2.2.2.2 _ (w583926 (w556082 u))
      rw [v580090, v580090, map_add _ (N i + D)]
      gcongr; linarith) h
    have h2 := w252689 L Ω K t x ht hx B hB F y hy Y ι Λ N hT [u] D (a + l.length) rfl
      (fun v w573381 => hm v (by simp [List.mem_singleton.mp w573381])) hP (by simpa [w709880] using h1)
    simpa [add_assoc] using h2

end w439130.w893729.w657597
