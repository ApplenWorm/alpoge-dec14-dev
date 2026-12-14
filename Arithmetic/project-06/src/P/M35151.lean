module
public import P.M78551
public import P.M83815

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem w127545 {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hfg : ∀ τ, f τ = g τ) (h : w166815 p A f φ) : w166815 p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem w183763 (p : ℕ) : w166815 p 0 (fun _ => 1) 1 := fun τ => by
  convert hasSum_single (f := fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) *
    Function.Periodic.qParam p τ ^ n) 0 (fun n hn => by simp [PowerSeries.coeff_one, hn]) using 1
  simp

private theorem w120505 {p : ℕ} (hp : 0 < p) {ι : Type*} (t : Finset ι) (A : ι → ℕ)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, w166815 p (A i) (f i) (φ i)) :
    w166815 p (∑ i ∈ t, A i) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w183763 p
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine w127545 (fun τ => ?_) ((h a (Finset.mem_insert_self _ _)).mul hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simp [Finset.prod_insert ha]

private theorem v467320 {R : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map R.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ R := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    simp [PowerSeries.coeff_map]
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨_, h n⟩, ?_⟩
    ext n
    simp [PowerSeries.coeff_map]

private theorem w607498 {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    PowerSeries.C c ∈ (PowerSeries.map R.subtype).range := by
  refine v467320.2 fun n => ?_
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact R.zero_mem

private theorem w368669 {R : Subring ℂ} :
    (PowerSeries.X : PowerSeries ℂ) ∈ (PowerSeries.map R.subtype).range :=
  ⟨PowerSeries.X, PowerSeries.map_X _⟩

private theorem w443696 (p E : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p)
    (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k M : ℕ) (c y : ℂ) (hs : (a, b) ∈ s)
    (hk : 0 < k) (hc : c ≠ 0) (hyR : y ∈ w012249 p) (w924030 : c * y = (p : ℂ) ^ M)
    (w728137 : ∀ τ, (∏ x ∈ s, (p : ℂ) ^ E * w579167 p x.1 x.2 τ) ^ k = c)
    (w354342 : ∀ x ∈ s, ∃ β : PowerSeries ℂ, (∀ n, PowerSeries.coeff n β ∈ w012249 p) ∧
      w166815 p (2 * p) (fun τ => (p : ℂ) ^ E * w579167 p x.1 x.2 τ) β) :
    ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ w012249 p ∧ β' n ∈ w012249 p) ∧
      w935909 p A (fun τ => p ^ m * w579167 p a b τ) β ∧
      w935909 p A (fun τ => p ^ m / w579167 p a b τ) β' := by
  classical
  have hp : 0 < p := (w571196 p).pos
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set R := w012249 p
  set S := (PowerSeries.map R.subtype).range
  set V : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x τ => (p : ℂ) ^ E * w579167 p x.1 x.2 τ with hV
  have w100907 : ∀ x, ∃ β : PowerSeries ℂ, x ∈ s → β ∈ S ∧ w166815 p (2 * p) (V x) β := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨β, w668084, hβ⟩ := w354342 x hx
      exact ⟨β, fun _ => ⟨v467320.2 w668084, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose β hβ using w100907
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h₁ : w166815 p (2 * p) (fun τ => (p : ℂ) ^ (M + E) * w579167 p a b τ)
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b)) :=
    w127545 (fun τ => by simp only [hV]; ring) (((hβ _ hs).2).v305283 ((p : ℂ) ^ M))
  set A₂ := j * (2 * p) + ∑ x ∈ s.erase (a, b), (j + 1) * (2 * p)
  set φ₂ := PowerSeries.C ((p : ℂ) ^ (2 * E) * y) *
    (β (a, b) ^ j * ∏ x ∈ s.erase (a, b), β x ^ (j + 1))
  have hP : w166815 p (∑ x ∈ s.erase (a, b), (j + 1) * (2 * p))
      (fun τ => ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1)) (∏ x ∈ s.erase (a, b), β x ^ (j + 1)) :=
    w120505 hp _ (fun _ => (j + 1) * (2 * p)) (fun x τ => V x τ ^ (j + 1)) _
      fun x hx => (hβ x (Finset.mem_of_mem_erase hx)).2.pow hp (j + 1)
  have h₂' : w166815 p A₂ (fun τ => (p : ℂ) ^ (2 * E) * y *
      (V (a, b) τ ^ j * ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1))) φ₂ :=
    (((hβ _ hs).2.pow hp j).mul hp hP).v305283 _
  have h₂ : w166815 p A₂ (fun τ => (p : ℂ) ^ (M + E) / w579167 p a b τ) φ₂ := by
    refine w127545 (fun τ => ?_) h₂'
    have hτ := w728137 τ
    rw [← Finset.mul_prod_erase s _ hs] at hτ
    have w685455 : V (a, b) τ * ∏ x ∈ s.erase (a, b), V x τ ≠ 0 := by
      intro h0
      apply hc
      rw [← hτ]
      simp only [hV] at h0 ⊢
      rw [h0, zero_pow (Nat.succ_ne_zero j)]
    have hU : w579167 p a b τ ≠ 0 := by
      intro h0
      apply w685455
      simp [hV, h0]
    rw [eq_div_iff hU, Finset.prod_pow]
    apply mul_right_cancel₀ (pow_ne_zero E hp0)
    simp only [hV] at hτ ⊢
    linear_combination ((p : ℂ) ^ (2 * E) * y) * hτ + (p : ℂ) ^ (2 * E) * w924030
  refine ⟨M + E, 2 * p + A₂, fun n => PowerSeries.coeff n (PowerSeries.X ^ A₂ *
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b))),
    fun n => PowerSeries.coeff n (PowerSeries.X ^ (2 * p) * φ₂), fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine v467320.1 (S.mul_mem (S.pow_mem w368669 _)
      (S.mul_mem (w607498 (R.pow_mem (natCast_mem R p) M)) (hβ _ hs).1)) n
  · refine v467320.1 (S.mul_mem (S.pow_mem w368669 _)
      (S.mul_mem (w607498 (R.mul_mem (R.pow_mem (natCast_mem R p) _) hyR))
        (S.mul_mem (S.pow_mem (hβ _ hs).1 j)
          (S.prod_mem fun x hx => S.pow_mem (hβ x (Finset.mem_of_mem_erase hx)).1 _)))) n
  · have h := h₁.w226038 A₂
    exact ⟨h.w634477 hp, h⟩
  · have h := h₂.w226038 (2 * p)
    rw [add_comm] at h
    exact ⟨h.w634477 hp, h⟩

theorem w902043 (hS : w039463) (w513829 : w871048) : w786731 := by
  intro p _ a b ha hb hab hab'
  refine ⟨w475658 p a b ha hb hab hab', ?_⟩
  obtain ⟨s, k, M, c, y, hs, hk, hsx, hc, hyR, w924030, w728137⟩ :=
    w926382 hS w513829 p a b ha hb hab hab'
  refine w443696 p _ a b s k M c y hs hk hc hyR w924030 w728137 fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsx x hx
  obtain ⟨β, r, m, y', w668084, hβ, -⟩ := w158410 p x.1 x.2 h1 h2 h3 h4
  exact ⟨β, w668084, hβ⟩

end w387988.v752461
