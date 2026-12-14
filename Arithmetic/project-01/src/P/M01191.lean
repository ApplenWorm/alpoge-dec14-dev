import P.M67783

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v176865
open w439130.V.v801307.w468141 w439130.w966260.w249689

variable {p : ℕ} [Fact p.Prime]

theorem w815832 {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (w702044 p)) :
    w199037 p (fun _ : ι => n) (w702044 p) F ∈ w271546 p _ (w702044 p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using w094907 (p := p) (K := w702044 p) m F 1 1 zero_le_one (fun _ _ => le_rfl)

theorem w019403 {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (v608917 p)) :
    (w092630 p (w702044 p) (w317477 p (fun _ : α => n) (w702044 p)) P).coeff 0 ^ p ^ (n - 1) =
      w199037 p (fun _ : α => n) (w702044 p) (map (w280455 (w702044 p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := w244309 (p := p) (K := w702044 p) m (id : α → α) P
  rw [rename_id, w567809] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem w152513 {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (den : MvPolynomial α (v608917 p))
    (num : β → MvPolynomial α (v608917 p)) (ρ : κ → MvPolynomial α (v608917 p)) :
    w199037 p (fun _ : (α ⊕ β) ⊕ Bool => n) (w702044 p) (X (.inr true)) -
            (1 + w199037 p (fun _ : (α ⊕ β) ⊕ Bool => n) (w702044 p) (X (.inr false)) *
              w199037 p (fun _ : (α ⊕ β) ⊕ Bool => n) (w702044 p)
                (rename (Sum.inl ∘ Sum.inl) (map (w280455 (w702044 p) (n - 1)) den))) ∈
      w783971 p (w702044 p) n k (fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : (α ⊕ β) ⊕ Bool => n) (w702044 p))
        (w902689 den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := w342021 (p := p) (K := w702044 p) m k hk (w902689 den num ρ) (fun _ => id) none
  simp only [w902689, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g * (C * B) := by
  have w074969 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * w074969 + B * h2

end v176865

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : v999155 p α β κ)

open w439130.V.v801307.w468141 w439130.w966260.w249689 v176865 in
theorem w427541 {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ w271546 p _ (w702044 p) 1 D.c) (w190944 : B ∈ w271546 p _ (w702044 p) D.τ D.c)
    (h : D.w799342 D.w691975 ^ E * B ∈ (D.w767405 j ⊔ D.w175660) * w271546 p _ (w702044 p) 1 K) :
    B ∈ D.w767405 (j + 1) := by
  classical
  have w148024 := D.w376469
  have w960916 := D.w336519
  have w291209 : D.N + 1 ≤ D.c := by
    have h0 := D.w853265
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N + 1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.w054410
  have w578897 : 1 ≤ D.k' := by nlinarith
  have w611376 : (4 : ℝ) ≤ D.c := by exact_mod_cast w148024
  have w625138 : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast w960916
  have w120792 : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have w205450 : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have w751008 : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast w291209
  have w076856 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have w595136 : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set w597595 := w199037 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (w702044 p) (X (.inr true)) with w623420
  set w085426 := w199037 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (w702044 p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, w597595 ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - w597595 ^ g) ^ i with hC
  have w826361 : D.w799342 D.w691975 = w199037 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (w702044 p)
      (rename (Sum.inl ∘ Sum.inl) (map (w280455 (w702044 p) (D.n - 1)) D.den)) := by
    rw [w799342, w691975, w019403 hn]
    exact (D.w572395 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : w597595 - (1 + w085426 * D.w799342 D.w691975) ∈ D.w175660 := by
    rw [w826361]
    exact w152513 hn w578897 D.den D.num D.ρ
  have hX1 : ∀ l, w199037 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (w702044 p) (X l) ∈ w271546 p _ (w702044 p) 1 1 := fun l => by
    simpa using w815832 (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (w702044 p))
  have hDN : D.w799342 D.w691975 ∈ w271546 p _ (w702044 p) 1 D.N := by
    rw [w826361]
    refine w896042 ?_ (w815832 hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((w889084 _ D.den).trans D.w827875)
  have hUg : w597595 ^ g ∈ w271546 p _ (w702044 p) 1 g := by
    simpa using w539713 (hX1 (.inr true)) g
  have w935674 : S ∈ w271546 p _ (w702044 p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => w896042 ?_ (w539713 (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have w376090 : C ∈ w271546 p _ (w702044 p) 1 (E * g) := by
    have hY : 1 - w597595 ^ g ∈ w271546 p _ (w702044 p) 1 g := sub_mem (w860551 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => w896042 ?_ (w539713 hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - w597595 ∈ w271546 p _ (w702044 p) 1 D.c :=
    sub_mem (w860551 (by positivity)) (w896042 (by linarith) (hX1 _))
  have w669210 : -w085426 * D.w799342 D.w691975 ∈ w271546 p _ (w702044 p) 1 D.c :=
    w896042 (by linarith) (w294710 (neg_mem (hX1 (.inr false))) hDN)
  have w939040 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - w597595) * S = 1 - w597595 ^ g := by
    have := geom_sum_mul w597595 g
    linear_combination (-1 : w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - w597595 ^ g) ^ E = w597595 ^ g * C := by
    have := geom_sum_mul (1 - w597595 ^ g) E
    rw [← hC] at this
    linear_combination this
  have w618899 : D.v485645 j = .inr true := by simp [v485645, hj]
  have hex : D.w986759 j = D.c + 1 := by simp [w986759, hj]
  have w700477 : D.bound j = D.c := by simp [bound, hj]
  unfold w767405 w793878
  refine w439130.w966260.w249689.w444601 (w896042 ?_ hB) (by rw [w700477]; exact w190944) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (w702044 p) {w199037 p _ (w702044 p) (X (D.v485645 j)) ^ D.w986759 j} ⊔ D.w175660 ⊔ D.w767405 j) *
    w271546 p _ (w702044 p) 1 D.k'
  rw [w618899, hex, split B S C w597595 (-w085426) (D.w799342 D.w691975) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := w413573 h (w294710 (w539713 w935674 E) (w539713 (neg_mem (hX1 (.inr false))) E))
    refine w500730 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [w939040]
    nlinarith
  ·
    have hxy : (1 - w597595) - -w085426 * D.w799342 D.w691975 ∈ D.w175660 := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := w413573 (w615887 (by positivity) h1U w669210 hxy E) (w294710 (w539713 w935674 E) hB)
    refine w500730 (le_sup_right.trans le_sup_left) ?_ h3
    rw [w939040]
    nlinarith
  ·
    have hCB := w294710 w376090 hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (w896042 ?_ hCB)
    rw [w939040]
    nlinarith

end v999155
end w439130.w078010.w044297
