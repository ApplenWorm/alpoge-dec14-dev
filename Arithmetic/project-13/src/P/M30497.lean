import P.M93706
import P.M62833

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
  simpa using w094907 (p := p) (K := w702044 p) m F 1 1 zero_le_one
      (fun _ _ => le_rfl)

theorem w019403 {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (v608917 p)) :
    (w092630 p (w702044 p) (w317477 p (fun _ : α => n) (w702044 p)) P).coeff 0 ^ p ^ (n - 1) =
      w199037 p (fun _ : α => n) (w702044 p) (map (w280455 (w702044 p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := w244309 (p := p) (K := w702044 p) m (id : α → α) P
  rw [rename_id, w567809] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem w152513 {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (den : MvPolynomial α (v608917 p))
    (num : β → MvPolynomial α (v608917 p)) (ρ : κ → MvPolynomial α (v608917 p)) :
    w199037 p (fun _ : (α ⊕ β) ⊕ Bool => n) (w702044 p) (X (.inr true)) -
            (1 + w199037 p (fun _ : (α ⊕ β) ⊕ Bool => n) (w702044 p) (X (.inr false)) *
              w199037 p (fun _ : (α ⊕ β) ⊕ Bool => n) (w702044 p)
                (rename (Sum.inl ∘ Sum.inl) (map (w280455 (w702044 p) (n - 1)) den))) ∈
      w783971 p (w702044 p) n k (fun i => eval₂ (WittVector.map C)
          (w317477 p (fun _ : (α ⊕ β) ⊕ Bool => n) (w702044 p))
        (w902689 den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := w342021 (p := p) (K := w702044 p) m k hk (w902689 den num ρ) (fun _ => id) none
  simp only [w902689, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g *
        (C * B) := by
  have w074969 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * w074969 + B * h2

end v176865

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

open w439130.V.v801307.w468141 w439130.w966260.w249689 v176865 in
theorem w427541 {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : w007973 (w702044 p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ w271546 p _ (w702044 p) 1 D.c)
    (w190944 : B ∈ w271546 p _ (w702044 p) D.τ D.c)
    (h : D.w799342 D.w691975 ^ E * B ∈ (D.w767405 j ⊔ D.w175660) * w271546 p _ (w702044 p) 1 K) :
    B ∈ D.w767405 (j + 1) := by
  classical
  have w148024 := D.w376469
  have w960916 := D.w336519
  have w291209 : D.N + 1 ≤ D.c := by
    have h0 := D.w853265
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.w184295 + D.n * D.N + D.N +
        1 := by omega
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
  have hX1 : ∀ l, w199037 p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (w702044 p) (X l) ∈ w271546 p _ (w702044 p) 1 1 :=
      fun l => by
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
  show B ∈ (Submodule.span (w702044 p) {w199037 p _ (w702044 p) (X (D.v485645 j)) ^ D.w986759 j} ⊔ D.w175660 ⊔
      D.w767405 j) *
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
    have h3 := w413573 (w615887 (by positivity) h1U w669210 hxy E)
        (w294710 (w539713 w935674 E) hB)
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

end

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 w439130.w966260.v542217

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem w504994 : (1 : w007973 K n ι) ∈ w271546 p (fun _ : ι => n) K 1 0 := by
  simpa using w539713 (p := p) (zero_mem (w271546 p (fun _ : ι => n) K 1 0)) 0

def w685895 (d : w007973 K n ι) (hd : d ≠ 0) (lam : ℝ) : w548559.w560912 (FractionRing (w007973 K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ w271546 p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (w007973 K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using w504994 (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (w007973 K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := w294710 hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem w167551 (d : w007973 K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ w271546 p (fun _ : ι => n) K 1 lam) : Monotone (w685895 (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (w007973 K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := w294710 (w539713 hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem w005240 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    w103750 p K n := by
  intro ι c w385141 hn hD0 w675665 E hE j hj
  have : CharP (FractionRing (w007973 K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (w007973 K n ι))).injective p
  set d : FractionRing (w007973 K n ι) := algebraMap _ _ (w385141.coeff 0) with w760176
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with w977992
  have w639332 : ∀ i < n, w385141.coeff i ∈ w271546 p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := w675665 i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [w977992, pow_succ]; ring] at this
    exact this
  have hc0 : w385141.coeff 0 ∈ w271546 p (fun _ : ι => n) K 1 lam := by simpa using w639332 0 hn
  have hm := w167551 (p := p) (w385141.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (w007973 K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) w385141 with w591429
  have w327966 : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (w385141.coeff i) := fun i => by
    rw [w591429, w548559.w704070, WittVector.map_coeff]
  have w966046 : X.coeff 0 = 1 := by rw [w327966, pow_zero, pow_one, ← w760176, inv_mul_cancel₀ hd]
  have hXR : w548559.w790130 (w685895 (p := p) (w385141.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using w504994 (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [w966046]; simp
    · refine ⟨w385141.coeff 0 ^ (k * p ^ (k + 1)) * w385141.coeff (k + 1), ?_, ?_⟩
      · have := w294710 (w539713 hc0 (k * p ^ (k + 1))) (w639332 (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, w327966,
          ← w760176, map_mul, map_pow, ← w760176, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (w385141.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (w385141.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (w548559.w790130.pow hm hXR (p ^ m - 1)).toI hm
  have w669738 : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [w591429, mul_comm E, mul_assoc, hE, mul_one]
  have w592256 : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := w548559.w189424 (m := m) w966046
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have w982313 : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [w982313, ← mul_assoc, w669738]
  have w074646 : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) w592256
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, w548559.w704070] at this
    exact this
  obtain ⟨B, hB, w969555⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine w606670.2 fun a ha => (w606670.1 hB a ha).trans ?_
    rw [w977992]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [w074646, ← w969555, map_pow, ← w760176,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end w439130.w078010.w044297

end
