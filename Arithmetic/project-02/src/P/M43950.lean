import P.M72197
import P.M56982
import P.M34835
import P.M63507

open Equiv Equiv.Perm Function Finset w439130.w705092.Order w439130.w705092.v256363.w438592.v050344.w178073

namespace w439130.w705092.v256363



section Core
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma w776314 {col : Fin (d + 2) → ℕ} :
    v394181 ({j | col j < 0} : Finset (Fin (d + 2))) = 1 := by
  have h : ({j | col j < 0} : Finset (Fin (d + 2))) = ∅ := by
    ext j
    simp
  rw [h, w277734]

omit [Fintype V] in
private lemma w635252 {ε : Fin (d + 2) → Sym2 V} {col : Fin (d + 2) → ℕ} {v : V}
    (hno : ∀ n t : ℕ, ¬w932892 ε univ v (v394181 univ ^ n * v394181 ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (n t : ℕ) : ∃ m : ℤ, v809484 ε v (v394181 univ ^ n * v394181 ({j | col j < t} : Finset (Fin (d + 2)))) =
      v809484 ε v (v394181 univ ^ m) := by
  rcases t with _ | s
  · refine ⟨n, ?_⟩
    rw [w776314, mul_one, zpow_natCast]
  · have h := hno n s
    unfold w932892 at h
    push Not at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    convert hm using 4
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega

private lemma w926859 (hW : w014962) {ε : Fin (d + 2) → Sym2 V} (hr : w141930 ε) {col : Fin (d + 2) → ℕ}
    (hcol : Monotone col) {v : V}
    (hno : ∀ n t : ℕ, ¬w932892 ε univ v (v394181 univ ^ n * v394181 ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (w : V) (t : ℕ) : ∃ m : ℤ, v809484 ε w (v394181 ({j | col j = t} : Finset (Fin (d + 2)))) =
      v809484 ε w (v394181 univ ^ m) := by
  obtain ⟨n, hn⟩ := hr.2 v (v380217 ε w (v394181 ({j | col j < t} : Finset (Fin (d + 2))))⁻¹)
  obtain ⟨m₀, h₀⟩ := w635252 hno n t
  obtain ⟨m₁, h₁⟩ := w635252 hno n (t + 1)
  have hw : v380217 ε v (v394181 univ ^ n * v394181 ({j | col j < t} : Finset (Fin (d + 2)))) = w := by
    rw [w706852 hW, hn, ← w706852 hW, inv_mul_cancel, w009401 hW]
  have hw₀ : v380217 ε v (v394181 univ ^ m₀) = w := by
    rw [← w820642 hW, ← h₀, w820642 hW, hw]
  refine ⟨m₁ - m₀, ?_⟩
  have e1 := h₁
  rw [w752731 hcol, ← mul_assoc, w506099 hW, h₀, hw] at e1
  have e2 : v809484 ε v (v394181 univ ^ m₁) =
      v809484 ε v (v394181 univ ^ m₀) * v809484 ε w (v394181 univ ^ (m₁ - m₀)) := by
    rw [← hw₀, ← w506099 hW, ← zpow_add]
    congr 2
    omega
  rw [e2] at e1
  exact mul_left_cancel e1

private lemma w301865 (hW : w014962) (hC : v887503) {ε : Fin (d + 2) → Sym2 V} (hr : w141930 ε)
    {v : V} (w573381 : ¬v556251 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ} (hT : ∀ j, col j < T)
    (M : V → ℕ → ℤ)
    (hM : ∀ w t, v809484 ε w (v394181 ({j | col j = t} : Finset (Fin (d + 2)))) = v809484 ε w (v394181 univ ^ M w t)) :
    ∑ t ∈ range T, ∑ u, M u t = Fintype.card V := by
  have hinj : ∀ w, Function.Injective fun m : ℤ => v809484 ε w (v394181 univ ^ m) :=
    fun w => ((hC d V ε univ w).1 (w794508 hW hr w573381 w)).1
  have w427663 : ∀ w t, v809484 ε w (v394181 ({j | col j < t} : Finset (Fin (d + 2)))) =
      v809484 ε w (v394181 univ ^ ∑ s ∈ range t, M (v380217 ε w (v394181 ({j | col j < s} : Finset (Fin (d + 2))))) s) := by
    intro w t
    induction t with
    | zero => rw [w776314, range_zero, sum_empty, zpow_zero]
    | succ t ih =>
      have hd : v380217 ε w (v394181 univ ^ ∑ s ∈ range t,
          M (v380217 ε w (v394181 ({j | col j < s} : Finset (Fin (d + 2))))) s) =
          v380217 ε w (v394181 ({j | col j < t} : Finset (Fin (d + 2)))) := by
        rw [← w820642 hW, ← ih, w820642 hW]
      rw [w752731 hcol, w506099 hW, ih, hM, sum_range_succ, zpow_add,
        w506099 hW _ w (v394181 univ ^ _), hd]
  have h1 : ∀ w, ∑ s ∈ range T, M (v380217 ε w (v394181 ({j | col j < s} : Finset (Fin (d + 2))))) s = 1 := by
    intro w
    apply hinj w
    simp only
    rw [← w427663, w398382 hT, zpow_one]
  calc ∑ t ∈ range T, ∑ u, M u t
      = ∑ t ∈ range T, ∑ w, M (v380217 ε w (v394181 ({j | col j < t} : Finset (Fin (d + 2))))) t := by
        refine sum_congr rfl fun t _ => ?_
        exact (Equiv.sum_comp (w075462 hW ε (v394181 ({j | col j < t} : Finset (Fin (d + 2)))))
          (fun u => M u t)).symm
    _ = ∑ w, ∑ t ∈ range T, M (v380217 ε w (v394181 ({j | col j < t} : Finset (Fin (d + 2))))) t := sum_comm
    _ = ∑ _w : V, (1 : ℤ) := sum_congr rfl fun w _ => h1 w
    _ = Fintype.card V := by simp

private lemma w862752 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, v809484 ε w (v394181 S) = v809484 ε w (v394181 univ ^ M w)) (w : V) (n : ℕ) :
    v809484 ε w (v394181 S ^ n) = v809484 ε w (v394181 univ ^
      ∑ j ∈ range n, M ((w075462 hW ε (v394181 S))^[j] w)) := by
  induction n with
  | zero => simp [w382289 hW]
  | succ n ih =>
    have hx : v380217 ε w (v394181 univ ^ ∑ j ∈ range n, M ((w075462 hW ε (v394181 S))^[j] w)) =
        (w075462 hW ε (v394181 S))^[n] w := by
      rw [← w820642 hW ε w (v394181 univ ^ _), ← ih, w820642 hW, w108522 hW]
    rw [pow_succ, w506099 hW, ih, ← w108522 hW ε (v394181 S) n w, hM, Finset.sum_range_succ,
      zpow_add, w506099 hW, hx]

private lemma w312141 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, v809484 ε w (v394181 S) = v809484 ε w (v394181 univ ^ M w)) (w : V) :
    v809484 ε w (v394181 S ^ minimalPeriod (w075462 hW ε (v394181 S)) w) = v809484 ε w (v394181 univ ^
      ∑ j ∈ range (minimalPeriod (w075462 hW ε (v394181 S)) w), M ((w075462 hW ε (v394181 S))^[j] w)) :=
  w862752 hW ε S M hM w _

omit [DecidableEq V] in
private lemma w959599 (τ : Perm V) (v : V) : 0 < minimalPeriod τ v := by
  have h : IsPeriodicPt τ (orderOf τ) v := by
    show τ^[orderOf τ] v = v
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  exact h.minimalPeriod_pos (orderOf_pos τ)

private lemma w398435 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (w : V) : v380217 ε w (v394181 S ^ minimalPeriod (w075462 hW ε (v394181 S)) w) = w := by
  rw [← w108522 hW]
  exact isPeriodicPt_minimalPeriod _ w

private lemma w595140 (hW : w014962) (hC : v887503) {ε : Fin (d + 2) → Sym2 V} (hr : w141930 ε)
    {v : V} (w573381 : ¬v556251 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, v809484 ε w (v394181 S) = v809484 ε w (v394181 univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (w075462 hW ε (v394181 S)) w), M ((w075462 hW ε (v394181 S))^[j] w) = 0 ↔
      v556251 ε S w := by
  set ℓ := minimalPeriod (w075462 hW ε (v394181 S)) w
  set s := ∑ j ∈ range ℓ, M ((w075462 hW ε (v394181 S))^[j] w)
  have hℓ : 0 < ℓ := w959599 _ w
  have w596202 := w398435 hW ε S w
  have hγ : v809484 ε w (v394181 S ^ ℓ) = v809484 ε w (v394181 univ ^ s) := w312141 hW ε S M hM w
  have hds : v380217 ε w (v394181 univ ^ s) = w := by
    rw [← w820642 hW ε w (v394181 univ ^ s), ← hγ, w820642 hW, w596202]
  have hinj := ((hC d V ε univ w).1 (w794508 hW hr w573381 w)).1
  constructor
  · intro h0
    refine ⟨ℓ, hℓ, ?_⟩
    rw [hγ, h0, zpow_zero, w382289 hW]
  · rintro ⟨n, hn, h1⟩
    have hdn : v380217 ε w (v394181 S ^ n) = w := by rw [← w820642 hW, h1, w009401 hW]
    have e1 : v809484 ε w (v394181 S ^ (ℓ * n)) = (v809484 ε w (v394181 univ ^ s)) ^ n := by
      rw [pow_mul, w543914 hW ε _ w w596202, hγ]
    have e2 : v809484 ε w (v394181 S ^ (ℓ * n)) = 1 := by
      rw [mul_comm, pow_mul, w543914 hW ε _ w hdn, h1, one_pow]
    have w694113 : (v809484 ε w (v394181 univ ^ s)) ^ n = v809484 ε w (v394181 univ ^ (s * (n : ℤ))) := by
      rw [← w543914 hW ε _ w hds, zpow_mul, zpow_natCast]
    have h3 : v809484 ε w (v394181 univ ^ (s * (n : ℤ))) = v809484 ε w (v394181 univ ^ (0 : ℤ)) := by
      rw [← w694113, ← e1, e2, zpow_zero, w382289 hW]
    rcases mul_eq_zero.1 (hinj h3) with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hn.ne')

private lemma w727081 (hB : v782116) (hW : w014962) (hC : v887503) {ε : Fin (d + 2) → Sym2 V}
    (hr : w141930 ε) {v : V} (w573381 : ¬v556251 ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, v809484 ε w (v394181 S) = v809484 ε w (v394181 univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (w075462 hW ε (v394181 S)) w), M ((w075462 hW ε (v394181 S))^[j] w) = 0 ∨
      (Fintype.card V : ℤ) ≤ ∑ j ∈ range (minimalPeriod (w075462 hW ε (v394181 S)) w),
        M ((w075462 hW ε (v394181 S))^[j] w) := by
  have hiff := w595140 hW hC hr w573381 S M hM w
  set ℓ := minimalPeriod (w075462 hW ε (v394181 S)) w
  set s := ∑ j ∈ range ℓ, M ((w075462 hW ε (v394181 S))^[j] w)
  have hℓ : 0 < ℓ := w959599 _ w
  have w596202 := w398435 hW ε S w
  have hγ : v809484 ε w (v394181 S ^ ℓ) = v809484 ε w (v394181 univ ^ s) := w312141 hW ε S M hM w
  have hds : v380217 ε w (v394181 univ ^ s) = w := by
    rw [← w820642 hW ε w (v394181 univ ^ s), ← hγ, w820642 hW, w596202]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exfalso
    have hnS : ¬v556251 ε S w := fun h => hs.ne (hiff.2 h)
    set γ := v809484 ε w (v394181 univ ^ s) with w228540
    have hS2 := ((hC d V ε S w).1 hnS).2 (ℓ : ℤ) ((2 * ℓ : ℕ) : ℤ) (by push_cast; omega)
      (Or.inl (by exact_mod_cast hℓ))
    have a1 : v809484 ε w (v394181 S ^ (ℓ : ℤ)) = γ := by rw [zpow_natCast, hγ]
    have a2 : v809484 ε w (v394181 S ^ ((2 * ℓ : ℕ) : ℤ)) = γ ^ 2 := by
      rw [zpow_natCast, mul_comm, pow_mul, w543914 hW ε _ w w596202, hγ]
    have hU := ((hC d V ε univ w).1 (w794508 hW hr w573381 w)).2 (2 * s) s (by omega) (Or.inr hs)
    have w747348 : v809484 ε w (v394181 univ ^ (2 * s)) = γ ^ 2 := by
      have : (v394181 univ ^ (2 * s) : Order.v895175 (d + 2)) = (v394181 univ ^ s) ^ 2 := by
        rw [pow_two, ← zpow_add, two_mul]
      rw [this, w543914 hW ε _ w hds]
    rw [a1, a2] at hS2
    rw [w747348, ← w228540] at hU
    unfold w939607 at hS2 hU
    have w674330 : γ⁻¹ * γ ^ 2 = γ := by group
    have w399631 : (γ ^ 2)⁻¹ * γ = γ⁻¹ := by group
    rw [w674330] at hS2
    rw [w399631, (hB (d + 2)).2.2.1] at hU
    omega
  · exact Or.inl hs
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k := ⟨s.toNat, (Int.toNat_of_nonneg hs.le).symm⟩
    rw [hk, zpow_natCast] at hds
    rw [hk]
    exact_mod_cast w100721 hW hr w k (by omega) hds

omit [DecidableEq V] in
private lemma w546735 (τ : Perm V) (v w : V) :
    SameCycle τ v w ↔ ∃ j < minimalPeriod τ v, τ^[j] v = w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod τ v, Nat.mod_lt _ (w959599 τ v), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

open scoped Classical in
private lemma w953717 (τ : Perm V) (f : V → ℤ) :
    ∑ v, f v = ∑ q : Quotient (SameCycle.setoid τ), ∑ j ∈ range (minimalPeriod τ q.out), f (τ^[j] q.out) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ))) f]
  refine Finset.sum_congr rfl fun q _ => ?_
  have w181343 : Finset.univ.filter (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ)) = q) =
      (Finset.range (minimalPeriod τ q.out)).image (τ^[·] q.out) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [← (w546735 τ q.out v)]
    conv_lhs => rw [← Quotient.out_eq q]
    rw [Quotient.eq]
    exact ⟨fun w573381 => w573381.symm, fun w573381 => w573381.symm⟩
  rw [w181343, Finset.sum_image fun a ha b hb e => iterate_injOn_Iio_minimalPeriod (by simpa using ha)
    (by simpa using hb) e]

private lemma w457595 (hB : v782116) (hW : w014962) (hC : v887503) {ε : Fin (d + 2) → Sym2 V}
    (hr : w141930 ε) {v : V} (w573381 : ¬v556251 ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ}
    (hT : ∀ j, col j < T) (M : V → ℕ → ℤ)
    (hM : ∀ w t, v809484 ε w (v394181 ({j | col j = t} : Finset (Fin (d + 2)))) = v809484 ε w (v394181 univ ^ M w t)) :
    ∃ t₀ < T, ∃ u₀, ∑ j ∈ range (minimalPeriod (w075462 hW ε (v394181 ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀),
        M ((w075462 hW ε (v394181 ({j | col j = t₀} : Finset (Fin (d + 2)))))^[j] u₀) t₀ = Fintype.card V ∧
      ∀ t < T, ∀ w, ¬v556251 ε ({j | col j = t} : Finset (Fin (d + 2))) w →
        t = t₀ ∧ SameCycle (w075462 hW ε (v394181 ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀ w := by
  classical
  set τ : ℕ → Perm V := fun t => w075462 hW ε (v394181 ({j | col j = t} : Finset (Fin (d + 2)))) with hτ
  set w176785 : ℕ → V → ℤ := fun t w => ∑ j ∈ range (minimalPeriod (τ t) w), M ((τ t)^[j] w) t with hCS
  have hnn : ∀ t w, 0 ≤ w176785 t w := fun t w => by
    rcases w727081 hB hW hC hr w573381 _ (M · t) (hM · t) w with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have w112245 : ∀ t w, w176785 t w ≠ 0 → (Fintype.card V : ℤ) ≤ w176785 t w := fun t w h0 =>
    (w727081 hB hW hC hr w573381 _ (M · t) (hM · t) w).resolve_left h0
  have w579418 : ∀ t w, w176785 t w = 0 ↔ v556251 ε ({j | col j = t} : Finset (Fin (d + 2))) w := fun t w =>
    w595140 hW hC hr w573381 _ (M · t) (hM · t) w
  have hsum := w301865 hW hC hr w573381 hcol hT M hM
  have hcyc : ∀ t, ∑ u, M u t = ∑ q : Quotient (SameCycle.setoid (τ t)), w176785 t q.out := fun t =>
    w953717 (τ t) (M · t)
  simp only [hcyc] at hsum
  have hcard : (0 : ℤ) < Fintype.card V := by
    have : Nonempty V := ⟨v⟩
    exact_mod_cast Fintype.card_pos
  obtain ⟨t₀, ht₀, q₀, hq₀⟩ : ∃ t₀ ∈ range T, ∃ q₀ : Quotient (SameCycle.setoid (τ t₀)), w176785 t₀ q₀.out ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun q _ => h t ht q] at hsum
    omega
  have hF : ∀ t, 0 ≤ ∑ q : Quotient (SameCycle.setoid (τ t)), w176785 t q.out := fun t =>
    Finset.sum_nonneg fun q _ => hnn t q.out
  rw [← Finset.add_sum_erase _ _ ht₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)] at hsum
  have w826548 := Finset.sum_nonneg fun t (_ : t ∈ (range T).erase t₀) => hF t
  have w833732 := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀) =>
    hnn t₀ q.out
  have w211798 := w112245 t₀ q₀.out hq₀
  have hr1 : ∑ t ∈ (range T).erase t₀, ∑ q : Quotient (SameCycle.setoid (τ t)), w176785 t q.out = 0 := by linarith
  have w367731 : ∑ q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀, w176785 t₀ q.out = 0 := by
    linarith
  have hout : ∀ t (w : V), v556251 ε ({j | col j = t} : Finset (Fin (d + 2)))
      (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out → v556251 ε ({j | col j = t} : Finset (Fin (d + 2))) w := by
    intro t w h
    have hs : SameCycle (τ t) (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out w := Quotient.mk_out (s := SameCycle.setoid (τ t)) w
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk, ← Equiv.Perm.iterate_eq_pow]
    clear hk hs
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact w102638 hW ε _ _ ih
  refine ⟨t₀, Finset.mem_range.1 ht₀, q₀.out, by linarith, fun t ht w hw => ?_⟩
  have w713276 : w176785 t (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out ≠ 0 := fun h0 => hw (hout t w ((w579418 t _).1 h0))
  have w654578 : t = t₀ := by
    by_contra w654578
    have hmem : t ∈ (range T).erase t₀ := Finset.mem_erase.2 ⟨w654578, Finset.mem_range.2 ht⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hF t).1 hr1 t hmem
    exact w713276 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 h1 _ (Finset.mem_univ _))
  subst w654578
  refine ⟨rfl, ?_⟩
  have hq : (⟦w⟧ : Quotient (SameCycle.setoid (τ t))) = q₀ := by
    by_contra hq
    exact w713276 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 w367731 _
      (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩))
  rw [← hq]
  exact Quotient.mk_out (s := SameCycle.setoid (τ t)) w

omit [DecidableEq V] in
private lemma w521895 (τ : Perm V) (f : V → ℤ) (w : V) (m : ℕ) :
    ∑ j ∈ range (minimalPeriod τ (τ^[m] w)), f (τ^[j] (τ^[m] w)) =
      ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, Function.iterate_succ_apply']
    generalize τ^[m] w = x
    have hx : x ∈ periodicPts τ := mk_mem_periodicPts (w959599 τ x) (isPeriodicPt_minimalPeriod τ x)
    rw [minimalPeriod_apply hx]
    obtain ⟨k, hk⟩ : ∃ k, minimalPeriod τ x = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (w959599 τ x).ne'
    have h2 : τ^[k + 1] x = x := by rw [← hk]; exact isPeriodicPt_minimalPeriod τ x
    rw [hk]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    have h1 : ∀ j, τ^[j] (τ x) = τ^[j + 1] x := fun j => (Function.iterate_succ_apply τ j x).symm
    simp only [h1, h2, Function.iterate_zero_apply]

private lemma w530535 (hN : v092584) (hB : v782116) (hW : w014962) (hBC : w808590)
    {ε : Fin (d + 2) → Sym2 V} (hr : w141930 ε) {v : V} (w573381 : ¬v556251 ε univ v) (S : Finset (Fin (d + 2))) (u₀ : V)
    (w407711 : v809484 ε u₀ (v394181 S ^ minimalPeriod (w075462 hW ε (v394181 S)) u₀) =
      v809484 ε u₀ (v394181 univ ^ Fintype.card V))
    (hnc : ¬v556251 ε S u₀)
    (w005232 : ∀ w, ¬SameCycle (w075462 hW ε (v394181 S)) u₀ w →
      v809484 ε w (v394181 S ^ minimalPeriod (w075462 hW ε (v394181 S)) w) = 1) :
    S.card + w639045 ε S = d + 3 := by
  classical
  set τ := w075462 hW ε (v394181 S) with hτ
  set σ := w075462 hW ε (v394181 (univ : Finset (Fin (d + 2)))) with hσ
  set w818866 : V → ℤ := fun w => ((w086941 (v809484 ε w (v394181 S))).length : ℤ) with w302204
  set w435535 : V → ℤ := fun w => ((w086941 (v809484 ε w (v394181 (univ : Finset (Fin (d + 2)))))).length : ℤ) with w545186
  have w713276 : ∀ i, ∃ x, x ∈ ε i := fun i => Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (ε i)
  have w209319 : ∑ w, w818866 w = 2 * S.card := by
    have h := (hBC d V ε S).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ S | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = S := by
      ext i
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => w713276 i
    rw [hf] at h
    simp only [w302204]
    exact_mod_cast h
  have w067121 : ∑ w, w435535 w = 2 * (d + 2) := by
    have h := (hBC d V ε univ).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ (univ : Finset (Fin (d + 2))) | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact w713276 i
    rw [hf, card_univ, Fintype.card_fin] at h
    simp only [w545186]
    exact_mod_cast h
  have w463953 : 0 < minimalPeriod τ u₀ := w959599 τ u₀
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod τ u₀ = n + 1 := ⟨minimalPeriod τ u₀ - 1, by omega⟩
  have w945463 := (hBC d V ε S).1 u₀ n (fun j hj h1 => hnc ⟨j, by simp at hj; omega, h1⟩)
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have w247376 := w794508 hW hr w573381 u₀
  have w616946 := (hBC d V ε univ).1 u₀ m (fun j hj h1 => w247376 ⟨j, by simp at hj; omega, h1⟩)
  rw [← hn, w407711, hm] at w945463
  rw [w945463] at w616946
  have hp : Fintype.card V ≤ minimalPeriod σ u₀ := by
    apply w100721 hW hr u₀ _ (w959599 σ u₀)
    rw [← w108522 hW]
    exact isPeriodicPt_minimalPeriod σ u₀
  have hinj : ∀ a ∈ range (Fintype.card V), ∀ b ∈ range (Fintype.card V), σ^[a] u₀ = σ^[b] u₀ → a = b := by
    intro a ha b hb e
    simp only [mem_range] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (by simp; omega) (by simp; omega) e
  have w102701 : (range (Fintype.card V)).image (fun j => σ^[j] u₀) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun a ha b hb e => hinj a ha b hb e), card_range]
  have hU : ∑ j ∈ range (m + 1), w435535 (v380217 ε u₀ (v394181 univ ^ j)) = 2 * (d + 2) := by
    rw [← hm, ← w067121, ← w102701, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w108522 hW]
  have hL : ∑ j ∈ range (minimalPeriod τ u₀), w818866 (τ^[j] u₀) =
      2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 * (minimalPeriod τ u₀ : ℤ) := by
    have e : ∑ j ∈ range (minimalPeriod τ u₀), w818866 (τ^[j] u₀) =
        ∑ j ∈ range (n + 1), ((w086941 (v809484 ε (v380217 ε u₀ (v394181 S ^ j)) (v394181 S))).length : ℤ) := by
      rw [hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w302204, hτ, w108522 hW]
    rw [e, hn, hm]
    rw [hn] at w616946
    simp only [w545186] at hU
    push_cast
    linarith
  have hcyc : ∀ w, ¬SameCycle τ u₀ w →
      ∑ j ∈ range (minimalPeriod τ w), w818866 (τ^[j] w) = 2 * (minimalPeriod τ w : ℤ) - 2 := by
    intro w hw
    have w159613 : ∀ j, 0 < j → j < minimalPeriod τ w → v809484 ε w (v394181 S ^ j) ≠ 1 := by
      intro j hj w525050 h
      have hd : τ^[j] w = w := by
        rw [hτ, w108522 hW, ← w820642 hW, h, w009401 hW]
      exact absurd ((IsPeriodicPt.minimalPeriod_le hj hd)) (by omega)
    have h := w439130.w705092.v256363.w438592.w031371.w978593.w831293 hN hB hW hBC ε S w
      (minimalPeriod τ w) (w959599 τ w) (w005232 w hw) w159613
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w302204, hτ, w108522 hW]
  set c : ℤ := 2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 with hc
  set f : V → ℤ := fun w => w818866 w - 2 - if w = u₀ then c else 0 with hf
  have hfc : ∀ w, ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) = -2 := by
    intro w
    by_cases h : SameCycle τ u₀ w
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hk
      rw [← hk, w521895]
      simp only [hf, Finset.sum_sub_distrib, hL, Finset.sum_const, card_range, nsmul_eq_mul]
      have w313712 : ∑ j ∈ range (minimalPeriod τ u₀), (if τ^[j] u₀ = u₀ then c else 0) = c := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          rw [ite_eq_right_iff]
          intro e
          simp only [mem_range] at hj
          exact absurd (IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hj0) e) (by omega)
        · intro h0
          simp at h0
          omega
      rw [w313712, hc]
      ring
    · have hz : ∀ j, (if τ^[j] w = u₀ then c else 0) = 0 := by
        intro j
        rw [ite_eq_right_iff]
        intro e
        exact (h ⟨-(j : ℤ), by rw [← e, zpow_neg, zpow_natCast, Equiv.Perm.iterate_eq_pow]; simp⟩).elim
      simp only [hf, Finset.sum_sub_distrib, hcyc w h, hz, Finset.sum_const_zero, Finset.sum_const, card_range,
        nsmul_eq_mul]
      ring
  have w446516 := w439130.w705092.v256363.w438592.w031371.w512073.w051730 τ f (-2) hfc
  have hcc : w639045 ε S = w439130.w705092.v256363.w438592.w031371.w512073.w837181 τ :=
    w439130.w705092.v256363.w438592.w031371.w512073.w416935 τ
  simp only [hf, Finset.sum_sub_distrib, w209319, Finset.sum_const, card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at w446516
  rw [hcc]
  have : (S.card : ℤ) + (w439130.w705092.v256363.w438592.w031371.w512073.w837181 τ : ℤ) = d + 3 := by
    rw [hc] at w446516
    linarith
  exact_mod_cast this

private lemma w770118 (hW : w014962) (hC : v887503) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (u₀ : V) (w005232 : ∀ w, ¬SameCycle (w075462 hW ε (v394181 S)) u₀ w → v556251 ε S w) (w : V)
    (g : Order.v895175 (d + 2)) (hg : g ∈ v121055 S) : ∃ n : ℕ, v380217 ε w g = v380217 ε w (v394181 S ^ n) := by
  have hA : ∀ x, v556251 ε S x → ∀ h ∈ v121055 S, SameCycle (w075462 hW ε (v394181 S)) x (v380217 ε x h) := by
    intro x hx h hh
    have w748001 : ¬w932892 ε S x h := fun hoff => ((hC d V ε S x).2 h hh hoff).1 hx
    simp only [w932892, not_forall, not_not] at w748001
    obtain ⟨n, hn⟩ := w748001
    refine ⟨n, ?_⟩
    rw [w211154, ← w820642 hW ε x h, hn, w820642 hW]
  have w890153 : SameCycle (w075462 hW ε (v394181 S)) w (v380217 ε w g) := by
    by_cases hw : v556251 ε S w
    · exact hA w hw g hg
    have hw' : SameCycle (w075462 hW ε (v394181 S)) u₀ w := by
      by_contra h
      exact hw (w005232 w h)
    by_cases hx : v556251 ε S (v380217 ε w g)
    · have h := hA _ hx g⁻¹ (inv_mem hg)
      rw [← w706852 hW, mul_inv_cancel, w009401 hW] at h
      exact h.symm
    · have hx' : SameCycle (w075462 hW ε (v394181 S)) u₀ (v380217 ε w g) := by
        by_contra h
        exact hx (w005232 _ h)
      exact hw'.symm.trans hx'
  obtain ⟨n, hn⟩ := w890153.exists_nat_pow_eq
  exact ⟨n, by rw [← hn, w099012]⟩

end Core

theorem w490515 : w831421 := by
  intro hN hB hW hC hBC d V _ _ ε col v hr hcol w573381
  classical
  by_cases hoff : ∃ n t : ℕ, w932892 ε univ v (v394181 univ ^ n * v394181 ({j | col j ≤ t} : Finset (Fin (d + 2))))
  · exact Or.inl hoff
  right
  push Not at hoff
  choose M hM using w926859 hW hr hcol hoff
  set T := (univ : Finset (Fin (d + 2))).sup col + 1 with w954161
  have hT : ∀ j, col j < T := fun j => Nat.lt_succ_of_le (le_sup (mem_univ j))
  obtain ⟨t₀, ht₀, u₀, w407711, huniq⟩ := w457595 hB hW hC hr w573381 hcol hT M hM
  set B : Finset (Fin (d + 2)) := {j | col j = t₀} with w332491
  have w860498 : ∀ w, v809484 ε w (v394181 B) = v809484 ε w (v394181 univ ^ M w t₀) := fun w => hM w t₀
  have : Nonempty V := ⟨v⟩
  have w144612 : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hnc : ¬v556251 ε B u₀ := by
    rw [← w595140 hW hC hr w573381 B (M · t₀) w860498 u₀, w407711]
    exact_mod_cast w144612
  have w005232 : ∀ w, ¬SameCycle (w075462 hW ε (v394181 B)) u₀ w → v556251 ε B w := by
    intro w hw
    by_contra h
    exact hw (huniq t₀ ht₀ w h).2
  obtain ⟨i, hi⟩ : ∃ i, col i = t₀ := by
    by_contra h
    push Not at h
    have hB0 : B = ∅ := by
      ext j
      simp [w332491, h j]
    have : v556251 ε B u₀ := ⟨1, one_pos, by rw [hB0, w277734, one_pow, w382289 hW]⟩
    exact hnc this
  have w150941 : v108763 col i = B := by
    ext j
    simp [v108763, w332491, hi]
  refine ⟨i, ?_, ?_, ?_⟩
  · intro j hj w
    by_contra h
    have hj' : v108763 col j = ({j' | col j' = col j} : Finset (Fin (d + 2))) := rfl
    rw [hj'] at h
    exact hj ((huniq (col j) (hT j) w h).1.trans hi.symm)
  · rw [w150941]
    refine w530535 hN hB hW hBC hr w573381 B u₀ ?_ hnc ?_
    · rw [w312141 hW ε B (M · t₀) w860498 u₀, w407711, zpow_natCast]
    · intro w hw
      have h0 := (w595140 hW hC hr w573381 B (M · t₀) w860498 w).2 (w005232 w hw)
      rw [w312141 hW ε B (M · t₀) w860498 w, h0, zpow_zero, w382289 hW]
  · rw [w150941]
    exact w770118 hW hC ε B u₀ w005232

end w439130.w705092.v256363
