import P.M76233

noncomputable section

namespace w403962.w957938
open WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private theorem w939005 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A}
    (h : w759676.w931022 m a b) : w759676.w931022 m (f.eval a) (f.eval b) := by
  rw [w572502] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

private theorem w059589 {j : ℕ} (θ t : WittVector p A) :
    w759676.w931022 j (θ + verschiebung^[j] t) θ := by
  have hz : w759676.w931022 j (verschiebung^[j] t) 0 := fun i hi => by
    rw [iterate_verschiebung_coeff_eq_zero _ hi, zero_coeff]
  rw [w572502] at hz ⊢
  rw [map_add, hz, map_zero, add_zero]

private theorem w808883 [CharP A p] (g : Polynomial (WittVector p A))
    {j : ℕ} (hj : 0 < j) {θ : WittVector p A} (h0 : w759676.w931022 j (g.eval θ) 0) (t :
        WittVector p A) :
    (g.eval (θ + verschiebung^[j] t)).coeff j =
      (g.eval θ).coeff j + t.coeff 0 * ((Polynomial.derivative g).eval θ).coeff 0 ^ p ^ j := by
  obtain ⟨k, hk⟩ := g.binomExpansion θ (verschiebung^[j] t)
  have hs := eq_iterate_verschiebung (x := g.eval θ) fun i hi => (h0 i hi).trans (zero_coeff _ _ _)
  have he : g.eval (θ + verschiebung^[j] t) = verschiebung^[j] ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) := by
    rw [hk, iterate_map_add, iterate_map_add, ← iterate_verschiebung_mul_left,
      ← iterate_verschiebung_mul_left, ← hs]
    ring
  have hc := iterate_verschiebung_coeff (p := p) ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) j 0
  rw [zero_add] at hc
  rw [he, hc]
  simp only [add_coeff_zero, mul_coeff_zero, iterate_frobenius_coeff, shift_coeff, add_zero,
    iterate_verschiebung_coeff_eq_zero _ hj, zero_mul, mul_zero,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

private def w495062 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) :
    WittVector p A :=
  θ + verschiebung^[j] (teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

private theorem w326559 [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A} (h0 : w759676.w931022 j (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    w759676.w931022 (j + 1) (g.eval (w495062 g j θ)) 0 ∧ w759676.w931022 j (w495062 g j θ)
        θ := by
  refine ⟨fun i hi => ?_, w059589 _ _⟩
  rcases Nat.lt_or_ge i j with hij | hij
  · exact w939005 g (w059589 _ _) i hij |>.trans (h0 i hij)
  · obtain rfl : i = j := by omega
    rw [w495062, w808883      g hj h0, teichmuller_coeff_zero, mul_assoc,
      ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, zero_coeff]
    ring

private def w151896 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) :
    ℕ → WittVector p A
  | 0 => θ
  | k + 1 => w495062 g (n + k) (w151896 g n θ k)

private theorem w900922 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A} (h0 : w759676.w931022 n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    w759676.w931022 (n + k) (g.eval (w151896 g n θ k)) 0 ∧ w759676.w931022 n (w151896 g n
        θ k) θ ∧
      ((Polynomial.derivative g).eval (w151896 g n θ k)).coeff 0 =
        ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := w326559 g (by omega) ih1 (ih3 ▸ hu)
    refine ⟨s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact w939005 _ (fun i hi => s2 i (by omega)) 0 one_pos

private theorem w694881 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ}
    (hn : 0 < n) {θ : WittVector p A} (h0 : w759676.w931022 n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ} (w794563 : k ≤ l) :
    w759676.w931022 (n + k) (w151896 g n θ l) (w151896 g n θ k) := by
  induction l, w794563 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l w794563 ih =>
    obtain ⟨h1, -, h3⟩ := w900922 g hn h0 hu l
    have s := (w326559 g (by omega) h1 (h3 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem w799978 : w775825 := by
  intro p _ A _ _ n g θ hn h0 hu
  set θ' : WittVector p A := WittVector.mk p fun i => (w151896 g n θ (i + 1)).coeff i
  have w425588 (m : ℕ) : w759676.w931022 (m + 1) θ' (w151896 g n θ (m + 1)) := fun i hi =>
    (w694881 g hn h0 hu (k := i + 1) (by omega) i (by omega)).symm
  refine ⟨θ', WittVector.ext fun i => ?_, fun i hi => ?_⟩
  · rw [w939005 g (w425588 i) i i.lt_succ_self, (w900922 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (w900922 g hn h0 hu (i + 1)).2.1 i hi

end w403962.w957938
