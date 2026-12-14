import P.M55994
import P.M55419
import P.M24375
import P.M16607
import P.M68868

namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V.v817492 w439130.w966260.v052606 w548559
open w439130.w966260.v542217 (w007973 w092630)
open Fintype (card)

private lemma w741694 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have w728137 : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma w286128 {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma w955726 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma w851657 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n d : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) (hf : ∀ i, (f i).totalDegree ≤ d) :
    (w367982 (p := p) f).totalDegree ≤ n * d := by
  unfold w367982
  exact (w955726 _ _).trans
    (w741694 _ _ fun i j => (w286128 _ _).trans (hf i))

private lemma w192895 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n δ : ℕ}
    (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ) (i : Fin n) : (w915254 e ρ i).totalDegree ≤ 2 ^ δ := by
  unfold w915254
  rcases e.symm i with s | k
  · simp only [Sum.elim_inl, totalDegree_X]
    exact Nat.one_le_two_pow
  · simp only [Sum.elim_inr]
    exact (totalDegree_rename_le _ _).trans (hρ k)

private lemma w664273 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) (i : Fin n) :
    (w000635 (p := p) (K := K) hn a i).totalDegree ≤ 1 := by
  unfold w000635
  split_ifs
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private noncomputable def w756936 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n B : ℕ}
    (hn : 0 < n) (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K)
  | none => w915254 e ρ
  | some a => w000635 hn fun i => (a i : ℕ) + 1

private lemma w282802 {n g l y : ℕ} (hn : 0 < n) (hg : n ≤ g) (w352298 : y + 4 ≤ l) :
    n * (l + 10 * g + 10 + 1) ≤ (l + g * (10 * g + 15 + y)) + (n - 1) * (l - y - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, l = t + y + 4 := ⟨l - y - 4, by omega⟩
  subst ht
  rw [show t + y + 4 - y - 4 = t by omega]
  nlinarith

theorem w583127 : w409890 := by
  intro w807069 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y B hν hg hρ hp hB w352298 hy
  set n := card (σ ⊕ ν) with w910356
  set e := Fintype.equivFin (σ ⊕ ν)
  have hn : 0 < n := by
    rw [w910356, Fintype.card_sum]
    omega
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  let sys : Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K) :=
    w756936 hn e ρ
  have w317217 : ∀ o i, (sys o i).totalDegree ≤ 2 ^ δ := by
    rintro (_ | a) i
    · exact w192895 e ρ hρ i
    · exact (w664273 (p := p) (K := K) hn (fun i => (a i : ℕ) + 1) i).trans
        Nat.one_le_two_pow
  choose η hη using fun o => hinv p K n (2 ^ l) (2 ^ δ) (sys o) (w317217 o)
  have hΔ : ∀ o, (w367982 (p := p) (sys o)).totalDegree ≤ n * 2 ^ δ :=
    fun o => w851657 _ (w317217 o)
  have w080981 := w891858 g δ l y n B hg hB (by nlinarith)
  have w332771 : Fintype.card (Option (Fin n → Fin B)) = B ^ n + 1 := by
    simp [Fintype.card_option]
  obtain ⟨q, w190203, hc, ht, hw, w765200, hk⟩ := w090849 p K w807069 n l y g (2 ^ δ)
    (Option (Fin n → Fin B)) (fun o => w367982 (p := p) (sys o)) η
    (fun o v => (hη o).1 v) hΔ hn hg hp (by rw [w332771]; exact w080981)
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (w125640 p i) b ≤ D * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨w124366 p K e (2 ^ l) D q, ⟨w887920 p K _ _ e _ _ q ht' w190203,
    w569758 p K _ _ e _ _ q hc ht',
    w936222 p K σ ν ρ l y _ _ e (η none) (hη none).2 q ht' hw (hk none), ?_⟩,
    ?_, ?_⟩
  · exact w868579 p K ⟨w439130.w966260.w738162.w489867 p K w439130.w966260.w738162.w808530,
      w439130.w966260.w738162.w726493 p K (w439130.w966260.w738162.w370617 p) w439130.w966260.w738162.w808530,
      w439130.w966260.w738162.w338110 p K (w439130.w966260.w738162.w370617 p) w439130.w966260.w738162.w808530⟩
      _ e l g _ _ _ q hg (by omega)
      (le_trans hg (by rw [hW, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
      hc ht' hw w765200
  · exact w834770 p K σ ν ρ g δ l y e (η none) (hη none).2
      (fun v => (hη none).1 v) hg hρ q hc hw (hk none)
  · intro a ha
    have hpos : ∀ i, 0 < a (e.symm i) := fun i => (ha _).1
    let a' : Fin n → Fin B := fun i => ⟨a (e.symm i) - 1, by have := ha (e.symm i); omega⟩
    have ha' : (fun i => ((a' i : ℕ) + 1)) = a ∘ e.symm := by
      funext i
      simp only [a', Function.comp_apply]
      have := hpos i
      omega
    have w619238 : sys (some a') = w000635 hn (a ∘ e.symm) := by
      simp only [sys, w756936]
      rw [ha']
    have hp2 : 2 ^ l < p := by have := Nat.one_le_two_pow (n := l); omega
    have ha0 : (a (e.symm ⟨0, hn⟩) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hdvd
      have h1 := (ha (e.symm ⟨0, hn⟩)).1
      have h2 := (ha (e.symm ⟨0, hn⟩)).2
      have := Nat.le_of_dvd h1 hdvd
      omega
    intro I hI
    have key := w040974 p K (σ ⊕ ν) hn e (2 ^ l) D
      (W * p ^ 2 ^ l) (l - y - 4) a ha0 (η (some a'))
      (by intro A _ _ x v; have := (hη (some a')).2 A x v; rwa [w619238] at this) q hc ht' hw
      (by
        intro b hb
        have := hk (some a') b
        rw [w619238] at this
        refine this ?_
        obtain ⟨i, hi⟩ := hb
        refine ⟨i, ?_⟩
        have : (l - y - 4) * p ^ 2 ^ l + (y + 4) * p ^ 2 ^ l = l * p ^ 2 ^ l := by
          rw [← add_mul]; congr 1; omega
        omega) I hI
    have hnum := w282802 hn hg w352298
    have h2 := Nat.mul_le_mul_right (p ^ 2 ^ l) hnum
    calc w731930 p I () ≤ n * ((D + 1) * p ^ 2 ^ l) - (n - 1) * ((l - y - 4) * p ^ 2 ^ l) := by omega
      _ ≤ (l + g * (10 * g + 15 + y)) * p ^ 2 ^ l := by
        rw [← mul_assoc, ← mul_assoc, Nat.sub_le_iff_le_add]
        rw [add_mul] at h2
        simpa [hD, mul_comm, mul_assoc, mul_left_comm] using h2

end w439130.w078010
