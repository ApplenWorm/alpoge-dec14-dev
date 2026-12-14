module
public import P.M14627
public import Q.M54411

@[expose] public section

noncomputable section
namespace w439130.w966260.v052606
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w799217 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : w548559.w582300.Z m w) :
    w548559.w582300.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def w656681 (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | w548559.w582300.Z n w}
  add_mem' hx hy := (w548559.v463352.w394201 hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def w401175 [CharP S p] : w548559.w560912 (WittVector p S) where
  F x := w656681 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := w799217 (by omega) (w548559.w582300.Z.mul ha hb)

theorem w595635 [CharP S p] : Monotone (w401175 p S).F :=
  fun _ _ hxy _ hw => w799217 (by omega) hw

theorem w919672 {n : ℕ} (x y : WittVector p S) (hy : w548559.w582300.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have w996693 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : w548559.w582300.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [w996693, if_neg (not_not.2 hl)]
  have hs := w548559.v463352.w394201 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [w996693, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, w996693, w996693, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem w931586 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, w548559.w582300.Z n (f i)) :
    w548559.w582300.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := w548559.v463352.w394201 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem w200604 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : w548559.w582300.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem w045571 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => w548559.v463352.v159054 j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => w548559.v463352.v159054 j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact w548559.v463352.w189529 j (a i)
  exact w548559.w763967.1 h 0 (Nat.zero_le j)

theorem w539793 (a : WittVector p S) (j : ℕ) :
    w548559.w582300.Z (j + 1) (a - w548559.v463352.v159054 j a) ∧ (a - w548559.v463352.v159054 j a).coeff (j + 1) = a.coeff (j + 1) := by
  have w996693 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have w592256 : w548559.v463352.v159054 j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [w996693]
    simp [w548559.v463352.v159054]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - w548559.v463352.v159054 j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [w592256]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [w996693, if_neg (by omega)]
  · rw [w996693, if_pos (by omega)]

end w439130.w966260.v052606

open MvPolynomial w439130.w966260.v052606 in
theorem w439130.w966260.v052606.w457012 : ∀ (p : ℕ) [Fact p.Prime], w439130.w966260.v052606.w914589 p := by
  intro p _
  unfold w439130.w966260.v052606.w914589 w439130.w966260.v052606.w568536
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => w548559.v463352.v159054 j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have w512847 : ∀ i, w548559.w582300.Z (j + 1) (h i) := fun i => (w539793 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (w401175 p S) 0 (j + 1) P.totalDegree t h P w595635
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      w799217 (by simp) (w512847 i)⟩) le_rfl).2
  have w321072 : t + h = a := by funext i; simp [hh]
  rw [w321072] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have w751257 : w548559.w582300.Z (j + 2) R := w799217 (by simp; omega) hT'
  have w220495 : ∀ i ∈ (Finset.univ : Finset σ), w548559.w582300.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => w799217 (by simp) (w548559.w582300.Z.mul (i := 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) (w512847 i))
  have hsum := w931586 Finset.univ _ (j + 1) w220495
  have hY := w548559.v463352.w394201 hsum.1 (w799217 (by omega) w751257)
  have w188036 : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [w188036, w919672 _ _ hY.1, hY.2, hsum.2, w751257 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w200604 _ _ (w512847 i), ht, w045571, (w539793 (a i) j).2]
