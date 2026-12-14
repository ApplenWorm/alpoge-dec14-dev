module
public import P.M04412
public import P.M43471
public import P.M81379

public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w439130.V.v756704 w439130.V.v756704.w054419
open w439130.w966260.Core (v827334)
open Fintype (card)

section w991617
open MvPolynomial w439130.w966260.w930355
variable {σ τ : Type}

private def w854829 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  ∑ k ∈ q.support, w526300 (q.coeff k)

private def w393091 (n : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ n ∧ (∀ k, (q.coeff k).totalDegree ≤ n) ∧ w854829 q ≤ 2 ^ n

private theorem w043778 {q : Polynomial (MvPolynomial σ ℤ)} {S : Finset ℕ}
    (h : q.support ⊆ S) : w854829 q = ∑ k ∈ S, w526300 (q.coeff k) :=
  Finset.sum_subset h fun k _ hk => by rw [Polynomial.notMem_support_iff.1 hk, w802252]

private theorem w122925 (p q : Polynomial (MvPolynomial σ ℤ)) :
    w854829 (p + q) ≤ w854829 p + w854829 q := by
  classical
  rw [w043778 (Polynomial.support_add (p := p) (q := q)),
    w043778 (Finset.subset_union_left (s₂ := q.support)),
    w043778 (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact w187810 _ _

private theorem w560485 {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    w854829 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w854829 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w854829]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w122925 _ _).trans (Nat.add_le_add_left ih _)

private theorem w783119 (k : ℕ) (c : MvPolynomial σ ℤ) :
    w854829 (Polynomial.monomial k c) = w526300 c := by
  rw [w043778 (Polynomial.support_monomial_subset k c), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem w831225 (p q : Polynomial (MvPolynomial σ ℤ)) :
    w854829 (p * q) ≤ w854829 p * w854829 q := by
  calc w854829 (p * q)
      = w854829 (∑ i ∈ p.support, ∑ j ∈ q.support,
          Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := by
        congr 1
        conv_lhs => rw [p.as_sum_support, q.as_sum_support]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, w526300 (p.coeff i) * w526300 (q.coeff j) :=
        (w560485 _ _).trans <| Finset.sum_le_sum fun i _ =>
          (w560485 _ _).trans <| Finset.sum_le_sum fun j _ =>
            (w783119 _ _).trans_le (w748342 _ _)
    _ = w854829 p * w854829 q := by rw [w854829, w854829, Finset.sum_mul_sum]

private theorem w097468 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    w526300 (rename f P) ≤ w526300 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w856059 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [rename_monomial, w289370]

private theorem w586498 {m n : ℕ} {P : MvPolynomial σ ℤ} (h : m ≤ n)
    (hP : v992012 m P) :
    v992012 n P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w248387 {m n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 m P)
    (hQ : v992012 n Q) :
    v992012 (m + n) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem w266155 {n : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 n P) (k : ℕ) :
    v992012 (k * n) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w248387 ih hP

private theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (w289370 (Finsupp.single i 1) 1).trans_le (by norm_num)⟩

private theorem w903527 {n : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ}
    (hP : v992012 n P) :
    v992012 n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (w097468 f P).trans hP.2⟩

private theorem w140772 {m n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : m ≤ n)
    (hq : w393091 m q) : w393091 n q :=
  ⟨hq.1.trans h, fun k => (hq.2.1 k).trans h, hq.2.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w394549 {m n : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)}
    (hp : w393091 m p) (hq : w393091 n q) : w393091 (m + n) (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun k => ?_,
    (w831225 p q).trans (by rw [pow_add]; exact Nat.mul_le_mul hp.2.2 hq.2.2)⟩
  rw [Polynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp.2.1 _) (hq.2.1 _)))

private theorem w944016 : w393091 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_one]; split_ifs <;> simp
  · rw [← Polynomial.monomial_zero_one, w783119, w775602]; simp

private theorem w300003 {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (hq : w393091 n q)
    (k : ℕ) :
    w393091 (k * n) (q ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact w944016
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w394549 ih hq

private theorem w803502 {n : ℕ} {c : MvPolynomial σ ℤ} (hc : v992012 n c) :
    w393091 n (Polynomial.C c) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hc.1
    · simp
  · rw [← Polynomial.monomial_zero_left, w783119]; exact hc.2

private theorem w525251 {n : ℕ} (f : σ → τ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : w393091 n q) :
    w393091 n (q.map (rename f).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans hq.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (totalDegree_rename_le f _).trans (hq.2.1 k)
  · rw [w043778 (Polynomial.support_map_subset _ q)]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hq.2.2
    rw [Polynomial.coeff_map]; exact w097468 f _

private theorem w826119 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) :
    w393091 (2 * g) q := by
  refine ⟨hq.1.trans (by omega), fun k => (hq.2 k).1.trans (by omega), ?_⟩
  rw [w043778 (Polynomial.supp_subset_range_natDegree_succ.trans
    (Finset.range_subset_range.2 (Nat.succ_le_succ hq.1)))]
  calc ∑ k ∈ Finset.range (g + 1), w526300 (q.coeff k)
      ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (hq.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem w577781 {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w393091 n q) :
    w596923 n q := by
  refine ⟨hq.1, fun k => ⟨hq.2.1 k, le_trans ?_ hq.2.2⟩⟩
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => w526300 (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk]
    exact (le_of_eq w802252).trans (Nat.zero_le _)

end w991617

section Cover
open MvPolynomial w439130.w966260.w930355
variable {γ Φ B : Type} {s : ℕ}

private theorem w392602 {g : ℕ} (𝓜 : v827334 γ s Φ B) (w298783 : ∀ f, w596923 g (𝓜.el f))
    (f : Φ) :
    w393091 (2 * g) (w745937 𝓜 f) :=
  w525251 _ (w826119 (w298783 f))

private theorem w944748 {g m : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hdl : v992012 g dl) (a b k : ℕ) (j : Bool) (z : ℤ)
    {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)}
    (hP : w393091 m P) :
    w393091 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m)
      (w136368 dl a b k j z P) :=
  w394549 (w803502 (w248387 (w248387 (w266155 (w903527 _ hdl) _)
    (w266155 (w721313 _) _)) (w266155 (w721313 _) _))) hP

private theorem w684315 {g a b k m : ℕ} {z : ℤ} (ha : a ≤ g + 2)
    (hb : b ≤ g * (g * g + g)) (hz : z ≤ 2 * g + 1) (hm : m ≤ 2 * g * g + 4 * g) :
    (a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m ≤ 8 * (g + 2) ^ 3 := by
  have h1 : (a - k) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have h2 : ((b : ℤ) + 1 + z).toNat ≤ b + 2 * g + 2 := by omega
  nlinarith

private theorem w578595 {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) {g : ℕ}
    (hs : s ≤ g) (hφ : card φ ≤ g) (hκ : ∀ f, w216022 g (κ f)) : w942959 κ ≤ g * (g * g + g) :=
  calc w942959 κ ≤ ∑ _f : φ, (s * g + g) := Finset.sum_le_sum fun f _ => Nat.add_le_add
        ((Finset.sum_le_sum fun i _ => (hκ f).1 i).trans (by simp))
        ((Nat.le_add_left _ _).trans (hκ f).2)
    _ = card φ * (s * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul hφ (by gcongr)

private theorem w280585 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    8 * (g + 2) ^ 3 ≤ G' g := by
  obtain ⟨⟨hmono, w462571⟩, w571671⟩ := hG
  have w547274 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (w462571 b))
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (w462571 g)
  have hx2 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc : (g + 2) ^ 3 ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by nlinarith) 3
  have w376869 : 8 ≤ (G g + 2) ^ 3 :=
    (Nat.pow_le_pow_left (show 2 ≤ G g + 2 by omega) 3).trans' (by norm_num)
  calc 8 * (g + 2) ^ 3 ≤ (G g + 2) ^ 3 * (G g + 2) ^ 3 := Nat.mul_le_mul w376869 hc
    _ = (G g + 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[2] g := w462571 _
    _ ≤ G^[99] g := hmono.monotone_iterate_of_le_map (w547274 g) (by norm_num)
    _ ≤ G' g := w571671 g

private theorem w846640 {G G' : ℕ → ℕ} (hG : Lift G G') {γ Φ B : Type} [Fintype γ]
    [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : v827334 γ s Φ B) {φ : Type} [Fintype φ]
    (κ : φ → v943885 Φ B s) {l D g : ℕ}
    (w989108 : w674945 g 𝓜) (hg : l + D + card φ ≤ g) (hκ : ∀ f, w216022 g (κ f)) :
    w420545 (G' g) (v738330 𝓜 κ l D) := by
  obtain ⟨hcard, hdl, hW, w298783, -⟩ := w989108
  have hb := w578595 κ (by omega) (by omega) hκ
  have hM := w280585 hG g
  have hsize : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)},
      w393091 (8 * (g + 2) ^ 3) q → w596923 (G' g) q := fun hq =>
    w577781 (w140772 hM hq)
  have w785962 := w392602 𝓜 w298783
  refine ⟨?_, ?_, fun f i => hsize ?_, fun f => hsize ?_⟩
  · refine w586498 ?_ (w248387 (w266155 (w903527 _ hdl) _)
      (w266155 (w248387 (w721313 _) (w721313 _)) _))
    have : (l + D + 2) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · exact w577781 (w140772 (by nlinarith)
      (w525251 _ (w826119 hW)))
  · have he := (hκ f).1
    have hε := (hκ f).2
    rcases i with (_ | g') | (_ | i) | i
    · exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 1 _ 0 (w785962 _))
    · exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 2 _ 0 (w394549 (w785962 _) (w785962 _)))
    · exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 0 _ 1 w944016)
    · have := he i
      exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 1 _ (-(κ f).e i) (w785962 _))
    · have := he i
      exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 1 _ ((κ f).e i + (κ f).ε) (w785962 _))
  · have hm : l * (2 * g) + D * (2 * g) ≤ 2 * g * g + 4 * g := by nlinarith
    exact w140772 (w684315 (by omega) hb (by omega) hm)
      (w944748 hdl _ _ (l + D) _ (-((κ f).N : ℤ))
        (w394549 (w300003 (w785962 _) l) (w300003 (w785962         _) D)))

end Cover

section Properties
open w357961.w560388.w846893
variable {γ Φ B : Type} {s : ℕ}

private theorem w708964 (𝓜 : v827334 γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s)
    (l D : ℕ) :
    (∀ I, w072041 𝓜 I → (v738330 𝓜 κ l D).v961944 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p)) (f : φ) Q R,
      (κ f).w042895 𝓜 l D p n c Q R → (v738330 𝓜 κ l D).w042895 p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F)
      (u : Bool → Fˣ), w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 →
      (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      w021680 c x (v738330 𝓜 κ l D).D ≠ 0 ∧ w930919 c x ϑ (v738330 𝓜 κ l D).W = 0 ∧
        (∀ f i, w930919 c x ϑ ((v738330 𝓜 κ l D).z f i) / w021680 c x (v738330 𝓜 κ l D).D =
          (κ f).w719260 𝓜 v u i) ∧
        ∀ f, w930919 c x ϑ ((v738330 𝓜 κ l D).β f) / w021680 c x (v738330 𝓜 κ l D).D =
          (κ f).w464261 𝓜 l D v u := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : w021680 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      change w021680 c x (v198511 _ _ _) = 0
      rw [w727557, h, zero_pow (by omega), zero_mul])
    have hW' : w930919 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← w073878]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (w021680 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * w930919 c (x ∘ Sum.inl) Θ (𝓜.el f)) hc
      (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change w930919 c x Θ (Polynomial.derivative (𝓜.W.map w354809)) ≠ 0
    rw [Polynomial.derivative_map, w073878]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW w512847 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
    have w575570 : IsUnit (w021680 c' x (v738330 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have w938349 := w575570
    change IsUnit (w021680 c' x (v198511 _ _ _)) at w938349
    rw [w727557, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at w938349
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := w938349
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * w930919 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have w573381 : ∀ f, w021680 c' (x ∘ Sum.inl) 𝓜.dl * v f = w930919 c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : w930919 c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← w073878]; exact hW
    have hZ' : Z = (κ f).w719260 𝓜 v u := funext fun i => w575570.mul_left_cancel ((w512847 i).trans
      (w114823 𝓜 w573381 u hx (κ f) (by omega) (w127123 κ f) i))
    have hβ' : β = (κ f).w464261 𝓜 l D v u := w575570.mul_left_cancel (hβ.trans
      (w040031 𝓜 w573381 u hx (κ f) (by omega) (w322750 κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' w573381
  · intro F _ c t ϑ v u hdl hW w573381 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, w021680 c (x ∘ Sum.inl) 𝓜.dl * v f =
        w930919 c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact w573381
    have hD : w021680 c x (v738330 𝓜 κ l D).D ≠ 0 := by
      change w021680 c x (v198511 _ _ _) ≠ 0
      rw [w727557, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change w930919 c x ϑ (𝓜.W.map w354809) = 0
      rw [w073878]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact w114823 𝓜 hv' u hx (κ f) (by omega) (w127123 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact w040031 𝓜 hv' u hx (κ f) (by omega) (w322750 κ f)

end Properties

theorem w783495 : w324776 := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 φ _ κ l D g w989108 hg hκ
  exact ⟨v738330 𝓜 κ l D, w846640 hG 𝓜 κ w989108 hg hκ, w708964 𝓜 κ l D⟩

end w439130.V.w618655.v477383
