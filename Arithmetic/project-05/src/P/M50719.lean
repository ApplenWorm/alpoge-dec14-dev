module

public import P.M85628

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def w909609 (F : v412880 P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, w614980 ℓ (m j) (t j)) ∧ T = ∑ j, t j ∧
    ∑ j, Real.exp ((F.val (w156992 (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : v412880 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s : ℝ}

theorem w312336 {ι : Type} [Fintype ι] (S : (∀ v, X v) → ℚ) (t : ι → (∀ v, Y v) → ℚ) :
    w595371 S (∑ j, t j) = ∑ j, w595371 S (t j) := funext fun z => by simp [w595371, mul_sum]

theorem w562646 {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    w595371 (∑ j, t j) T = ∑ j, w595371 (t j) T := funext fun z => by simp [w595371, sum_mul]

namespace w909609

theorem v131655 {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ) (h : ∀ j, w614980 ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (w156992 (t j) y) - m j) / G) ≤ Real.exp (r / G)) : w909609 F ℓ G y (∑ j, t j) r := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun j => t (e j), fun j => m (e j), fun j => h _, (e.sum_comp t).symm,
    (e.sum_comp fun j => Real.exp ((F.val (w156992 (t j) y) - m j) / G)).trans_le hr⟩

theorem v665726 (r : ℝ) : w909609 F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simpa using (Real.exp_pos _).le⟩

theorem v565515 {m : ℤ} (h : w614980 ℓ m S) : w909609 F ℓ G y S (F.val (w156992 S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem w386860 (S : (∀ v, X v) → ℚ) : ∃ r, w909609 F ℓ G y S r :=
  let ⟨_, hm⟩ := w729974 (ℓ := ℓ) S
  ⟨_, v565515 hm⟩

theorem v078602 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ} (h : ∀ i, w909609 F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : w909609 F ℓ G y (∑ i, x i) r := by
  choose J t m hm ht hw using h
  have hx : ∑ i, x i = ∑ p : Σ i, Fin (J i), t p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ht i
  rw [hx]
  refine v131655 _ (fun p => m p.1 p.2) (fun p => hm _ _) (le_trans ?_ hr)
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun i _ => hw i

variable (w736210 : 0 < G)
include w736210

theorem mono (h : w909609 F ℓ G y S r) (hr : r ≤ s) : w909609 F ℓ G y S s :=
  let ⟨J, t, m, hm, ht, hw⟩ := h
  ⟨J, t, m, hm, ht, hw.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr w736210.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ) (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, w614980 ℓ m t → w614980 ℓ (m + k) (L t))
    (hc : ∀ t, F.val (w156992 (L t) y) ≤ F.val (w156992 t y) + c) (h : w909609 F ℓ G y T r) :
    w909609 F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (hm j), hL J t, ?_⟩
  rw [add_div, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ w736210.le
  push_cast
  linarith [hc (t j)]

theorem w925159 (h : w356815 S T) (hT : w909609 F ℓ G y T r) : w909609 F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  rw [show S = w488702 (fun v a b => (A v a b : ℚ)) T from funext hA]
  simpa using hT.map w736210 (w488702 fun v a b => (A v a b : ℚ)) (fun _ => w776273 _ _) (k := 0) (c := 0)
    (fun m t h => by simpa using h.w488702 A) fun t => by simpa using F.v163401 ⟨_, fun _ => rfl⟩ y

theorem smul (c : ℚ) (h : w909609 F ℓ G y S r) : w909609 F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simpa [hc] using v665726 r
  simpa [sub_eq_add_neg] using h.map w736210 (c • ·) (fun _ _ => smul_sum) (c := 0) (fun m t h => h.smul c)
    fun t => by simp [F.smul hc]

protected theorem w595371 (hS : w909609 F ℓ G y S r) (hT : w909609 F ℓ G y T s) : w909609 F ℓ G y (w595371 S T) (r + s) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := hS
  rw [w562646]
  refine v078602 (w := fun j => s + (F.val (w156992 (t j) y) - m j)) (fun j => ?_) ?_
  · exact hT.map w736210 (w595371 (t j)) (fun _ => w312336 _) (fun k u hu => add_comm (m j) k ▸ (hm j).w595371 hu)
      fun u => (F.v904578 _ _ y).trans_eq (add_comm _ _)
  · simp only [add_div, Real.exp_add, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem w583869 (h : ∀ x, S x = 1) : w909609 F ℓ G y S 0 := by
  have h1 : w909609 F ℓ G y (w857491 0 S) 0 := by
    simpa [F.pow] using v565515 (F := F) (G := G) (y := y)
      (w614980.v847335 (ℓ := ℓ) (S := w857491 0 S) fun _ => ⟨1, by simp [w857491]⟩)
  exact h1.w925159 w736210 (w356815.sub' (fun _ _ => Fin.elim0) fun x => by simp [h, w857491])

private theorem w983708 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, w909609 F ℓ G y (T i) (r i)) (s : Finset ι) :
    w909609 F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact w583869 w736210 fun _ => prod_empty
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((h j).w595371 w736210 ih).w925159 w736210 (w356815.sub' (fun _ x => (x j, x)) fun z => prod_insert hj)

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, w909609 F ℓ G y (T i) (r i)) :
    w909609 F ℓ G y (w127807 T) (∑ i, r i) := w983708 w736210 h univ

protected theorem w857491 (h : w909609 F ℓ G y S r) (n : ℕ) : w909609 F ℓ G y (w857491 n S) (n * r) := by
  simpa [w591188] using w909609.w127807 w736210 (X := fun _ : Fin n => X) fun _ => h

theorem w124557 (h : w909609 F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) : -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  obtain ⟨j, hj⟩ := w519632 hm hx
  have h1 := (single_le_sum (f := fun j => Real.exp ((F.val (w156992 (t j) y) - m j) / G))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hw
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right w736210] at h1
  have h2 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.v479103 (w156992 (t j) y)]

end w909609

section w353121
variable (w736210 : 0 < G)
include w736210

private theorem w864075 {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ} (hm : ∀ j, w614980 ℓ (m j) (t j))
    (h0 : ∑ j, t j ≠ 0) :
    w909609 F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (w156992 (t j) y) - m j) / G))) := by
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ w736210.ne', Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩)]

theorem w909609.w567185 (h : w909609 F ℓ G y S r) (h0 : S ≠ 0) : w031738 F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  set s : Finset (Fin J) := {j | t j ≠ 0} with hs
  let e : Fin s.card → Fin J := s.orderEmbOfFin rfl
  have hsum {M : Type} [AddCommMonoid M] (f : Fin J → M) : ∑ j, f (e j) = ∑ j ∈ s, f j := by
    rw [← sum_coe_sort s, ← (s.orderIsoOfFin rfl).toEquiv.sum_comp]
    rfl
  refine csInf_le_of_le ⟨-(padicValRat ℓ ((∑ j, t j) x) : ℝ), ?_⟩
    ⟨_, fun j => t (e j), fun j => m (e j), fun j => ⟨?_, hm _⟩, ?_, rfl⟩ ?_
  · rintro _ ⟨J', t', m', hm', ht', rfl⟩
    rw [ht'] at hx h0 ⊢
    exact (w864075 w736210 (fun j => (hm' j).2) h0).w124557 w736210 hx
  · exact (mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  · rw [hsum, sum_filter_ne_zero]
  · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [hsum fun j => Real.exp ((F.val (w156992 (t j) y) - m j) / G), ← le_div_iff₀' w736210,
      Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa [hs] using hj⟩)]
    exact (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hw

theorem w646986 (h0 : S ≠ 0) (h : w031738 F ℓ G S y < r) : w909609 F ℓ G y S r := by
  obtain ⟨m₀, hm₀⟩ := w729974 (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m, hm, rfl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m₀, fun _ => ⟨h0, hm₀⟩, by simp, rfl⟩) h
  exact (w864075 w736210 (fun j => (hm j).2) h0).mono w736210 hlt.le

end w353121
end w357961.v174784
