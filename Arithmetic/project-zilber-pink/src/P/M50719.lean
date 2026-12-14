module

public import P.M85628

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def w909609 (F : v412880 P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, w614980 ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ ∑ j, Real.exp ((F.val (w156992 (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : v412880 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r s : ℝ}

theorem w562646 {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    w595371 (∑ j, t j) T = ∑ j, w595371 (t j) T := by
  funext z; simp [w595371, sum_mul]

namespace w909609

theorem v131655 {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ)
    (h : ∀ j, w614980 ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (w156992 (t j) y) - m j) / G) ≤ Real.exp (r / G)) :
    w909609 F ℓ G y (∑ j, t j) r := by
  let e := Fintype.equivFin ι
  exact ⟨_, fun k => t (e.symm k), fun k => m (e.symm k), fun k => h _,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans_le hr⟩

theorem v665726 (r : ℝ) : w909609 F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp,
    by rw [Fin.sum_univ_zero]; exact (Real.exp_pos _).le⟩

theorem v565515 {m : ℤ} (h : w614980 ℓ m S) : w909609 F ℓ G y S (F.val (w156992 S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem w386860 (S : (∀ v, X v) → ℚ) : ∃ r, w909609 F ℓ G y S r := by
  obtain ⟨m, hm⟩ := w729974 (ℓ := ℓ) S
  exact ⟨_, v565515 hm⟩

theorem v078602 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ}
    (h : ∀ i, w909609 F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : w909609 F ℓ G y (∑ i, x i) r := by
  choose J t m ht hx hw using h
  rw [sum_congr rfl fun i _ => hx i, ← Fintype.sum_sigma']
  exact v131655 _ _ (fun p => ht p.1 p.2)
    (by rw [Fintype.sum_sigma]; exact (sum_le_sum fun i _ => hw i).trans hr)

variable (w736210 : 0 < G)
include w736210

theorem mono (h : w909609 F ℓ G y S r) (hr : r ≤ s) : w909609 F ℓ G y S s := by
  obtain ⟨J, t, m, ht, hS, hle⟩ := h
  exact ⟨J, t, m, ht, hS, hle.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr w736210.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ)
    (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, w614980 ℓ m t → w614980 ℓ (m + k) (L t))
    (hc : ∀ t, F.val (w156992 (L t) y) ≤ F.val (w156992 t y) + c) (h : w909609 F ℓ G y T r) :
    w909609 F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (ht j), hL J t, ?_⟩
  calc _ ≤ ∑ j, Real.exp ((F.val (w156992 (t j) y) - m j) / G) * Real.exp ((c - k) / G) :=
        sum_le_sum fun j _ => by
          rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
          exact div_le_div_of_nonneg_right (by push_cast; linarith [hc (t j)]) w736210.le
    _ ≤ _ := by
        rw [← sum_mul, add_div, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le

theorem w925159 (h : w356815 S T) (hT : w909609 F ℓ G y T r) : w909609 F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  have := hT.map w736210 (w488702 fun v a b => (A v a b : ℚ)) (fun J t => w776273 _ _ _) (k := 0)
    (c := 0) (fun m t h => by rw [add_zero]; exact h.w488702 A)
    fun t => by rw [add_zero]; exact F.v163401 (w356815.v163401 ⟨A, fun _ => rfl⟩) y
  rwa [Int.cast_zero, sub_zero, add_zero, ← funext hA] at this

theorem smul (c : ℚ) (h : w909609 F ℓ G y S r) : w909609 F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact v665726 _
  have := h.map w736210 (fun t => c • t) (fun _ _ => smul_sum ..) (k := padicValRat ℓ c) (c := 0)
    (fun m t h => h.smul c) fun t => (F.smul hc t y).trans_le (le_add_of_nonneg_right le_rfl)
  rwa [zero_sub, ← sub_eq_add_neg] at this

protected theorem w595371 (hS : w909609 F ℓ G y S r) (hT : w909609 F ℓ G y T s) :
    w909609 F ℓ G y (w595371 S T) (r + s) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := hS
  rw [w562646]
  refine w909609.v078602 (fun j => hT.map w736210 (w595371 (t j))
    (fun _ u => funext fun z => by simp [w595371, Finset.sum_apply, mul_sum]) (k := m j)
    (c := F.val (w156992 (t j) y)) (fun m' u h => by rw [add_comm]; exact (ht j).w595371 h)
    fun u => (F.v904578 _ _ y).trans_eq (add_comm _ _)) ?_
  simp only [add_div, Real.exp_add, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem w583869 (h : ∀ x, S x = 1) : w909609 F ℓ G y S 0 := by
  have h1 := v565515 (F := F) (ℓ := ℓ) (G := G) (y := y)
    (w614980.v847335 (fun _ => ⟨1, by simp [w857491]⟩ : Integral (w857491 0 S)))
  rw [F.pow, Nat.cast_zero, zero_mul, Int.cast_zero, sub_zero] at h1
  exact h1.w925159 w736210 (w356815.sub' (fun _ a _ => a) fun x => by simp [w857491, h x])

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ}
    (h : ∀ i, w909609 F ℓ G y (T i) (r i)) :
    w909609 F ℓ G y (w127807 T) (∑ i, r i) := by
  have key (s : Finset ι) :
      w909609 F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact w583869 w736210 fun _ => prod_empty
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact ((h j).w595371 w736210 ih).w925159 w736210 (w356815.sub' (fun v a => (a j, a)) fun x => by
        rw [prod_insert hj]; rfl)
  exact key univ

protected theorem w857491 (h : w909609 F ℓ G y S r) (n : ℕ) : w909609 F ℓ G y (w857491 n S) (n * r) := by
  have := w909609.w127807 w736210 (X := fun _ : Fin n => X) fun _ => h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem w124557 (h : w909609 F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  obtain ⟨j, hj⟩ := w519632 ht hx
  have h1 := (single_le_sum (fun i _ => (Real.exp_pos ((F.val (w156992 (t i) y) - m i) / G)).le)
    (mem_univ j)).trans hr
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right w736210] at h1
  have h2 := F.v479103 (w156992 (t j) y)
  have h3 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith

end w909609

section w353121
variable (w736210 : 0 < G)
include w736210

private theorem w864075 {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hm : ∀ j, w614980 ℓ (m j) (t j)) (h0 : ∑ j, t j ≠ 0) :
    w909609 F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (w156992 (t j) y) - m j) / G))) := by
  obtain ⟨j, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ w736210.ne',
    Real.exp_log (sum_pos (fun i _ => Real.exp_pos _) ⟨j, mem_univ j⟩)]

theorem w909609.w567185 (h : w909609 F ℓ G y S r) (h0 : S ≠ 0) : w031738 F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, ht, hS, hr⟩ := h
  let e := Fintype.equivFin {j // t j ≠ 0}
  have key {M : Type} [AddCommMonoid M] (f : Fin J → M) :
      ∑ i, f (e.symm i) = ∑ j ∈ univ.filter (fun j => t j ≠ 0), f j :=
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (sum_subtype _ (by simp) f).symm
  have hpos : 0 < ∑ i, Real.exp ((F.val (w156992 (t (e.symm i)) y) - m (e.symm i)) / G) := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hS ▸ h0 : ∑ j, t j ≠ 0)
    exact sum_pos (fun i _ => Real.exp_pos _) ⟨e ⟨j, hj⟩, mem_univ _⟩
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
    ⟨_, fun i => t (e.symm i), fun i => m (e.symm i), fun i => ⟨(e.symm i).2, ht _⟩, hS.trans ?_,
      rfl⟩ ?_
  · rintro _ ⟨J', t', m', ht', rfl, rfl⟩
    exact (w864075 w736210 (fun j => (ht' j).2) h0).w124557 w736210 hx
  · rw [key t, sum_filter_ne_zero]
  · rw [mul_comm G, ← le_div_iff₀ w736210, Real.log_le_iff_le_exp hpos,
      key fun j => Real.exp ((F.val (w156992 (t j) y) - m j) / G)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => (Real.exp_pos _).le).trans hr

theorem w646986 (h0 : S ≠ 0) (h : w031738 F ℓ G S y < r) : w909609 F ℓ G y S r := by
  obtain ⟨m, hm⟩ := w729974 (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m', ht, rfl, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m, fun _ => ⟨h0, hm⟩, by simp, rfl⟩) h
  exact (w864075 w736210 (fun j => (ht j).2) h0).mono w736210 ha.le

end w353121
end w357961.v174784
