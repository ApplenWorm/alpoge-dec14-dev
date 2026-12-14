module

public import P.M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace w286801
variable {R : Type} [CommRing R] {M : w961244.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w654087 (A B C : M.tov747052.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (M.w668624 A B C) (M.w668624 C B A)

theorem w015167 {A B : M.tov747052.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B :=
  le_antisymm (M.strict (add_eq_zero.1 h).1) (M.strict (add_eq_zero.1 h).2)

scoped instance w215031 : EMetricSpace (M.tov747052.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [M.w616425, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := w654087
  eq_of_edist_eq_zero := w015167

theorem w162252 (A B : M.tov747052.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem w276056 (A B : M.tov747052.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem w678869 (A B : M.tov747052.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem w373976 {α : Type*} {l : Filter α} {A : α → M.tov747052.Sub ι} {B : M.tov747052.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, w162252]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem w505688 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.w668624 _ q.1 _).trans (add_le_add le_rfl (M.w668624 _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((w276056 _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((w678869 _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem w762143 {f : M.tov747052.Sub ι → M.tov747052.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem w579395 {μ : Type} [Fintype μ] {f : M.tov747052.Sub ι → M.tov747052.Sub κ → M.tov747052.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub κ => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

theorem v580623 (t : Matrix κ ι R) : Continuous (v747052.Sub.map (M := M.tov747052) t) :=
  w762143 (M.w112482 t)
theorem w089563 (t : Matrix κ ι R) : Continuous (v747052.Sub.v663963 (M := M.tov747052) t) :=
  w762143 (M.w623030 t)
theorem v590385 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => p.1 ⊓ p.2 :=
  w579395 M.w989939
theorem v088655 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => p.1 ⊔ p.2 :=
  w579395 M.w168318
theorem w629778 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub κ => p.1.w530411 p.2 :=
  w579395 fun A A' B B' => (M.w004905 A A' B B').le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.tov747052.Sub ι} {S S' : M.tov747052.Sub ι} {B : α → M.tov747052.Sub κ}
  {T : M.tov747052.Sub κ}
theorem w670453 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (w505688.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem v118089 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((v580623 t).tendsto S).comp h
theorem v349799 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).v663963 t) l (𝓝 (T.v663963 t)) := ((w089563 t).tendsto T).comp h
theorem v691101 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using (v590385.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem w484304 (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).w530411 (B x)) l (𝓝 (S.w530411 T)) := by
  simpa only [Function.comp_def] using (w629778.tendsto (S, T)).comp (h.prodMk_nhds h')
end Tendsto

theorem v826455 : IsClosed {p : M.tov747052.Sub ι × M.tov747052.Sub ι | p.1 ≤ p.2} := by
  have h : {p : M.tov747052.Sub ι × M.tov747052.Sub ι | p.1 ≤ p.2} = {p | M.rel p.1 p.2 = 0} :=
    Set.ext fun _ => ⟨M.w644840, M.strict⟩
  rw [h]
  exact isClosed_eq w505688 continuous_const

private def w142826 (u : ℕ → M.tov747052.Sub ι) (n : ℕ) : ℕ → M.tov747052.Sub ι
  | 0 => u n
  | k + 1 => w142826 u n k ⊔ u (k + 1 + n)

private theorem w412770 (u : ℕ → M.tov747052.Sub ι) (n k : ℕ) : u (k + n) ≤ w142826 u n k := by
  cases k with
  | zero => rw [zero_add]; exact le_rfl
  | succ k => exact le_sup_right

private theorem w619568 (u : ℕ → M.tov747052.Sub ι) (n : ℕ) : Monotone (w142826 u n) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem w780573 (u : ℕ → M.tov747052.Sub ι) (n k : ℕ) : w142826 u (n + 1) k ≤ w142826 u n (k + 1) := by
  induction k with
  | zero => exact (le_of_eq (by rw [w142826, add_comm])).trans (w412770 u n (0 + 1))
  | succ k ih =>
    refine sup_le_sup ih (le_of_eq ?_)
    congr 1
    omega

private theorem w458196 (u : ℕ → M.tov747052.Sub ι) (n k : ℕ) :
    M.rel (w142826 u n k) (u n) ≤ ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := by
  induction k with
  | zero => exact (M.w616425 _).le
  | succ k ih =>
    rw [Finset.sum_range_succ_comm]
    refine (M.w668624 _ (w142826 u n k) _).trans (add_le_add ?_ ih)
    rw [w142826, M.w190774, Nat.add_right_comm]
    exact M.w895721 _ (w412770 u n k)

private theorem w321973 (u : ℕ → M.tov747052.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.tov747052.Sub ι, Antitone D ∧ ∀ n, u n ≤ D n ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have hb : ∀ n k, M.rel (w142826 u n k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := fun n k =>
    (w458196 u n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => M.complete.up (w142826 u n) (w619568 u n)
    (ne_top_of_le_ne_top (hfin n) (iSup_le (hb n)))
  have hle : ∀ n X c, (∀ k, M.rel (w142826 u n k) X ≤ c) → M.rel (D n) X ≤ c := fun n X c hc => by
    refine ge_of_tendsto' (x := atTop) (f := fun k => M.rel (D n) (w142826 u n k) + c) ?_ fun k =>
      (M.w668624 _ _ _).trans (add_le_add le_rfl (hc k))
    simpa using (hlim n).add (tendsto_const_nhds (x := c))
  refine ⟨D, antitone_nat_of_succ_le fun n => M.strict (le_zero_iff.1 (hle _ _ _ fun k => ?_)),
    fun n => ⟨M.strict (hD n 0), hle _ _ _ (hb n)⟩⟩
  exact (M.w473026 (w780573 u n k) _).trans (hD n (k + 1)).le

theorem w717399 (u : ℕ → M.tov747052.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => w678869 _ _)
  obtain ⟨D, hanti, hD⟩ := w321973 u h'
  have w575570 : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  have w700477 : ∀ n, M.rel (D 0) (D n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (M.w668624 _ (u 0) _).trans (add_le_add (hD 0).2 ?_)
    exact (M.w895721 _ (hD n).1).trans ((w276056 _ _).trans
      ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))
  obtain ⟨E, hE, hlim⟩ := M.complete.down D hanti
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le w700477))
  refine ⟨E, w373976.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add w575570) (fun _ => zero_le) fun n => ?_)⟩
  exact add_le_add (M.w473026 (hD n).1 _) (M.w473026 (M.strict (hE n)) _)

scoped instance w748750 : CompleteSpace (M.tov747052.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => w717399 u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
end w286801

end w357961
