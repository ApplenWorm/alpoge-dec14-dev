module

public import P.M51352

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w289466
universe u

variable {R : Type} [CommRing R] {M : w924590.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w654087 (A B C : M.tov747052.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (w668624 M A B C) (w668624 M C B A)

scoped instance w215031 : PseudoEMetricSpace (M.tov747052.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [w616425, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := w654087

theorem w162252 (A B : M.tov747052.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem w276056 (A B : M.tov747052.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem w678869 (A B : M.tov747052.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem w373976 {α : Type*} {l : Filter α} {A : α → M.tov747052.Sub ι} {B : M.tov747052.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, w162252]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem v293805 {A : ℕ → M.tov747052.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  refine ⟨fun h ε hε => (h ε hε).imp fun k hk m hm n hn => (w276056 _ _).trans (hk m hm n hn).le,
    fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  obtain ⟨k, hk⟩ := h (δ / 2) (ENNReal.half_pos h₀.ne')
  refine ⟨k, fun m hm n hn => lt_of_le_of_lt ?_ h₁⟩
  rw [← ENNReal.add_halves δ]
  exact add_le_add (hk m hm n hn) (hk n hn m hm)

theorem w221543 {N : w961244.{u} R} {α : Type*} {l : Filter α} [l.NeBot] {A : α → N.tov747052.Sub ι}
    {B C : N.tov747052.Sub ι} (hB : Tendsto A l (𝓝 B)) (hC : Tendsto A l (𝓝 C)) : B = C := by
  have h : edist B C = 0 := (tendsto_nhds_unique_inseparable hB hC).edist_eq_zero
  exact le_antisymm (N.strict (add_eq_zero.1 h).1) (N.strict (add_eq_zero.1 h).2)

theorem w505688 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (w668624 M _ q.1 _).trans (add_le_add le_rfl (w668624 M _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((w276056 _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((w678869 _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem w762143 {f : M.tov747052.Sub ι → M.tov747052.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem w579395 {f : M.tov747052.Sub ι → M.tov747052.Sub ι → M.tov747052.Sub ι}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.tov747052.Sub ι} {S S' : M.tov747052.Sub ι} {B : α → M.tov747052.Sub κ}
  {T : M.tov747052.Sub κ}
theorem w670453 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (w505688.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem v118089 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((w762143 (w112482 M t)).tendsto S).comp h
theorem v349799 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).v663963 t) l (𝓝 (T.v663963 t)) :=
  ((w762143 (w623030 M t)).tendsto T).comp h
theorem v691101 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using
    ((w579395 (w989939 M)).tendsto (S, S')).comp (h.prodMk_nhds h')
theorem v235571 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  simpa only [Function.comp_def] using
    ((w579395 (w168318 M)).tendsto (S, S')).comp (h.prodMk_nhds h')
end Tendsto

private theorem w321973 (hM : M.v875870) (u : ℕ → M.tov747052.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.tov747052.Sub ι, ∀ n, (∀ k, M.rel (u (k + n)) (D n) = 0) ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have run : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤
      ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := fun n k => by
    induction k with
    | zero => simpa using w616425 M _
    | succ k ih =>
      rw [Finset.sum_range_succ_comm]
      refine (w668624 M _ (partialSups (fun j => u (j + n)) k) _).trans (add_le_add ?_ ih)
      rw [partialSups_add_one, sup_comm, w899563, Nat.add_right_comm]
      exact w895721 M _ (le_partialSups (fun j => u (j + n)) k)
  have hb : ∀ n k, M.rel (partialSups (fun j => u (j + n)) k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) :=
    fun n k => (run n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => hM.up (partialSups fun j => u (j + n)) (partialSups _).monotone
    (ne_top_of_le_ne_top (hfin n) (iSup_le fun k => by simpa using hb n k))
  refine ⟨D, fun n => ⟨fun k => le_zero_iff.1 ?_, ?_⟩⟩
  · exact (w473026 M (le_partialSups (fun j => u (j + n)) k) _).trans (hD n k).le
  · refine ge_of_tendsto' (by simpa using (hlim n).add_const _) fun k =>
      (w668624 M _ _ _).trans (add_le_add le_rfl (hb n k))

private theorem w717399 (hM : M.v875870) (u : ℕ → M.tov747052.Sub ι)
    (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) : ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => w678869 _ _)
  obtain ⟨D, hD⟩ := w321973 hM u h'
  have w575570 : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  let E : ℕ → M.tov747052.Sub ι := fun n => (Finset.range (n + 1)).inf D
  have hE : Antitone E := fun m n hmn => Finset.inf_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  have w193190 : ∀ n, E n ≤ D n := fun n => Finset.inf_le (Finset.self_mem_range_succ n)
  have w281942 : ∀ n, M.rel (u n) (E n) = 0 := fun n => by
    refine Finset.inf_induction (p := fun X => M.rel (u n) X = 0) (M.w644840 le_top) (fun X hX Y hY => ?_)
      fun k hk => ?_
    · simpa [hX, hY] using w989939 M (u n) X (u n) Y
    · simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)] using (hD k).1 (n - k)
  have w700477 : ∀ n, M.rel (E 0) (E n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (w668624 M _ (u 0) _).trans (add_le_add ((w473026 M (w193190 0) _).trans (hD 0).2) ?_)
    refine (w668624 M _ (u n) _).trans ?_
    rw [w281942, add_zero]
    exact (w276056 _ _).trans ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _))
  obtain ⟨F, hF, hlim⟩ := hM.down E hE (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le w700477))
  refine ⟨F, w373976.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add w575570) (fun _ => zero_le) fun n => add_le_add ?_ ?_)⟩
  · simpa [w281942] using w668624 M (u n) (E n) F
  · simpa [hF] using (w668624 M F (E n) (u n)).trans (add_le_add le_rfl (w473026 M (w193190 n) _))

theorem w748750 (hM : M.v875870) : CompleteSpace (M.tov747052.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => w717399 hM u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]

theorem w645728 (hM : M.v875870) {A : ℕ → M.tov747052.Sub ι} (hA : CauchySeq A) : ∃ B, Tendsto A atTop (𝓝 B) :=
  have := w748750 (ι := ι) hM
  cauchySeq_tendsto_of_complete hA

private theorem w914189 {a : ℕ → ℝ≥0∞} (h : (⨆ n, a n) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ m, a m ≤ ε + a k := by
  obtain ⟨k, hk⟩ : ∃ k, ⨆ n, a n < a k + ε := by
    by_contra! hcon
    have := iSup_le hcon
    rw [← ENNReal.iSup_add] at this
    exact (ENNReal.lt_add_right h hε.ne').not_ge this
  exact ⟨k, fun m => (le_iSup a m).trans (hk.le.trans_eq (add_comm _ _))⟩

theorem w791253 {A : ℕ → M.tov747052.Sub ι} (hA : Monotone A) (h : (⨆ n, M.rel (A n) (A 0)) ≠ ∞) :
    CauchySeq A := by
  refine v293805.2 fun ε hε => (w914189 h hε).imp fun k hk m hm n hn => ?_
  refine (w895721 M _ (hA hn)).trans ?_
  have fin : M.rel (A k) (A 0) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  rw [← ENNReal.add_le_add_iff_right fin, ← M.rel_add (hA k.zero_le) (hA hm)]
  exact hk m

theorem w426522 {A : ℕ → M.tov747052.Sub ι} (hA : Antitone A) (h : (⨆ n, M.rel (A 0) (A n)) ≠ ∞) :
    CauchySeq A := by
  refine v293805.2 fun ε hε => (w914189 h hε).imp fun k hk m hm n hn => ?_
  refine (w473026 M (hA hm) _).trans ?_
  have fin : M.rel (A 0) (A k) ≠ ∞ := ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  rw [← ENNReal.add_le_add_iff_left fin, ← M.rel_add (hA hn) (hA k.zero_le), add_comm]
  exact hk n

theorem w706256 (h : ∀ ι [Fintype ι] (A : ℕ → M.tov747052.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.v875870 where
  up A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (w791253 hA hb)
    refine ⟨B, fun n => ?_, by simpa [w616425] using w670453 (tendsto_const_nhds (x := B)) hB⟩
    refine tendsto_nhds_unique_of_eventuallyEq (w670453 (tendsto_const_nhds (x := A n)) hB) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.w644840 (hA hm)
  down A hA hb := by
    obtain ⟨B, hB⟩ := h _ A (w426522 hA hb)
    refine ⟨B, fun n => ?_, by simpa [w616425] using w670453 hB (tendsto_const_nhds (x := B))⟩
    refine tendsto_nhds_unique_of_eventuallyEq (w670453 hB (tendsto_const_nhds (x := A n))) tendsto_const_nhds ?_
    exact (eventually_ge_atTop n).mono fun m hm => M.w644840 (hA hm)

end w357961.w289466
