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
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) :=
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (w668624 M A B C) (w668624 M C B A)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

scoped instance w215031 : PseudoEMetricSpace (M.tov747052.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by
    show M.rel A A + M.rel A A = 0
    simp [w616425]
  edist_comm A B := add_comm _ _
  edist_triangle := w654087

theorem w162252 (A B : M.tov747052.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem w276056 (A B : M.tov747052.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem w678869 (A B : M.tov747052.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem w373976 {α : Type*} {l : Filter α} {A : α → M.tov747052.Sub ι} {B : M.tov747052.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  tendsto_iff_edist_tendsto_0

theorem v293805 {A : ℕ → M.tov747052.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := h ε hε
    exact ⟨k, fun m hm n hn => (w276056 _ _).trans (hk m hm n hn).le⟩
  · intro h ε hε
    obtain ⟨δ, hδ, w456419⟩ := exists_between hε
    obtain ⟨k, hk⟩ := h _ (ENNReal.half_pos hδ.ne')
    exact ⟨k, fun m hm n hn => ((add_le_add (hk m hm n hn) (hk n hn m hm)).trans
      (ENNReal.add_halves δ).le).trans_lt w456419⟩

theorem w221543 {N : w961244.{u} R} {α : Type*} {l : Filter α} [l.NeBot] {A : α → N.tov747052.Sub ι}
    {B C : N.tov747052.Sub ι} (hB : Tendsto A l (𝓝 B)) (hC : Tendsto A l (𝓝 C)) : B = C := by
  have h := add_eq_zero.1 (EMetric.inseparable_iff.1 (tendsto_nhds_unique_inseparable hB hC))
  exact le_antisymm (N.strict h.1) (N.strict h.2)

theorem w505688 : Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 ENNReal.ofNat_ne_top fun p q => ?_
  show M.rel p.1 p.2 ≤ M.rel q.1 q.2 + 2 * edist p q
  rw [Prod.edist_eq, two_mul]
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + M.rel q.1 q.2 + M.rel q.2 p.2 :=
        (w668624 M _ q.2 _).trans (add_le_add (w668624 M _ _ _) le_rfl)
    _ = M.rel q.1 q.2 + (M.rel p.1 q.1 + M.rel q.2 p.2) := by ring
    _ ≤ _ := add_le_add le_rfl (add_le_add ((w276056 _ _).trans (le_max_left _ _))
        ((w678869 _ _).trans (le_max_right _ _)))

theorem w762143 {f : M.tov747052.Sub ι → M.tov747052.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B =>
    show M.rel (f A) (f B) + M.rel (f B) (f A) ≤ M.rel A B + M.rel B A
    from add_le_add (h A B) (h B A)).continuous

theorem w579395 {f : M.tov747052.Sub ι → M.tov747052.Sub ι → M.tov747052.Sub ι}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => f p.1 p.2 := by
  have hL : LipschitzWith 2 fun p : M.tov747052.Sub ι × M.tov747052.Sub ι => f p.1 p.2 := fun p q => by
    rw [Prod.edist_eq, ENNReal.coe_ofNat, two_mul]
    calc edist (f p.1 p.2) (f q.1 q.2)
          = M.rel (f p.1 p.2) (f q.1 q.2) + M.rel (f q.1 q.2) (f p.1 p.2) := rfl
      _ ≤ (M.rel p.1 q.1 + M.rel p.2 q.2) + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
          add_le_add (h _ _ _ _) (h _ _ _ _)
      _ = edist p.1 q.1 + edist p.2 q.2 := by simp only [w162252]; ring
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_right _ _)
  exact hL.continuous

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.tov747052.Sub ι} {S S' : M.tov747052.Sub ι}
  {B : α → M.tov747052.Sub κ} {T : M.tov747052.Sub κ}
theorem w670453 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (w505688.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem v118089 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((w762143 (w112482 M t)).tendsto S).comp h
theorem v349799 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).v663963 t) l (𝓝 (T.v663963 t)) :=
  ((w762143 (w623030 M t)).tendsto T).comp h
theorem v691101 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  ((w579395 (f := fun X Y : M.tov747052.Sub ι => X ⊓ Y)
    fun X X' Y Y' => w989939 M X X' Y Y').tendsto (S, S')).comp (h.prodMk_nhds h')
theorem v235571 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  rw [w357961.w289466.w373976] at h h' ⊢
  refine tendsto_nhds_bot_mono' (by simpa using h.add h') fun x => ?_
  calc _ ≤ (M.rel (A x) S + M.rel (A' x) S') + (M.rel S (A x) + M.rel S' (A' x)) :=
        add_le_add (w168318 M _ _ _ _) (w168318 M _ _ _ _)
    _ = _ := by ring
end Tendsto

private theorem w717399 (hM : M.v875870) (u : ℕ → M.tov747052.Sub ι)
    (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) : ∃ E, Tendsto u atTop (𝓝 E) := by
  set s : ℕ → ℝ≥0∞ := fun j => edist (u j) (u (j + 1))
  set T : ℕ → ℝ≥0∞ := fun n => ∑' k, s (k + n)
  have w291107 : Tendsto T atTop (𝓝 0) := ENNReal.tendsto_sum_nat_add s h
  have hTfin (n : ℕ) : T n ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) s)
  have w974735 (j : ℕ) : M.rel (u (j + 1)) (u j) ≤ s j := w678869 _ _
  have w127870 (j : ℕ) : M.rel (u j) (u (j + 1)) ≤ s j := w276056 _ _
  obtain ⟨P, hP0, hPs⟩ : ∃ P : ℕ → ℕ → M.tov747052.Sub ι, (∀ n, P n 0 = u n) ∧
      ∀ n m, P n (m + 1) = P n m ⊔ u (n + (m + 1)) :=
    ⟨fun n m => Nat.rec (motive := fun _ => M.tov747052.Sub ι) (u n) (fun k X => X ⊔ u (n + (k + 1))) m,
      fun _ => rfl, fun _ _ => rfl⟩
  have w871767 : ∀ n, Monotone (P n) := fun n =>
    monotone_nat_of_le_succ fun m => by rw [hPs]; exact le_sup_left
  have w734126 : ∀ n m, u (n + m) ≤ P n m := by
    rintro n (_ | m)
    · exact (hP0 n).ge
    · rw [hPs]; exact le_sup_right
  have w790002 : ∀ n m, M.rel (P n m) (u n) ≤ T n := by
    intro n m
    have key : M.rel (P n m) (u n) ≤ ∑ i ∈ Finset.range m, s (i + n) := by
      induction m with
      | zero => simp [hP0, w616425]
      | succ m ih =>
        rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range m, s (i + n))]
        refine (w668624 M _ (P n m) _).trans (add_le_add ?_ ih)
        rw [hPs, sup_comm, w899563]
        calc M.rel (u (n + (m + 1))) (P n m) ≤ M.rel (u (n + (m + 1))) (u (n + m)) :=
              w895721 M _ (w734126 n m)
          _ ≤ s (m + n) := by rw [add_comm m n]; exact w974735 (n + m)
    exact key.trans (ENNReal.sum_le_tsum _)
  choose D w348618 w872063 using fun n => hM.up (P n) (w871767 n)
    (ne_top_of_le_ne_top (hTfin n) (iSup_le fun m => by rw [hP0]; exact w790002 n m))
  have w913254 : ∀ n k, M.rel (u (n + k)) (D n) = 0 := fun n k =>
    nonpos_iff_eq_zero.1 ((w668624 M _ (P n k) _).trans
      (by rw [M.w644840 (w734126 n k), w348618 n k, add_zero]))
  have w575570 (n : ℕ) : M.rel (D n) (u n) ≤ T n := by
    simpa using ge_of_tendsto' ((w872063 n).add_const (T n)) fun m =>
      (w668624 M (D n) (P n m) (u n)).trans (add_le_add le_rfl (w790002 n m))
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → M.tov747052.Sub ι, F 0 = D 0 ∧ ∀ n, F (n + 1) = F n ⊓ D (n + 1) :=
    ⟨fun n => Nat.rec (motive := fun _ => M.tov747052.Sub ι) (D 0) (fun k X => X ⊓ D (k + 1)) n,
      rfl, fun _ => rfl⟩
  have w965990 : Antitone F := antitone_nat_of_succ_le fun n => by rw [hFs]; exact inf_le_left
  have w184031 : ∀ n, F n ≤ D n := by
    rintro (_ | n)
    · exact hF0.le
    · rw [hFs]; exact inf_le_right
  have huF (m n : ℕ) (hn : m ≤ n) : M.rel (u n) (F m) = 0 := by
    induction m generalizing n with
    | zero => simpa [hF0] using w913254 0 n
    | succ m ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have key := w989939 M (u (m + 1 + k)) (F m) (u (m + 1 + k)) (D (m + 1))
      rwa [inf_idem, ih _ (by omega), w913254, add_zero, ← hFs, nonpos_iff_eq_zero] at key
  have hu0 : ∀ n, M.rel (u 0) (u n) ≤ ∑' j, s j := by
    intro n
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range n))
    induction n with
    | zero => simp [w616425]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (w668624 M _ (u n) _).trans (add_le_add ih (w127870 n))
  have hbound (n : ℕ) : M.rel (F 0) (F n) ≤ T 0 + ∑' j, s j := by
    refine (w668624 M _ (u n) _).trans ?_
    rw [hF0, huF n n le_rfl, add_zero]
    exact (w668624 M _ (u 0) _).trans (add_le_add (w575570 0) (hu0 n))
  obtain ⟨E, w525367, w655704⟩ := hM.down F w965990
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hTfin 0, h⟩) (iSup_le hbound))
  refine ⟨E, w357961.w289466.w373976.2 ?_⟩
  refine tendsto_nhds_bot_mono' (by simpa using w655704.add w291107) fun n => add_le_add ?_ ?_
  · exact (w668624 M _ (F n) _).trans (by rw [huF n n le_rfl, zero_add])
  · refine (w668624 M _ (F n) _).trans ?_
    rw [w525367 n, zero_add]
    exact (w473026 M (w184031 n) _).trans (w575570 n)

theorem w748750 (hM : M.v875870) : CompleteSpace (M.tov747052.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n) fun u hu => ?_
  refine w717399 hM u (ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le))
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.ofNat_ne_top

theorem w645728 (hM : M.v875870) {A : ℕ → M.tov747052.Sub ι} (hA : CauchySeq A) :
    ∃ B, Tendsto A atTop (𝓝 B) :=
  haveI := w357961.w289466.w748750 (ι := ι) hM
  cauchySeq_tendsto_of_complete hA

private theorem w914189 {a : ℕ → ℝ≥0∞} (h : (⨆ n, a n) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ m, a m ≤ ε + a k := by
  rcases eq_or_ne (⨆ n, a n) 0 with h0 | h0
  · exact ⟨0, fun m => (le_iSup a m).trans (h0.le.trans (zero_le))⟩
  · obtain ⟨k, hk⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self h h0 hε.ne')
    refine ⟨k, fun m => (le_iSup a m).trans ?_⟩
    rw [add_comm]
    exact tsub_le_iff_right.1 hk.le

theorem w791253 {A : ℕ → M.tov747052.Sub ι} (hA : Monotone A)
    (h : (⨆ n, M.rel (A n) (A 0)) ≠ ∞) : CauchySeq A := by
  refine w357961.w289466.v293805.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := w914189 h hε
  have hfin : M.rel (A k) (A 0) ≠ ∞ :=
    ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  refine ⟨k, fun m hm n hn => (w895721 M _ (hA hn)).trans ?_⟩
  refine ENNReal.le_of_add_le_add_right hfin ?_
  rw [← M.rel_add (hA (Nat.zero_le k)) (hA hm)]
  exact hk m

theorem w426522 {A : ℕ → M.tov747052.Sub ι} (hA : Antitone A)
    (h : (⨆ n, M.rel (A 0) (A n)) ≠ ∞) : CauchySeq A := by
  refine w357961.w289466.v293805.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := w914189 h hε
  have hfin : M.rel (A 0) (A k) ≠ ∞ :=
    ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  refine ⟨k, fun m hm n hn => (w473026 M (hA hm) _).trans ?_⟩
  refine ENNReal.le_of_add_le_add_left hfin ?_
  rw [← M.rel_add (hA hn) (hA (Nat.zero_le k)), add_comm]
  exact hk n

private theorem w869410 {α : Type*} {l : Filter α} {a b : α → ℝ≥0∞}
    (h : Tendsto (fun x => a x + b x) l (𝓝 0)) : Tendsto a l (𝓝 0) ∧ Tendsto b l (𝓝 0) :=
  ⟨tendsto_nhds_bot_mono' h fun _ => le_self_add, tendsto_nhds_bot_mono' h fun _ => le_add_self⟩

theorem w706256
    (h : ∀ ι [Fintype ι] (A : ℕ → M.tov747052.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.v875870 := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨B, hB⟩ := h ι A (w791253 hA hb)
    obtain ⟨h1, h2⟩ := w869410 (w357961.w289466.w373976.1 hB)
    refine ⟨B, fun n => nonpos_iff_eq_zero.1 (ge_of_tendsto h1 ?_), h2⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa [M.w644840 (hA hm)] using w668624 M (A n) (A m) B
  · intro ι _ A hA hb
    obtain ⟨B, hB⟩ := h ι A (w426522 hA hb)
    obtain ⟨h1, h2⟩ := w869410 (w357961.w289466.w373976.1 hB)
    refine ⟨B, fun n => nonpos_iff_eq_zero.1 (ge_of_tendsto h2 ?_), h1⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa [M.w644840 (hA hm)] using w668624 M B (A m) (A n)

end w357961.w289466
