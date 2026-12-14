import P.M79556

set_option autoImplicit false
noncomputable section
namespace w399838.w419881
open Set Polynomial Filter
theorem w361913 {α ι β : Type} [Fintype ι] {s : Set α} {N : Set β} (h : N.Finite) (f : α → ι → β) (m : ∀ a ∈ s, ∀ i, f a i ∈ N) (i : InjOn f s) :
    s.Finite ∧ s.ncard ≤ N.ncard ^ Fintype.card ι := by
  classical
  have t : MapsTo f s ↑(Fintype.piFinset fun _ : ι => h.toFinset) := fun a p => by simpa using m a p
  exact ⟨.of_injOn t i (Finset.finite_toSet _), (ncard_le_ncard_of_injOn f t i (Finset.finite_toSet _)).trans (by
    rw [ncard_coe_finset, ncard_eq_toFinset_card _ h]; simp)⟩
variable {K : Type} [Field K] {𝓓 : Set K[X]}
def w025910 (𝓓 : Set K[X]) : Set K := {c | ∃ f ∈ 𝓓, f ≠ 0 ∧ f.eval c = 0}
theorem w274578 (h : 𝓓.Finite) : (w025910 𝓓).Finite ∧ ∀ d, (∀ f ∈ 𝓓, f.natDegree ≤ d) → (w025910 𝓓).ncard ≤ 𝓓.ncard * d := by
  classical
  rw [show w025910 𝓓 = h.toFinset.biUnion fun f => f.roots.toFinset from Set.ext fun c => by simp [w025910, and_left_comm], ncard_coe_finset,
    ncard_eq_toFinset_card _ h]
  exact ⟨Finset.finite_toSet _, fun d l => Finset.card_biUnion_le_card_mul _ _ _ fun f m =>
    (Multiset.toFinset_card_le _).trans ((card_roots' f).trans (l f (h.mem_toFinset.1 m)))⟩
structure One (r : K → K → Prop) : Prop where
  sub : ∀ x y, r x y ↔ r (x - y) 0
  w938749 : ∀ 𝓓 : Set K[X], 𝓓.Finite → ∀ c ∉ w025910 𝓓, ∃ Y : Set K, (∀ c' ∈ Y, ∀ f ∈ 𝓓, r (f.eval c) 0 ↔ r (f.eval c') 0) ∧ ¬ Y.Countable ∧
    ∃ c' ∈ Y, (∃ m ≤ (w025910 𝓓).ncard, c' = m) ∨ ∃ f ∈ 𝓓, ∃ g ∈ 𝓓, c' ∈ w025910 {derivative (f * g), f * g - 1}
theorem w156497 : One fun x y : ℂ => x = y := ⟨fun _ _ => sub_eq_zero.symm, fun 𝓓 h c n => by
  have f := (w274578 h).1
  have t : ∀ c ∉ w025910 𝓓, ∀ f ∈ 𝓓, f.eval c = 0 ↔ f = 0 := fun c n f m => ⟨fun e => by_contra fun o => n ⟨f, m, o, e⟩, fun e => by simp [e]⟩
  refine ⟨(w025910 𝓓)ᶜ, fun c' n' f m => (t c n f m).trans (t c' n' f m).symm, fun a => not_countable_complex
    (union_compl_self (w025910 𝓓) ▸ f.countable.union a), ?_⟩
  obtain ⟨_, ⟨m, a, rfl⟩, b⟩ := exists_mem_notMem_of_ncard_lt_ncard (t := Nat.cast '' (Finset.range ((w025910 𝓓).ncard + 1) : Set ℕ)) (by
    rw [ncard_image_of_injective _ Nat.cast_injective, ncard_coe_finset]; simp) f
  exact ⟨m, b, .inl ⟨m, by simpa [Nat.lt_succ_iff] using a, rfl⟩⟩⟩
theorem w847949 : One fun x y : ℝ => x ≤ y := ⟨fun _ _ => sub_nonpos.symm, fun 𝓓 h c n => by
  have w379032 := (w274578 h).1
  have t : ∀ c c', Disjoint (uIcc c c') (w025910 𝓓) → ∀ f ∈ 𝓓, f.eval c ≤ 0 → f.eval c' ≤ 0 := fun c c' d f m a => not_lt.1 fun b =>
    let ⟨z, p, q⟩ := intermediate_value_uIcc f.continuous.continuousOn (mem_uIcc_of_le a b.le)
    d.notMem_of_mem_left p ⟨f, m, fun o => by simp [o] at b, q⟩
  have y : ∀ s : Set ℝ, s.OrdConnected → c ∈ s → (∀ z ∈ w025910 𝓓, z ∉ s) → ∀ c' ∈ s, Disjoint (uIcc c c') (w025910 𝓓) :=
    fun s o a b c' a' => disjoint_right.2 fun z p q => b z p (o.uIcc_subset a a' q)
  refine ⟨{c' | Disjoint (uIcc c c') (w025910 𝓓)}, fun c' d f m => ⟨t c c' d f m, t c' c (uIcc_comm c c' ▸ d) f m⟩, fun a => ?_, ?_⟩
  · obtain ⟨l, u, p, q⟩ := mem_nhds_iff_exists_Ioo_subset.1 (w379032.isClosed.isOpen_compl.mem_nhds n)
    exact (Cardinal.Real.Ioo_countable_iff.1 (a.mono (y _ ordConnected_Ioo p fun z m w => q w m))).not_gt (p.1.trans p.2)
  have e : ∀ (s : Set ℝ) (l : Filter ℝ) [l.NeBot], IsPreconnected s → s ∈ l → Tendsto (‖·‖) l atTop → ∀ z ∈ s, z ∈ w025910 𝓓 →
      ∃ x ∈ s, x ≠ z ∧ ∃ f ∈ 𝓓, ∃ g ∈ 𝓓, x ∈ w025910 {derivative (f * g), f * g - 1} := fun s l _ a b d z m ⟨f, p, o, q⟩ => by
    obtain ⟨x, u, v⟩ := a.intermediate_value_Ici m (le_principal_iff.2 b) f.continuous.norm.continuousOn
      (f.tendsto_norm_atTop (degree_pos_of_root o q) d) (show _ ≤ (1 : ℝ) by simp [q])
    refine ⟨x, u, fun w => by simp [w, q] at v, f, p, f, p, _, .inr rfl, fun w => by simpa [q] using congrArg (eval z) w, ?_⟩
    rw [eval_sub, eval_mul, ← abs_mul_abs_self, show |f.eval x| = 1 from v]; simp
  have s : ∀ z ∈ w025910 𝓓, z ∈ w025910 𝓓 ∩ Iio c ∨ z ∈ w025910 𝓓 ∩ Ioi c := fun z m =>
    (lt_or_gt_of_ne fun w : z = c => n (w ▸ m)).imp (And.intro m) (And.intro m)
  obtain a | ⟨l, l1, w079641⟩ := (w025910 𝓓 ∩ Iio c).eq_empty_or_nonempty.imp_right (exists_max_image _ id (w379032.inter_of_left _)) <;>
    obtain b | ⟨u, u1, w780697⟩ := (w025910 𝓓 ∩ Ioi c).eq_empty_or_nonempty.imp_right (exists_min_image _ id (w379032.inter_of_left _))
  · exact ⟨0, y _ ordConnected_univ trivial (fun z m _ => by simpa [a, b] using s z m) 0 trivial, .inl ⟨0, Nat.zero_le _, by simp⟩⟩
  · obtain ⟨x, p, q, w⟩ := e _ atBot isPreconnected_Iic (Iic_mem_atBot u) tendsto_abs_atBot_atTop u (mem_Iic.2 le_rfl) u1.1
    exact ⟨x, y _ ordConnected_Iio u1.2 (fun z m => (w780697 z ((s z m).resolve_left (by simp [a]))).not_gt) x (lt_of_le_of_ne p q), .inr w⟩
  · obtain ⟨x, p, q, w⟩ := e _ atTop isPreconnected_Ici (Ici_mem_atTop l) tendsto_abs_atTop_atTop l (mem_Ici.2 le_rfl) l1.1
    exact ⟨x, y _ ordConnected_Ioi l1.2 (fun z m => (w079641 z ((s z m).resolve_right (by simp [b]))).not_gt) x (lt_of_le_of_ne p q.symm), .inr w⟩
  obtain ⟨⟨⟨f, p, o, q⟩, l1⟩, ⟨g, p', o', q'⟩, u1⟩ := And.intro l1 u1
  obtain ⟨x, m, w⟩ := exists_deriv_eq_zero (lt_trans l1 u1) (f * g).continuous.continuousOn (by simp [q, q'])
  exact ⟨x, y _ ordConnected_Ioo ⟨l1, u1⟩ (fun z m w => (s z m).elim (fun a => (w079641 z a).not_gt w.1) fun a => (w780697 z a).not_gt w.2) x m,
    .inr ⟨f, p, g, p', _, .inl rfl, fun a => (natDegree_pos_iff_degree_pos.2 (degree_pos_of_root (a := l) (mul_ne_zero o o')
      (by simp [q]))).ne' (natDegree_eq_zero_of_derivative_eq_zero a), (f * g).deriv.symm.trans w⟩⟩⟩
variable {ι : Type} (a : ι → K) (P : MvPolynomial (ι ⊕ Unit) K)
def v657442 : MvPolynomial (ι ⊕ Unit) K →ₐ[K] K[X] := MvPolynomial.aeval (Sum.elim (C ∘ a) fun _ => X)
theorem w992355 (t : K) : (v657442 a P).eval t = P.eval (Sum.elim a fun _ => t) := RingHom.congr_fun (MvPolynomial.ringHom_ext
  (f := (evalRingHom t).comp (v657442 a).toRingHom) (fun _ => by simp [v657442]) (by rintro (i | i) <;> simp [v657442])) P
theorem w669455 : (v657442 a P).natDegree ≤ P.totalDegree :=
  (MvPolynomial.aeval_natDegree_le P le_rfl _ (n := 1) (by rintro (i | i) <;> simp)).trans (mul_one _).le
theorem w663618 : v657442 a (P.pderiv (.inr ())) = derivative (v657442 a P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp [v657442]
  | add _ _ p q => simp [p, q]
  | mul_X _ i p => rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul, derivative_mul, p]; cases i <;> simp [v657442]
open MvPolynomial
theorem w172399 {σ : Type} (i : σ) (P : MvPolynomial σ K) : (pderiv i P).totalDegree ≤ P.totalDegree := Finset.sup_le fun m h =>
  le_trans (by rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]; exact Nat.le_add_right _ _)
    (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv (i := i) P m ▸ mem_support_iff.1 h))))
theorem w038129 {σ : Type} [Fintype σ] {N : Set K} (h : N.Finite) (d : ℕ) : let s := {P : MvPolynomial σ K | P.totalDegree ≤ d ∧ ∀ m, P.coeff m ∈ N}
    s.Finite ∧ s.ncard ≤ N.ncard ^ (d + 1) ^ Fintype.card σ := by
  classical
  simpa using w361913 (s := {P : MvPolynomial σ K | P.totalDegree ≤ d ∧ ∀ m, P.coeff m ∈ N}) h
    (fun P (m : σ → Fin (d + 1)) => P.coeff (Finsupp.equivFunOnFinite.symm fun i => m i)) (fun P p m => p.2 _) fun P p Q q e =>
      MvPolynomial.ext _ _ fun m => by
        by_cases l : ∀ i, m i ≤ d
        · simpa using congrFun e fun i => ⟨m i, Nat.lt_succ_of_le (l i)⟩
        · rw [notMem_support_iff.1 (mt (v281426 p.1) l), notMem_support_iff.1 (mt (v281426 q.1) l)]
theorem w348167 {A : Type} [CommRing A] {N : Set A} (h : N.Finite) (d : ℕ) : (v288669 d N).ncard ≤ N.ncard ^ (d + 1) := by
  simpa using (w361913 (s := v288669 d N) h (fun f (i : Fin (d + 1)) => f.coeff i) (fun _ p _ => p.2 _) fun _ a _ b e =>
    (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩).2
end w399838.w419881
