module

public import P.M78842
public import P.M47331

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem w510621 {S : M.Sub Unit} {u : Module.End K M.W} : S.v240138 u ↔ ∀ w ∈ v602622 S, u w ∈ v602622 S :=
  ⟨fun h _ hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem w166061 {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.tov747052.w775052} : S.v240138 u.1 ↔ S.v945542 u ≤ S :=
  ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩
theorem v960394 {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ v602622 P ↔ q w = w)
    (hq : ∀ w, q w ∈ v602622 P) (h : IsCompl P N) (hN : N.v240138 q) (w : M.W) : w ∈ v602622 N ↔ q w = 0 := by
  have zero : ∀ w ∈ v602622 N, q w = 0 := fun w hw => w680132.1 (h.inf_eq_bot ▸ ⟨hq w, w510621.1 hN w hw⟩)
  refine ⟨zero w, fun h0 => ?_⟩
  obtain ⟨u, hu, v, w573381, rfl⟩ := w039789.1 (h.sup_eq_top ▸ w425913 w)
  rw [map_add, zero v w573381, (hP u).1 hu, add_zero] at h0
  rwa [h0, zero_add]
theorem w263567 {P N : M.Sub Unit} {q u : M.tov747052.w775052} (hq : q * q = q)
    (hP : ∀ w, w ∈ v602622 P ↔ q.1 w = w) (hN : ∀ w, w ∈ v602622 N ↔ q.1 w = 0) (h : P.v240138 u.1) (h' : N.v240138 u.1) :
    Commute u q := by
  have idem : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h₁ := (hP _).1 (w510621.1 h _ ((hP _).2 (idem w)))
  have h₂ := (hN _).1 (w510621.1 h' (w - q.1 w) ((hN _).2 (by rw [map_sub, idem, sub_self])))
  rw [map_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
theorem w347271 (c : w904492.v174840 M) (n : ℤ) : IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  have box := c.int.w823686 c.w318804
  rw [c.w224517] at box
  constructor
  · have := box 1
    rw [w560912.w767154, ite_eq_right (by norm_num)] at this
    refine disjoint_iff.2 (bot_unique (this ▸ le_iSup_of_le (n + 1) (le_of_eq ?_)))
    congr 3; ring
  · have := box 0
    rw [w560912.w767154, ite_eq_left (by norm_num)] at this
    refine codisjoint_iff.2 (top_unique (this ▸ iSup_le fun a => ?_))
    rcases le_or_gt (n + 1) a with h | h
    · exact inf_le_left.trans ((c.z.anti (Int.cast_le.2 h)).trans le_sup_left)
    · exact inf_le_right.trans ((c.z'.anti (Int.cast_le.2 (by omega))).trans le_sup_right)

namespace w478601
theorem w738220 (F : w478601 M I) {c : w904492.v174840 M} {f : I → ℤ} (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).v240138 (F.p A)) : F.v208099 c f := fun a => by
  constructor
  · rw [c.int.1, hz]; simp only [Int.ceil_le]
  · rw [c.w318804.1]
    have h := w347271 c (-⌈a⌉)
    rw [hz, neg_neg] at h
    have e := v960394 (fun _ => F.w191126) (F.w786214 _) h (hz' _ _)
    have le : ∀ k, a ≤ -f k ↔ ⌈a⌉ ≤ -f k := fun k => by rw [Int.ceil_le, Int.cast_neg]
    simp only [le]
    exact le_antisymm (w876561 fun w hw => w158438 (F.w191126.2 (F.w501560 w)) ((e w).1 hw) (by tiles))
      (w876561 fun w hw => (e w).2 (w400189 hw (by tiles)))
theorem w948418 (F : w478601 M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.w441683 m S) {A : ℤ → Set I}
    (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) : S = F.E {k | k ∈ A (m k)} := by
  refine le_antisymm (w876561 fun w hw => ?_) (F.w435526 fun k hk => le_trans ?_ ((h k).ge.trans inf_le_left))
  · rw [← F.w501560 w, ← F.w834174 m]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
    rw [Set.univ_inter]
    have : F.p {l | m l = m k} w ∈ v602622 (S ⊓ F.E {l | m l = m k}) := ⟨hS _ w hw, F.w786214 _ w⟩
    rw [h, ← w741550] at this
    exact w319274 (w689939 fun l hl => by rw [Set.mem_ofPred_eq, show m l = m k from hl.2]; exact hl.1) this
  · exact le_inf (w689939 (Set.singleton_subset_iff.2 hk)) (w689939 (Set.singleton_subset_iff.2 rfl))
theorem w477368 (F : w478601 M I) {S : M.Sub Unit} (h : ∀ k, S.v240138 (F.pr k).1) (A : Set I) : S.v240138 (F.p A) := by
  refine w510621.2 fun w hw => ?_
  simp only [p, P, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  exacts [w510621.1 (h k) w hw, Submodule.zero_mem _]
theorem w040098 (F : w478601 M I) (k : I) : F.P {k} = F.pr k := by
  rw [P, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), ite_eq_left (Set.mem_singleton k)]

def v227210 (F : w478601 M I) (G : w478601 M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) : w478601 M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  w775305 q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.w775305 _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.w775305 _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem w320238 (F : w478601 M I) (G : w478601 M J) (h) (A : Set I) : (F.v227210 G h).P {q | q.1 ∈ A} = F.P A := by
  simp only [P, v227210, Fintype.sum_prod_type, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.mul_sum, G.sum]
theorem w185204 (F : w478601 M I) (G : w478601 M J) (h) (B : Set J) : (F.v227210 G h).P {q | q.2 ∈ B} = G.P B := by
  simp only [P, v227210, Fintype.sum_prod_type_right, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.sum_mul, F.sum]

def w296958 (Q : ℕ → M.tov747052.w775052) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0) (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    w478601 M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  w775305 i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn, sub_zero]
theorem w878717 (Q : ℕ → M.tov747052.w775052) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (w296958 Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  simp only [P, w296958, Set.mem_ofPred_eq, Fin.le_def]
  have := Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i then Q i - Q (i + 1) else 0) n
  rw [← Finset.sum_filter (s := Finset.range n),
    show (Finset.range n).filter ((k : ℕ) ≤ ·) = Finset.Ico (k : ℕ) n by ext; simp [and_comm],
    Finset.sum_Ico_eq_sub _ k.2.le, Finset.sum_range_sub', Finset.sum_range_sub', hn] at this
  convert this using 1
  abel
end w478601

theorem w836453 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : w560912.w880964 α α') (t : ℝ) :
    ∃ (q : M.tov747052.w775052) (y : M.F), q * q = q ∧ (∀ w, w ∈ v602622 (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ v602622 (y.step 0) ↔ q.1 w = 0) ∧ w560912.w746031 α α' y ∧
      (∀ u u', w560912.w880964 u u' → w560912.w746031 u u' α → w560912.w746031 u u' α' → w560912.w746031 u u' y) ∧
      ∀ x, w560912.w746031 α α' x → ∀ b, (x.step b).v240138 q.1 := by
  let c := w231339 p h 0 (1 - t) 1
  obtain ⟨π, idem, -, -, im, -, -, keep⟩ := c.v420153
  have st : ∀ x, w560912.w746031 α α' x → ∀ b, (x.step b).v240138 (π 1).1 := fun x hx b =>
    w166061.2 ((keep _).1 (w476594 h 0 (1 - t) 1 hx b) 1)
  have hR : c.R = 1 := (w957648 h (w206656 p 0) (1 - t) (1 * p ^ 0)).choose_spec.1.trans (by simp)
  have z₁ : c.z.step (0 + 1 : ℤ) = α.step t := by
    rw [w685737, w381057, w560912.w722726, w560912.w664324, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp
  have low := c.w318804.2.1
  have hP : ∀ w, w ∈ v602622 (α.step t) ↔ (π 1).1 w = w := fun w => by
    rw [← w800774 (idem 1), im, ← z₁, show c.z'.step (-(1 : ℤ)) = ⊤ by simpa [hR] using low]
    simp
  have compl := w347271 c 0
  rw [z₁, neg_zero, Int.cast_zero] at compl
  exact ⟨π 1, c.z', idem 1, hP, v960394 hP (fun w => (hP _).2 (LinearMap.congr_fun
    (congrArg Subtype.val (idem 1)) w)) compl (st _ (w720205 h 0 (1 - t) 1).2 0), (w720205 h 0 (1 - t) 1).2,
    fun u u' hu h₁ h₂ => (w430623 h 0 (1 - t) 1 hu h₁ h₂).2, st⟩

structure w289150 (e : w904492.v174840 M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I] extends w478601 M I where
  m : I → ℤ
  a : I → ℝ
  w206267 : ∀ k, |m k| ≤ e.R
  w222501 : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  w894191 : ∀ k, tow478601.E {l | m l = m k} = w189907 e (m k)
  w990904 : ∀ n S, w560912.w911999 e.z e.z' S → S.v945542 (tow478601.P {l | m l = n}) ≤ S
  le : ∀ s, tow478601.E {k | s ≤ a k} ≤ (α.v311397 ϱ).step s
  good : ∀ t ∈ Γ, tow478601.E {k | t ≤ a k} = (α.v311397 ϱ).step t
  w050415 : ∀ x : M.F, w560912.w746031 e.z e.z' x → w560912.w746031 α α' x → ∀ t A, (x.step t).v240138 (tow478601.p A)

theorem w477078 (e : w904492.v174840 M) : ∃ F : w478601 M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = w189907 e k) ∧ ∀ k S, w560912.w911999 e.z e.z' S → S.v240138 (F.pr k).1 := by
  obtain ⟨π, idem, w775305, sum, im, -, -, keep⟩ := e.v420153
  refine ⟨⟨fun k => π k, fun k => idem k, fun k l h => w775305 k l fun e => h (Subtype.ext e), ?_⟩, fun k => ?_,
    fun k S hS => w166061.2 ((keep S).1 hS k)⟩
  · rw [Finset.sum_coe_sort _ π, sum]
  · rw [w478601.E, w478601.w040098]; exact im k

theorem w758712 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : w560912.w880964 α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.tov747052.w775052, (∀ t, v747052.Sub.v945542 (q t) ⊤ = (α.v311397 ϱ).step t) ∧ (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧ (∀ x, w560912.w746031 α α' x → ∀ t b, (x.step b).v240138 (q t).1) ∧
      ∀ (e : w904492.v174840 M) (u : M.tov747052.w775052), w560912.w746031 e.z e.z' α → w560912.w746031 e.z e.z' α' →
        (∀ S, w560912.w911999 e.z e.z' S → S.v240138 u.1) → ∀ t, Commute u (q t) := by
  choose q y idem im ker hy hy' st using w836453 p h
  have self : w560912.w746031 α α' α := (h.w584887 α).2 (w216329 h)
  have comm : ∀ s t, Commute (q s) (q t) := fun s t =>
    w263567 (idem t) (im t) (ker t) (st s α self t) (st s _ (hy t) 0)
  have mul : ∀ s t, s ≤ t → q s * q t = q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (im s _).1 (w319274 (α.anti hst) ((im t _).2 (LinearMap.congr_fun (congrArg Subtype.val (idem t)) w))))
  let q' : ℝ → M.tov747052.w775052 := fun t => if t ≤ -ϱ then 1 else if t ≤ ϱ then q t else 0
  have cases : ∀ t, q' t = 1 ∨ q' t = q t ∨ q' t = 0 := fun t => by simp only [q']; split_ifs <;> simp
  have mul' : ∀ s t, s ≤ t → q' s * q' t = q' t ∧ q' t * q' s = q' t := fun s t hst => by
    simp only [q']
    split_ifs <;> first | (exfalso; linarith) | simp [mul s t hst, (comm t s).eq]
  refine ⟨q', fun t => ?_, fun t ht => ite_eq_left ht, fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩
  · have w576380 := (mul' t t le_rfl).1
    refine v747052.Sub.ext fun x => (w800774 w576380 (w := x ())).trans ?_
    simp only [q', w560912.w664324, NNReal.coe_natCast]
    split_ifs
    · exact iff_of_true rfl trivial
    · exact (im t _).symm
    · exact eq_comm.trans w680132.symm
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst, (mul' s t hst).1]
    · rw [max_eq_left hst, (mul' t s hst).2]
  · rcases cases t with e | e | e <;> rw [e]
    exacts [fun _ hw => hw, st t x hx b, fun _ _ => Submodule.zero_mem _]
  · rcases cases t with e' | e' | e' <;> rw [e']
    exacts [Commute.one_right u, w263567 (idem t) (im t) (ker t) (hu _ (h₁ t))
      (hu _ (hy' t _ _ e.w224517 h₁ h₂ 0)), Commute.zero_right u]

theorem w438780 {q : ℝ → M.tov747052.w775052} {ϱ : ℝ} (w041845 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : w478601 M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin T.card ↪o ℝ, Set.range t = T := ⟨_, T.range_orderEmbOfFin rfl⟩
  have mem : ∀ i, t i ∈ Set.Icc (-ϱ) ϱ := fun i => by
    have : t i ∈ insert (-ϱ) hΓ.toFinset := hT ▸ Finset.mem_coe.1 (ht ▸ Set.mem_range_self i)
    rcases Finset.mem_insert.1 this with e | e
    · rw [e]; exact Set.left_mem_Icc.2 (neg_le_self w041845)
    · exact (hΓ.mem_toFinset.1 e).2
  have surj : ∀ s ∈ insert (-ϱ) hΓ.toFinset, ∃ i, t i = s := fun s hs =>
    show s ∈ Set.range t from ht ▸ Finset.mem_coe.2 (hT ▸ hs)
  obtain ⟨i₀, hi₀⟩ := surj _ (Finset.mem_insert_self _ _)
  let Q : ℕ → M.tov747052.w775052 := fun i => if h : i < T.card then q (t ⟨i, h⟩) else 0
  have w341817 : ∀ i : Fin T.card, Q i = q (t i) := fun i => dite_eq_left i.2
  have w383313 : ∀ i, ¬i < T.card → Q i = 0 := fun i hi => dite_eq_right hi
  have w828684 : Q 0 = 1 := (w341817 ⟨0, i₀.pos⟩).trans (one _ (hi₀ ▸ t.monotone (Nat.zero_le _)))
  have w556418 : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    by_cases hi : i < T.card
    · by_cases hj : j < T.card
      · rw [w341817 ⟨i, hi⟩, w341817 ⟨j, hj⟩, mul, ← t.monotone.map_max]; exact (w341817 _).symm
      · rw [w383313 j hj, w383313 (max i j) (by omega), mul_zero]
    · rw [w383313 i hi, w383313 (max i j) (by omega), zero_mul]
  refine ⟨_, w478601.w296958 Q T.card w828684 (w383313 _ (lt_irrefl _)) w556418, t, mem,
    fun s hs => surj s (Finset.mem_insert_of_mem (hΓ.mem_toFinset.2 hs)), fun i => ?_, fun i => ?_⟩
  · simp only [t.le_iff_le]
    rw [w478601.w878717, w341817]
  · by_cases hi : (i : ℕ) + 1 < T.card
    · exact ⟨_, _, .inl (congrArg₂ (· - ·) (w341817 i) (w341817 ⟨_, hi⟩))⟩
    · exact ⟨_, 0, .inr ((congrArg₂ (· - ·) (w341817 i) (w383313 _ hi)).trans (sub_zero _))⟩

theorem w196662 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : w560912.w880964 α α') (ϱ : ℕ) (e : w904492.v174840 M)
    (h₁ : w560912.w746031 e.z e.z' α) (h₂ : w560912.w746031 e.z e.z' α') {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (w289150 e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hF'⟩ := w477078 e
  obtain ⟨q, im, one, mul, st, comm⟩ := w758712 p h ϱ
  obtain ⟨n, G, t, mem, surj, hG, hG'⟩ := w438780 ϱ.cast_nonneg one mul hΓ
  have w040789 : ∀ k i, Commute (F.pr k) (G.pr i) := fun k i => by
    have c := comm e _ h₁ h₂ (hF' k)
    obtain ⟨s, s', e' | e'⟩ := hG' i <;> rw [e']
    exacts [(c s).sub_right (c s'), c s]
  have left := F.w320238 G w040789
  have right := F.w185204 G w040789
  have pr : ∀ k, (F.v227210 G w040789).pr k = F.pr k.1 * G.pr k.2 := fun _ => rfl
  generalize F.v227210 G w040789 = H at left right pr
  have cut : ∀ i, H.E {k | t i ≤ t k.2} = (α.v311397 ϱ).step (t i) := fun i => by
    rw [← im, ← hG, ← right]; rfl
  refine ⟨_, _, ⟨⟨H, fun k => k.1, fun k => t k.2, fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2), fun k => mem _,
    fun k => ?_, fun n S hS => ?_, fun s => ?_, fun s hs => ?_, fun x hx hx' b => H.w477368 fun k => ?_⟩⟩⟩
  · rw [← hF, w478601.E, w478601.E, ← left]
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  · have := F.w477368 (fun k => hF' k S hS) {l | (l : ℤ) = n}
    rw [w478601.p, ← left] at this
    exact w166061.1 this
  · refine H.w435526 fun k hk => le_trans (w478601.w689939 ?_) ((cut k.2).le.trans ((α.v311397 ϱ).anti hk))
    rintro l rfl
    exact le_refl (t l.2)
  · by_cases hs' : s ∈ Set.Icc (-ϱ : ℝ) ϱ
    · obtain ⟨i, rfl⟩ := surj s ⟨hs, hs'⟩
      exact cut i
    · rw [w560912.w664324, NNReal.coe_natCast]
      rcases not_and_or.1 hs' with h' | h'
      · rw [ite_eq_left (not_le.1 h').le]
        exact H.w171562 fun k => (not_le.1 h').le.trans (mem _).1
      · rw [ite_eq_right fun h'' => h' (h''.trans (neg_le_self ϱ.cast_nonneg)), ite_eq_right h']
        exact H.w918511 fun k hk => h' (le_trans hk (mem _).2)
  · have sq : ∀ s, ∀ w ∈ v602622 (x.step b), (q s).1 w ∈ v602622 (x.step b) := fun s => w510621.1 (st x hx' s b)
    refine w510621.2 fun w hw => pr k ▸ w510621.1 (hF' k.1 _ (hx b)) _ ?_
    obtain ⟨s, s', e' | e'⟩ := hG' k.2 <;> rw [e']
    exacts [Submodule.sub_mem _ (sq s w hw) (sq s' w hw), sq s w hw]
end w357961.w080701.v687446
