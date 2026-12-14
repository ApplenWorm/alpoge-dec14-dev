module

public import P.M90576
public import P.M18542
public import P.M47759

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {I : Type} [Fintype I]

def v602622 (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem w963079 {S : M.Sub Unit} {w : M.W} : w ∈ v602622 S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem w876561 {S T : M.Sub Unit} (h : ∀ w ∈ v602622 S, w ∈ v602622 T) : S ≤ T := fun x hx => h (x ()) hx
theorem w319274 {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ v602622 S) : w ∈ v602622 T := h hw
theorem w425913 (w : M.W) : w ∈ v602622 (⊤ : M.Sub Unit) := trivial
theorem w680132 {w : M.W} : w ∈ v602622 (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (v747052.Sub.v860310.1 h) (), fun h => v747052.Sub.v860310.2 (funext fun _ => h)⟩
theorem w362631 {S T : M.Sub Unit} {w : M.W} : w ∈ v602622 (S ⊓ T) ↔ w ∈ v602622 S ∧ w ∈ v602622 T := Iff.rfl
theorem w039789 {S T : M.Sub Unit} {w : M.W} : w ∈ v602622 (S ⊔ T) ↔ ∃ u ∈ v602622 S, ∃ v ∈ v602622 T, u + v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, w573381, e⟩ => v747052.Sub.v041526.2 ⟨_, hu, _, w573381, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, w573381, e⟩ := v747052.Sub.v041526.1 h
  exact ⟨u (), hu, v (), w573381, congrFun e ()⟩
theorem w089527 {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, v602622 (A j) ≤ T) : v602622 (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => v602622 S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [w680132.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, w573381, rfl⟩ := w039789.1 hw
    exact T.add_mem (hS hu) (hS' w573381)
theorem w778425 (S : M.Sub Unit) : w264436 (fun _ : Unit => S) = S :=
  v747052.Sub.ext fun x => (w380618 _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem w800774 {u : M.tov747052.w775052} (hu : u * u = u) {w : M.W} :
    w ∈ v602622 (v747052.Sub.v945542 u ⊤) ↔ u.1 w = w := by
  have idem : ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]

macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
  Set.mem_univ, Pi.neg_apply, true_and] at *; omega))

structure w478601 (M : w322504.{0} K) (I : Type) [Fintype I] where
  pr : I → M.tov747052.w775052
  idem : ∀ k, pr k * pr k = pr k
  w775305 : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace w478601
variable (F : w478601 M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.tov747052.w775052 := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := v747052.Sub.v945542 (F.P A) ⊤

theorem w516006 (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.w775305 k l hl.symm]) (by simp)]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, F.idem]
theorem w321106 : F.P Set.univ = 1 := by simp [P, F.sum]
theorem w219678 : F.P ∅ = 0 := by simp [P]
theorem w453250 (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]
theorem w255032 {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> simp [hA]

theorem w529629 (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.w516006 A B)) w
theorem w501560 (w : M.W) : F.p Set.univ w = w := by rw [p, w321106]; rfl
theorem w905149 (w : M.W) : F.p ∅ w = 0 := by rw [p, w219678]; rfl
theorem w437354 (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.w453250 A B)) w
theorem w834174 {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.w255032 h (Finset.univ.image h) A)) w
  simpa [p] using this
theorem w191126 : w ∈ v602622 (F.E A) ↔ F.p A w = w := w800774 (by rw [w516006, Set.inter_self])
theorem w786214 (A : Set I) (w : M.W) : F.p A w ∈ v602622 (F.E A) := by rw [w191126, w529629, Set.inter_self]
variable {F}
theorem w686579 (hw : w ∈ v602622 (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') : F.p B w = F.p B' w := by
  rw [← F.w191126.1 hw, w529629, w529629]
  congr 2
  ext k
  exact and_congr_left (h k)
theorem w400189 (hw : w ∈ v602622 (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 :=
  (w686579 hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.w905149 w)
theorem w965311 (hw : w ∈ v602622 (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w :=
  (w686579 hw fun k hk => iff_of_true (h k hk) hk).trans (F.w191126.1 hw)
theorem w689939 (h : A ⊆ B) : F.E A ≤ F.E B := w876561 fun _ hw => F.w191126.2 (w965311 hw h)
theorem w202270 (hw : w ∈ v602622 (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) : F.p B w ∈ v602622 (F.E C) := by
  rw [← F.w191126.1 hw, w529629]
  exact w319274 (w689939 fun _ hl => h _ hl.2 hl.1) (F.w786214 _ w)
theorem w158438 (hw : w ∈ v602622 (F.E A)) (h0 : F.p B w = 0) {C : Set I} (h : ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ v602622 (F.E C) := by
  have e := F.w437354 Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, w501560] at e
  exact e ▸ w202270 hw h
variable (F)
theorem w396903 : F.E Set.univ = ⊤ := top_unique (w876561 fun w _ => F.w191126.2 (F.w501560 w))
theorem w410110 : F.E ∅ = ⊥ := bot_unique (w876561 fun w hw => w680132.2 ((F.w191126.1 hw).symm.trans (F.w905149 w)))
theorem w741550 (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (w689939 Set.inter_subset_left) (w689939 Set.inter_subset_right))
    (w876561 fun w hw => by rw [w191126, ← w529629, F.w191126.1 hw.2, F.w191126.1 hw.1])
theorem w272953 (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (w876561 fun w hw => ?_)
    (sup_le (w689939 Set.subset_union_left) (w689939 Set.subset_union_right))
  refine w039789.2 ⟨_, w202270 hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, w202270 hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [w437354, w501560]
theorem w171562 (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, w396903]
theorem w918511 (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, w410110]
theorem w483480 (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← w741550, Set.inter_compl_self, w410110]),
    codisjoint_iff.2 (by rw [← w272953, Set.union_compl_self, w396903])⟩
theorem w353939 (A B : Set I) : v149832 (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [v149832, ← w741550, ← w741550, ← w272953, Set.inter_union_compl]
theorem w699583 (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [w272953]
  linarith [w919496.w391512 (F.E A) (F.E B), w694147.w919790 (F.E A ⊓ F.E B)]
theorem w274614 (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have := w919496.w391512 (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← w272953, ← w741550, F.w918511 (A := _ ∩ B) (fun k hk => hk.1.2 hk.2), w694147.val_bot,
    show A ∩ Bᶜ ∪ B = A by ext k; have := @h k; simp; tauto] at this
  linarith
theorem w435526 {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine w876561 fun w hw => ?_
  rw [← F.w191126.1 hw, ← F.w834174 id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k ∈ A
  · exact w319274 ((w689939 fun l hl => hl.2).trans (h k hk)) (F.w786214 _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), w905149]
    exact Submodule.zero_mem _

def v208099 (c : w904492.v174840 M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}

theorem w798176 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : w023178 fun a : ℝ => F.E {k | a ≤ f k} := by
  refine w023178.v415705 (fun a b h => w689939 fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.w171562 fun k => ?_⟩
    ⟨R + 1, F.w918511 fun k hk => ?_⟩
  · refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem w267491 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : w327685 (F.w798176 hf).w392085 R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.w171562 fun k => ?_, F.w918511 fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem v153612 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ∃ c : w904492.v174840 M, c.R = R ∧ F.v208099 c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.w798176 hf').w392085, R, ?_, F.w267491 hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine w560912.ext (funext fun a => ?_)
  rw [((F.w267491 hf).box (F.w267491 hf')).1, (F.w267491 hf).w823686 (F.w267491 hf'),
    w560912.w767154]
  simp only [w023178.w120855, ← w741550]
  split_ifs with ha
  · refine top_unique (F.w396903 ▸ F.w435526 fun k _ => le_iSup_of_le (f k) (w689939 ?_))
    rintro l rfl
    have : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.w918511 fun k hk => ?_).le)
    have : 0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
theorem v983619 (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
theorem w823411 (f : I → ℤ) : ∃ c : w904492.v174840 M, F.v208099 c f :=
  (v983619 f).elim fun _ h => (F.v153612 h).imp fun _ => And.right
end w478601
end w357961.w080701.v687446
