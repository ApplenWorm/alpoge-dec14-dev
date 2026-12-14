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
theorem w425913 (w : M.W) : w ∈ v602622 (⊤ : M.Sub Unit) := Submodule.mem_top
theorem w680132 {w : M.W} : w ∈ v602622 (⊥ : M.Sub Unit) ↔ w = 0 :=
  (Submodule.mem_bot K).trans ⟨fun h => congrFun h (), fun h => h ▸ rfl⟩
theorem w362631 {S T : M.Sub Unit} {w : M.W} : w ∈ v602622 (S ⊓ T) ↔ w ∈ v602622 S ∧ w ∈ v602622 T := Iff.rfl
theorem w039789 {S T : M.Sub Unit} {w : M.W} :
    w ∈ v602622 (S ⊔ T) ↔ ∃ u ∈ v602622 S, ∃ v ∈ v602622 T, u + v = w := by
  refine ⟨fun hw => ?_, fun ⟨u, hu, v, w573381, e⟩ => Submodule.mem_sup.2 ⟨_, hu, _, w573381, e ▸ rfl⟩⟩
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hw
  exact ⟨y (), hy, z (), hz, congrFun e ()⟩
theorem w089527 {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, v602622 (A j) ≤ T) : v602622 (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => v602622 S ≤ T) ?_ ?_ h
  · intro w hw; rw [w680132.1 hw]; exact T.zero_mem
  · intro S hS S' hS' w hw
    obtain ⟨u, hu, v, w573381, rfl⟩ := w039789.1 hw; exact T.add_mem (hS hu) (hS' w573381)
theorem w778425 (S : M.Sub Unit) : w264436 (fun _ : Unit => S) = S :=
  v747052.Sub.ext fun x => (w380618 _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem w800774 {u : M.tov747052.w775052} (hu : u * u = u) {w : M.W} :
    w ∈ v602622 (v747052.Sub.v945542 u ⊤) ↔ u.1 w = w := by
  refine ⟨fun ⟨x, _, e⟩ => ?_, fun h => ⟨fun _ => w, Submodule.mem_top, funext fun _ => h⟩⟩
  obtain rfl : u.1 (x ()) = w := congrFun e ()
  exact LinearMap.congr_fun (congrArg Subtype.val hu) _
macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
  Set.mem_compl_iff, Set.mem_univ, Pi.neg_apply, true_and] at *; omega))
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
  simp only [P, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.w775305, hl]) (by simp)]
  split_ifs <;> simp_all [F.idem]
theorem w321106 : F.P Set.univ = 1 := by simp [P, F.sum]
theorem w219678 : F.P ∅ = 0 := by simp [P]
theorem w453250 (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  classical
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp_all
theorem w255032 {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A <;> simp [hk, Finset.sum_ite_eq]
theorem w529629 (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w := by
  rw [p, p, p, ← w516006]; rfl
theorem w501560 (w : M.W) : F.p Set.univ w = w := by rw [p, w321106]; rfl
theorem w905149 (w : M.W) : F.p ∅ w = 0 := by rw [p, w219678]; rfl
theorem w437354 (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w := by
  rw [p, p, p, ← F.w453250 A B]; rfl
theorem w834174 {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have e := F.w255032 h (Finset.univ.image h) A
  rw [show A ∩ {k | h k ∈ Finset.univ.image h} = A by ext; simp] at e
  simp only [p, ← e, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
theorem w191126 : w ∈ v602622 (F.E A) ↔ F.p A w = w :=
  w800774 (by rw [w516006, Set.inter_self])
theorem w786214 (A : Set I) (w : M.W) : F.p A w ∈ v602622 (F.E A) :=
  F.w191126.2 (by rw [w529629, Set.inter_self])
variable {F}
private theorem w596102 (hw : w ∈ v602622 (F.E A)) : F.p B w = F.p (B ∩ A) w := by
  rw [← F.w529629, F.w191126.1 hw]
theorem w686579 (hw : w ∈ v602622 (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') :
    F.p B w = F.p B' w := by
  rw [w596102 hw, w596102 (B := B') hw, show B ∩ A = B' ∩ A from Set.ext fun k =>
    ⟨fun ⟨h1, h2⟩ => ⟨(h k h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h k h2).2 h1, h2⟩⟩]
theorem w400189 (hw : w ∈ v602622 (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 := by
  rw [w686579 hw (B' := ∅) fun k hk => iff_false_intro (h k hk), F.w905149]
theorem w965311 (hw : w ∈ v602622 (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w := by
  rw [w686579 hw (B' := Set.univ) fun k hk => iff_true_intro (h k hk), F.w501560]
theorem w689939 (h : A ⊆ B) : F.E A ≤ F.E B :=
  w876561 fun _ hw => F.w191126.2 (w965311 hw fun _ hk => h hk)
theorem w202270 (hw : w ∈ v602622 (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) :
    F.p B w ∈ v602622 (F.E C) := by
  rw [F.w191126, F.w529629, w596102 hw, w596102 (B := B) hw, show C ∩ B ∩ A = B ∩ A from Set.ext fun k =>
    ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h k h2 h1, h1⟩, h2⟩⟩]
theorem w158438 (hw : w ∈ v602622 (F.E A)) (h0 : F.p B w = 0) {C : Set I}
    (h : ∀ k ∈ A, k ∉ B → k ∈ C) : w ∈ v602622 (F.E C) := by
  have e : F.p Bᶜ w = w := by
    have := F.w437354 Set.univ B w
    rwa [Set.univ_inter, Set.univ_inter, h0, zero_add, F.w501560] at this
  rw [F.w191126, ← e, F.w529629]
  exact w686579 hw fun k hk => ⟨fun h' => h'.2, fun h' => ⟨h k hk h', h'⟩⟩
variable (F)
theorem w396903 : F.E Set.univ = ⊤ := by rw [E, w321106, v747052.Sub.w830938]
theorem w410110 : F.E ∅ = ⊥ := by rw [E, w219678, v747052.Sub.w661116]
theorem w741550 (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B := by
  refine le_antisymm (le_inf (w689939 Set.inter_subset_left) (w689939 Set.inter_subset_right)) ?_
  refine w876561 fun w hw => F.w191126.2 ?_
  rw [← F.w529629, F.w191126.1 (w362631.1 hw).2, F.w191126.1 (w362631.1 hw).1]
theorem w272953 (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (w876561 fun w hw => w039789.2 ⟨_, w202270 hw fun k _ h => h.2, _,
    w202270 hw fun k hk h => hk.resolve_left h.2, (F.w437354 _ A w).trans (F.w191126.1 hw)⟩)
    (sup_le (w689939 Set.subset_union_left) (w689939 Set.subset_union_right))
theorem w171562 (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, w396903]
theorem w918511 (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, w410110]
theorem w483480 (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← w741550, Set.inter_compl_self, w410110]),
    codisjoint_iff.2 (by rw [← w272953, Set.union_compl_self, w396903])⟩
theorem w353939 (A B : Set I) : v149832 (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [v149832, ← w741550, ← w741550, ← w272953, Set.inter_union_compl]
theorem w699583 (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [w272953, ← w919496.w391512]; linarith [w694147.w919790 (F.E A ⊓ F.E B)]
theorem w274614 (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have e := w919496.w391512 (F.E B) (F.E (A ∩ Bᶜ))
  have u : B ∪ A ∩ Bᶜ = A := Set.union_diff_cancel h
  rw [← w272953, ← w741550, F.w918511 (A := B ∩ (A ∩ Bᶜ)) fun k hk => hk.2.2 hk.1,
    w694147.val_bot, u] at e
  linarith
theorem w435526 {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine w876561 fun w hw => ?_
  rw [← F.w191126.1 hw, ← F.w834174 id A w]
  refine Submodule.sum_mem _ fun m _ => w319274 ?_ (F.w786214 _ w)
  by_cases hm : m ∈ A
  · exact (w689939 fun k hk => hk.2).trans (h m hm)
  · exact (F.w918511 (A := A ∩ {k | id k = m}) fun k ⟨h1, h2⟩ => hm (h2 ▸ h1)).trans_le bot_le
private theorem w869030 (A : Set I) : F.E A = ⨆ k ∈ Finset.univ, ⨆ _ : k ∈ A, F.E {k} :=
  le_antisymm (F.w435526 fun k hk => le_iSup₂_of_le k (Finset.mem_univ k) (le_iSup_of_le hk le_rfl))
    (iSup₂_le fun _ _ => iSup_le fun hk => w689939 (Set.singleton_subset_iff.2 hk))

def v208099 (c : w904492.v174840 M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}
theorem w798176 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    w023178 fun a : ℝ => F.E {k | a ≤ f k} := by
  rw [show (fun a : ℝ => F.E {k | a ≤ f k}) = _ from funext fun a => F.w869030 _]
  exact w560912.w792011 _ _ _ (by simpa [w396903] using (F.w869030 Set.univ).symm)
theorem w267491 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    w327685 (F.w798176 hf).w392085 R := by
  refine ⟨fun a => ?_, F.w171562 fun k => ?_, F.w918511 fun k => ?_⟩
  · simp only [w023178.w120855, Int.cast_le, Int.ceil_le]
  · simp only [Set.mem_ofPred_eq]; exact_mod_cast (abs_le.1 (hf k)).1
  · simp only [Set.mem_ofPred_eq, not_le]
    exact_mod_cast Int.lt_add_one_of_le (abs_le.1 (hf k)).2
theorem v153612 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ∃ c : w904492.v174840 M, c.R = R ∧ F.v208099 c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => (abs_neg (f k)).trans_le (hf k)
  refine ⟨⟨(F.w798176 hf).w392085, (F.w798176 hf').w392085, R, ?_, F.w267491 hf⟩, rfl,
    fun a => ⟨rfl, by simp⟩⟩
  refine w560912.w750518 ((Set.countable_range (Int.cast : ℤ → ℝ)).dense_compl ℝ) fun a ha => ?_
  have e : {k | -a ≤ ((-f) k : ℝ)} = {k | a ≤ (f k : ℝ)}ᶜ := Set.ext fun k => by
    simp only [Pi.neg_apply, Int.cast_neg, neg_le_neg_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      not_le]
    exact (le_iff_lt_or_eq).trans (or_iff_left fun e => ha ⟨f k, e⟩)
  show IsCompl (F.E {k | a ≤ (f k : ℝ)}) (F.E {k | -a ≤ ((-f) k : ℝ)})
  rw [e]; exact F.w483480 _
theorem v983619 (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  refine ⟨∑ k, (f k).natAbs, fun k => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.single_le_sum (f := fun k => (f k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)
theorem w823411 (f : I → ℤ) : ∃ c : w904492.v174840 M, F.v208099 c f := by
  obtain ⟨R, hR⟩ := v983619 f
  exact (F.v153612 hR).imp fun _ h => h.2
end w478601
end w357961.w080701.v687446
