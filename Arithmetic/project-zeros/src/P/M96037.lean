module

public import P.M67033
public import P.M41945
public import P.M18295

@[expose] public section

noncomputable section

namespace w920300.w403676.w364719

open w357961 w357961.v746865 Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace w071471

attribute [-instance] AddCommGroup.toIntModule

variable {T : v556251}

def v602423 (ι : Type) [DecidableEq ι] {k : ℕ} (j : Fin k) : Matrix (ι × Fin k) ι ℤ :=
  Matrix.of fun p i => if p = (i, j) then 1 else 0

def w582651 (ι : Type) [DecidableEq ι] (k n : ℕ) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.2 : ℕ) < n then 1 else 0

theorem w815076 (j : Fin k) (y : ι → T.tov747052.W) (p : ι × Fin k) :
    v089970 T.tov747052.W (v602423 ι j) y p = if p.2 = j then y p.1 else 0 := by
  obtain ⟨a, b⟩ := p
  rw [w830422]
  by_cases h : b = j
  · subst h
    rw [Finset.sum_eq_single a (fun i _ hi => by
        rw [v602423, Matrix.of_apply, if_neg (fun e => hi (Prod.mk.inj e).1.symm)]
        exact T.tov747052.mod.zero_smul _) (fun ha => absurd (Finset.mem_univ a) ha)]
    rw [v602423, Matrix.of_apply, if_pos rfl, if_pos (rfl : (a, b).2 = b)]
    exact T.tov747052.mod.one_smul _
  · rw [if_neg (show (a, b).2 ≠ j from h)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [v602423, Matrix.of_apply, if_neg (fun e => h (Prod.mk.inj e).2)]
    exact T.tov747052.mod.zero_smul _

theorem w214700 (n : ℕ) (x : ι × Fin k → T.tov747052.W)
    (p : ι × Fin k) : v089970 T.tov747052.W (w582651 ι k n) x p = if (p.2 : ℕ) < n then x p else 0 := by
  rw [w830422, Finset.sum_eq_single p (fun q _ hq => by
      rw [w582651, Matrix.diagonal_apply_ne _ (Ne.symm hq)]
      exact T.tov747052.mod.zero_smul _) (fun hp => absurd (Finset.mem_univ p) hp), w582651,
    Matrix.diagonal_apply_eq]
  by_cases h : (p.2 : ℕ) < n
  · rw [if_pos h, if_pos h]
    exact T.tov747052.mod.one_smul _
  · rw [if_neg h, if_neg h]
    exact T.tov747052.mod.zero_smul _

theorem w442385 (x : ι × Fin k → T.tov747052.W) :
    ∑ j, v089970 T.tov747052.W (v602423 ι j) (x ∘ fun i => (i, j)) = x := by
  funext p
  rw [Finset.sum_apply]
  simp [w815076]

omit [Fintype ι] in
theorem w161786 (m : Fin k) : low ι m = w582651 ι k m := by
  unfold low w582651
  congr 1

theorem v089462 (J : Fin k → T.Sub ι) (x : ι × Fin k → T.tov747052.W) :
    x ∈ (v747052.Sub.v361912 J).1 ↔ ∀ j, (x ∘ fun i => (i, j)) ∈ (J j).1 :=
  v747052.Sub.v089462

theorem w077590 (J : Fin k → T.Sub ι) :
    v747052.Sub.v361912 J = Finset.univ.sup fun j => (J j).map (v602423 ι j) := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · show (v747052.Sub.v361912 J).1 ≤ (Finset.univ.sup fun j => (J j).map (v602423 ι j)).1
    rw [v747052.Sub.w797022]
    intro x hx
    rw [← w442385 x]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => ((J j).map (v602423 ι j)).1) (Finset.mem_univ j)
        (Submodule.mem_map_of_mem ((v089462 J x).1 hx j))
  · show ((J j).map (v602423 ι j)).1 ≤ (v747052.Sub.v361912 J).1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    refine (v089462 J _).2 fun j' => ?_
    by_cases h : j' = j
    · subst h
      have e : (v089970 T.tov747052.W (v602423 ι j') y ∘ fun i => (i, j')) = y := by
        funext i
        simp [w815076]
      exact (congrArg (· ∈ (J j').1) e).mpr hy
    · have e : (v089970 T.tov747052.W (v602423 ι j) y ∘ fun i => (i, j')) = 0 := by
        funext i
        simp [w815076, h]
      exact (congrArg (· ∈ (J j').1) e).mpr (J j').1.zero_mem

theorem w865597 (n : ℕ) (x : ι × Fin k → T.tov747052.W) :
    x ∈ (v747052.Sub.v663963 (w582651 ι k n) (⊥ : T.Sub (ι × Fin k))).1 ↔
      ∀ p : ι × Fin k, (p.2 : ℕ) < n → x p = 0 := by
  show v089970 T.tov747052.W (w582651 ι k n) x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.tov747052.W)) ↔ _
  rw [Submodule.mem_bot, funext_iff]
  refine forall_congr' fun p => ?_
  rw [w214700]
  by_cases h : (p.2 : ℕ) < n <;> simp [h]

theorem w653410 (m : Fin k) (x : ι × Fin k → T.tov747052.W) :
    x ∈ (v747052.Sub.v663963 (w128794 ι m) (⊥ : T.Sub ι)).1 ↔ ∀ i, x (i, m) = 0 := by
  show v089970 T.tov747052.W (w128794 ι m) x ∈ (⊥ : Submodule ℤ (ι → T.tov747052.W)) ↔ _
  rw [Submodule.mem_bot, w128794, w491894, funext_iff]
  exact Iff.rfl

theorem w389277 (S : T.Sub (ι × Fin k)) :
    S ≤ v747052.Sub.v663963 (w582651 ι k 0) (⊥ : T.Sub (ι × Fin k)) := by
  show S.1 ≤ (v747052.Sub.v663963 (w582651 ι k 0) (⊥ : T.Sub (ι × Fin k))).1
  intro x _
  rw [w865597]
  intro p hp
  exact absurd hp (Nat.not_lt_zero _)

theorem w429458 : v747052.Sub.v663963 (w582651 ι k k) (⊥ : T.Sub (ι × Fin k)) = ⊥ := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [w865597]
  show _ ↔ x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.tov747052.W))
  rw [Submodule.mem_bot]
  constructor
  · intro h
    funext p
    exact h p p.2.isLt
  · rintro rfl p _
    rfl

theorem w306401 (m : Fin k) :
    v747052.Sub.v663963 (w582651 ι k m) (⊥ : T.Sub (ι × Fin k)) ⊓ v747052.Sub.v663963 (w128794 ι m) (⊥ : T.Sub ι) =
      v747052.Sub.v663963 (w582651 ι k ((m : ℕ) + 1)) (⊥ : T.Sub (ι × Fin k)) := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  show x ∈ (v747052.Sub.v663963 (w582651 ι k m) (⊥ : T.Sub (ι × Fin k))).1 ⊓
      (v747052.Sub.v663963 (w128794 ι m) (⊥ : T.Sub ι)).1 ↔ _
  rw [Submodule.mem_inf, w865597, w653410, w865597]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · exact h1 p hp
    · have e : p = (p.1, m) := Prod.ext rfl (Fin.ext hp)
      rw [e]
      exact h2 p.1
  · intro h
    exact ⟨fun p hp => h p (Nat.lt_succ_of_lt hp), fun i => h (i, m) (Nat.lt_succ_self _)⟩

theorem w981752 (J : Fin k → T.Sub ι) (m : Fin k) {S : T.Sub (ι × Fin k)}
    (hS : S ≤ v747052.Sub.v361912 J) : S.map (w128794 ι m) ≤ J m := by
  have hS' : S.1 ≤ (v747052.Sub.v361912 J).1 := hS
  show (S.map (w128794 ι m)).1 ≤ (J m).1
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  have h := (v089462 J x).1 (hS' hx) m
  rwa [w128794, w491894]

end w071471

open w071471

theorem w360996 (T : v556251) (J : Fin k → T.Sub ι) (w513829 : ∀ v, J v ∈ T.C ι) :
    v747052.Sub.v361912 J ∈ T.C (ι × Fin k) := by
  rw [w077590]
  exact Finset.sup_induction (p := fun S => S ∈ T.C (ι × Fin k)) (T.bot_mem' _)
    (fun _ ha _ hb => (T.C _).supClosed ha hb) fun j _ => T.w944867 _ _ (w513829 j)

theorem w474194 (T : v556251) (J : Fin k → T.Sub ι) (w513829 : ∀ v, J v ∈ T.C ι)
    {B : T.Sub (ι × Fin k)} (hB : B ∈ T.C (ι × Fin k)) (w517688 : B ≤ v747052.Sub.v361912 J) (W : Fin k → T.Sub ι)
    (hW : ∀ m, W m ≤ (B ⊓ v747052.Sub.v663963 (low ι m) ⊥).map (w128794 ι m)) :
    T.rel (v747052.Sub.v361912 J) B ≤ ∑ m, T.rel (J m) (W m) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0∞, ∀ i (h : i < k), g i = T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) :=
    ⟨fun i => if h : i < k then T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) else 0, fun i h => dif_pos h⟩
  have key : ∀ n, n ≤ k → T.rel (v747052.Sub.v361912 J) B ≤ (∑ i ∈ Finset.range n, g i) +
      T.rel (v747052.Sub.v361912 J ⊓ v747052.Sub.v663963 (w582651 ι k n) ⊥)
        (B ⊓ v747052.Sub.v663963 (w582651 ι k n) ⊥) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add, inf_eq_left.2 (w389277 _),
        inf_eq_left.2 (w389277 _)]
    | succ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m : Fin k, (m : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
      have ih' := ih (Nat.le_of_lt m.isLt)
      have hgm : g m = T.rel (J m) (W m) := hg m m.isLt
      have hA : v747052.Sub.v361912 J ⊓ v747052.Sub.v663963 (w582651 ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.w088030 _ _ (w360996 T J w513829) _ (T.bot_mem' _)
      have hB' : B ⊓ v747052.Sub.v663963 (w582651 ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.w088030 _ _ hB _ (T.bot_mem' _)
      have hle : B ⊓ v747052.Sub.v663963 (w582651 ι k m) ⊥ ≤ v747052.Sub.v361912 J ⊓ v747052.Sub.v663963 (w582651 ι k m) ⊥ :=
        inf_le_inf_right _ w517688
      have split := w865360 T hA hB' hle (w128794 ι m)
      rw [inf_assoc, inf_assoc, w306401] at split
      have w939007 := hW m
      rw [w161786] at w939007
      have w428092 : T.rel ((v747052.Sub.v361912 J ⊓ v747052.Sub.v663963 (w582651 ι k m) ⊥).map (w128794 ι m))
          ((B ⊓ v747052.Sub.v663963 (w582651 ι k m) ⊥).map (w128794 ι m)) ≤ T.rel (J m) (W m) :=
        (w842836.w473026 T (w981752 J m inf_le_left)).trans
          (w842836.w895721 T w939007)
      rw [Finset.sum_range_succ, hgm, add_assoc]
      refine ih'.trans ?_
      rw [split]
      exact add_le_add le_rfl (add_le_add w428092 le_rfl)
  have hk := key k le_rfl
  rw [w429458, inf_bot_eq, inf_bot_eq, T.w644840 (le_refl (⊥ : T.Sub (ι × Fin k))),
    add_zero] at hk
  refine hk.trans (le_of_eq ?_)
  rw [Finset.sum_range fun i => g i]
  exact Finset.sum_congr rfl fun m _ => hg m m.isLt

end w920300.w403676.w364719
