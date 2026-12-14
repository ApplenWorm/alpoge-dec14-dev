module

public import P.M74183

import P.M12953
import P.M67268

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace w357961.w080701

variable {Γ Δ Θ : Type}

theorem conj {Z Z' : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603))
    (h' : DependsOn Z' (I : Set v642603))
    (hl : w294322 Z Z') : ∃ g : w328301, Renaming g.1 I ∧ w205776 g Z = Z' := by
  classical
  obtain ⟨g, hg, w455624⟩ :=
    w855205 I Z Z' (w736670.1 h) (w736670.1 h') fun c => by
    have h := (w063112.w387598 h (· = c)).symm.trans
      ((hl c).trans (w063112.w387598 h' (· = c)))
    rw [w932335.v780494, w932335.v780494, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Nat.cast_inj] at h
    exact h
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => (w455624 _).symm.trans (congrArg Z' (g.apply_symm_apply ω))⟩

theorem conj' {Z Z' : w131897 → Γ} (h : Loc Z) (h' : Loc Z') (hl : w294322 Z Z') :
    ∃ g : w328301, w205776 g Z = Z' :=
  (w063112.w334028 h h').elim fun _ ⟨hI, hI'⟩ =>
    (conj hI hI' hl).imp fun _ => And.right

namespace w063112

theorem w058781 {Z Y : w131897 → Γ} {Z' Y' : w131897 → Δ} (h : Loc (v908891 Z Z')) (h' : Loc (v908891 Y Y'))
    (hl : w294322 (v908891 Z Z') (v908891 Y Y')) : ∃ g : w328301, w205776 g Z = Y ∧ w205776 g Z' = Y' :=
  (conj' h h' hl).imp fun _ hg => ⟨funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

open Classical in
theorem w955866 {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    w932335.v780494 (fun x => f x ≠ f' (e x)) = w932335.v780494 (fun x => f x ∈ A) - w932335.v780494 fun x => f' x ∈ A := by
  classical
  obtain ⟨e, -, he⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm X))
    (fun e => (Finset.univ.filter fun x => f x ≠ f' (e x)).card) Finset.univ_nonempty
  have key : ∀ x y, f x ≠ f' (e x) → f y ≠ f' (e y) → f' (e x) ≠ f y := by
    intro x y hx hy hxy
    refine (he _ (Finset.mem_univ (e * Equiv.swap x y))).not_gt ((Finset.card_le_card
      (t := (Finset.univ.filter fun x => f x ≠ f' (e x)).erase y) fun z hz => ?_).trans_lt
      (Finset.card_erase_lt_of_mem (by simpa using hy)))
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [Equiv.Perm.mul_apply] at hz
    rcases eq_or_ne z y with rfl | hzy
    · simp [hxy] at hz
    by_cases hzx : z = x
    · exact ⟨hzy, hzx ▸ hx⟩
    · exact ⟨hzy, by rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz⟩
  refine ⟨e, f '' {x | f x ≠ f' (e x)}, ?_⟩
  rw [← w836704 e (fun x => f' x ∈ f '' _)]
  simp only [w932335.v780494, ← sub_div, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : f x = f' (e x)
  · simp [hx]
  · have hA : f' (e x) ∉ f '' {x | f x ≠ f' (e x)} := fun ⟨y, hy, hyx⟩ => key x y hx hy hyx.symm
    simp [hx, hA]
    exact ⟨x, hx, rfl⟩

end w063112

theorem w872715 {Z Z' : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603))
    (h' : DependsOn Z' (I : Set v642603)) {ε : ℝ}
    (hl : ∀ A : Set Γ, v780494 (fun ω => Z ω ∈ A) - v780494 (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : w328301, Renaming g.1 I ∧ v780494 (fun ω => w205776 g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := w063112.w955866
    (fun b : w063112.w934409 I => Z (v973109 I b)) (fun b => Z' (v973109 I b))
  obtain ⟨g, hg, w112245⟩ := w707871 I e
  refine ⟨⟨g, I, hg⟩, hg, ?_⟩
  have w806241 : ∀ ω, w886509 I (g.symm ω) = e.symm (w886509 I ω) := fun ω => e.eq_symm_apply.2 <|
    funext fun n => (w112245 _ n).symm.trans (congrFun (g.apply_symm_apply ω) ↑n)
  have hpr : (v780494 fun ω => w205776 ⟨g, I, hg⟩ Z ω ≠ Z' ω) =
      v780494 fun ω => Z (v973109 I (e.symm (w886509 I ω))) ≠ Z' (v973109 I (w886509 I ω)) :=
    w063112.w262259 fun ω => by
      rw [← w806241, w063112.w977548 h, w063112.w977548 h']
      exact Iff.rfl
  have hA := hl A
  rw [w063112.w387598 h (· ∈ A), w063112.w387598 h' (· ∈ A), ← he,
    ← w063112.w836704 e.symm] at hA
  simp only [Equiv.apply_symm_apply] at hA
  rwa [hpr, w063112.w134808 (w824000 I)
    (fun b => Z (v973109 I (e.symm b)) ≠ Z' (v973109 I b))]

theorem w707265 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : ∃ g : w328301, w205776 g E = (fun ω => e (Z ω) (E ω)) ∧ w205776 g Z = Z :=
  let ⟨w745764, w773761⟩ := Indep.w381272 hE h e
  w063112.w058781 (Loc.v908891 h.1 h.2.1) (Loc.v908891 w773761.1 w773761.2.1)
    (w063112.w083852 h w773761 (w063112.w664926 hE w745764) fun _ => rfl)

theorem Renaming.w238273 {g : w328301} {I J : Finset v642603} (h : Renaming g.1 I) (hd : Disjoint I J)
    {Z : w131897 → Γ} (w512847 : DependsOn Z (J : Set v642603)) : w205776 g Z = Z :=
  funext fun ω => w512847 fun n hn =>
    congrFun (show _ = _ from h.v308409.1 ω) ⟨n, Finset.disjoint_right.1 hd hn⟩

namespace w063112

theorem w807743 (τ : ℕ → Equiv.Perm ℕ) (ω : w131897) (n : v642603) :
    (w266480 τ).symm ω n = ω (w066047 τ n) := rfl

theorem w419674 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, w066047 τ (w066047 τ n) = n) :
    (w266480 τ).symm = w266480 τ := by
  refine Equiv.ext fun ω => funext fun n => ?_
  rw [w807743]
  exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m)))
    ((Equiv.symm_apply_eq _).2 (congrArg Prod.snd (inv ((n.1, n.2) : v642603))).symm).symm

theorem w192030 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, w066047 τ (w066047 τ n) = n)
    {S : Finset v642603} (fix : ∀ n ∉ S, w066047 τ n = n) : Renaming (w266480 τ) S := by
  rw [← w419674 inv]
  refine ⟨fun ω => ?_, fun ω ω' h => ?_⟩
  · unfold w357961.v187697
    rw [Setoid.ker_def]
    funext n
    rw [w807743]
    exact eq_of_heq (congr_arg_heq ω (fix n n.2))
  · unfold w357961.w253013 at h ⊢
    rw [Setoid.ker_def] at h ⊢
    funext n
    have hmem : w066047 τ n ∈ S := by_contra fun hm => hm ((inv n).symm.trans (fix _ hm) ▸ n.2)
    rw [w807743, w807743]
    exact congrFun h ⟨_, hmem⟩

end w063112

private theorem v983619 (I : Finset v642603) : ∃ N, 0 < N ∧ ∀ n ∈ I, n.2 < N :=
  ⟨I.sup (fun n : v642603 => n.2) + 1, Nat.succ_pos _,
    fun _ hn => Nat.lt_succ_of_le (Finset.le_sup (f := fun n : v642603 => n.2) hn)⟩

private noncomputable def w256599 (I : Finset v642603) (d k m : ℕ) : ℕ :=
  open Classical in if (k, m) ∈ I then m + d else if d ≤ m ∧ (k, m - d) ∈ I then m - d else m

private theorem w412780 (I : Finset v642603) {d : ℕ} (hI : ∀ n ∈ I, n.2 < d) :
    ∃ g : w328301, w617952 g I (I.image (fun n : v642603 => (n.1, n.2 + d))) := by
  have inv : ∀ k, Function.Involutive (w256599 I d k) := fun k m => by
    by_cases h1 : (k, m) ∈ I
    · have h2 : (k, m + d) ∉ I := fun h => absurd (hI _ h) (Nat.not_lt.2 (Nat.le_add_left d m))
      simp [w256599, h1, h2]
    · by_cases h2 : d ≤ m ∧ (k, m - d) ∈ I <;> simp [w256599, h1, h2]
  let τ : ℕ → Equiv.Perm ℕ := fun k => (inv k).toPerm _
  have hτ : ∀ n : v642603, w066047 τ (w066047 τ n) = n := fun n => Prod.ext rfl (inv n.1 n.2)
  have hoff : ∀ n, n ∉ I → n ∉ I.image (fun n : v642603 => (n.1, n.2 + d)) → w066047 τ n = n :=
    fun n h1 h2 => Prod.ext rfl <| show w256599 I d n.1 n.2 = n.2 by
    have h3 : ¬ (d ≤ n.2 ∧ (n.1, n.2 - d) ∈ I) := fun ⟨hle, hmem⟩ =>
      h2 (Finset.mem_image.2 ⟨_, hmem, Prod.ext rfl (Nat.sub_add_cancel hle)⟩)
    simp only [w256599, show ((n.1, n.2) : v642603) ∉ I from h1, h3, ite_false]
  refine ⟨⟨w266480 τ, ⟨_, w063112.w192030 hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n)⟩⟩, τ, rfl, hτ,
    Finset.image_congr fun n hn => Prod.ext rfl ?_, hoff⟩
  show w256599 I d n.1 n.2 = n.2 + d
  simp only [w256599, show ((n.1, n.2) : v642603) ∈ I from hn, ite_true]

theorem w617952.renaming {g : w328301} {I I' : Finset v642603} (h : w617952 g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, hτ, -, hoff⟩ := h
  refine ⟨hg ▸ w063112.w192030 hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n), Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, hg, OneMemClass.coe_one, mul_eq_one_iff_eq_inv, Equiv.Perm.inv_def,
    w063112.w419674 hτ]

theorem w070184 (I J : Finset v642603) :
    ∃ (g : w328301) (I' : Finset v642603), Disjoint I' (I ∪ J) ∧ w617952 g I I' := by
  obtain ⟨N, -, hlt⟩ := v983619 (I ∪ J)
  obtain ⟨g, hg⟩ := w412780 I (d := N) fun n hn => hlt n (Finset.mem_union_left _ hn)
  refine ⟨g, _, Finset.disjoint_left.2 fun n hn hn' => ?_, hg⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact Nat.not_lt.2 (Nat.le_add_left N m.2) (hlt _ hn')

theorem w617952.v006956 {g : w328301} {I I' J : Finset v642603} (h : w617952 g I I') (w513829 : Disjoint J (I ∪ I'))
    {Z : w131897 → Γ} (w512847 : DependsOn Z ((J ∪ I : Finset v642603) : Set v642603)) :
    DependsOn (w205776 g Z) ((J ∪ I' : Finset v642603) : Set v642603) := by
  obtain ⟨τ, hg, -, w102701, hoff⟩ := h
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hg]
  refine w512847 fun n hn => ?_
  rw [w063112.w807743, w063112.w807743]
  refine hω _ ?_
  rcases Finset.mem_union.1 hn with hn | hn
  · rw [(Finset.notMem_union.1 (Finset.disjoint_left.1 w513829 hn)).elim (hoff n)]
    exact Finset.mem_union_left _ hn
  · exact Finset.mem_union_right _ (w102701 ▸ Finset.mem_image_of_mem _ hn)

private theorem w246169 {g : w328301} {I I' : Finset v642603} (h : w617952 g I I')
    {Z : w131897 → Γ} (w512847 : DependsOn Z ↑I) : DependsOn (w205776 g Z) ↑I' := by
  simpa using w617952.v006956 h (J := ∅) (by simp) (by simpa using w512847)

theorem w063112.w413485 {Z : w131897 → Γ} (h : Loc Z) (J : Finset v642603) :
    ∃ (g : w328301) (I' : Finset v642603), Disjoint J I' ∧ DependsOn (w205776 g Z) (I' : Set v642603) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := w070184 I J
  exact ⟨g, I', (Disjoint.mono_right Finset.subset_union_right hd).symm,
    w246169 hg hI⟩

theorem w380137.w731748 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α}
    (h : w380137 Z) : ∃ (g : w328301) (I : σ → Finset v642603), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (w205776 g (Z α)) (I α : Set v642603) := by
  classical
  choose K hK using h.1
  obtain ⟨N, hN, hlt⟩ := v983619 (Finset.univ.biUnion K)
  let idx := Fintype.equivFin σ
  let I : σ → Finset v642603 := fun α =>
    (Finset.univ.biUnion K).image fun n : v642603 => (n.1, n.2 + ((idx α : ℕ) + 1) * N)
  choose g' hg' using fun α => w412780 (Finset.univ.biUnion K)
    (d := ((idx α : ℕ) + 1) * N) fun n hn =>
      (hlt n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have w578199 : ∀ α, DependsOn (w205776 (g' α) (Z α)) ↑(I α) := fun α => w246169 (hg' α)
    ((hK α).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem K (Finset.mem_univ α))))
  have hdisj : Pairwise fun α β => Disjoint (I α) (I β) := fun α β w713276 =>
    Finset.disjoint_left.2 fun x hα hβ => w713276 (idx.injective (Fin.ext (by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hα
      obtain ⟨m, hm, he⟩ := Finset.mem_image.1 hβ
      have h2 := congrArg (· / N) (congrArg Prod.snd he)
      simp only [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (hlt n hn),
        Nat.div_eq_of_lt (hlt m hm)] at h2
      omega)))
  have hindep := w063112.w902886 w578199 hdisj
  have w789555 : w294322 (fun ω α => Z α ω) (fun ω α => w205776 (g' α) (Z α) ω) := fun c => by
    simp only [funext_iff, h.2 c, hindep.2 c,
      fun α => w063112.w846984 (h.1 α) (g' α) (c α)]
  obtain ⟨g, hg⟩ := conj' (Loc.v361912 h.1) (Loc.v361912 hindep.1) w789555
  exact ⟨g, I, hdisj, fun α =>
    (funext fun ω => congrFun (congrFun hg ω) α : w205776 g (Z α) = w205776 (g' α) (Z α)) ▸ w578199 α⟩

end w357961.w080701
