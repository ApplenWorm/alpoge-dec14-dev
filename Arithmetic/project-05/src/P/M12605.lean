module

public import P.M74183
import P.M12953

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961.w080701
variable {Γ Δ Θ : Type}

theorem conj {Z Z' : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) (h' : DependsOn Z' (I : Set v642603))
    (hl : w294322 Z Z') : ∃ g : w328301, Renaming g.1 I ∧ w205776 g Z = Z' := by
  obtain ⟨g, hg, e⟩ := w855205 I Z Z' (w736670.1 h) (w736670.1 h') fun a => by
    have l := hl a
    rw [w432888 (w063112.w366782 h (w063112.w733382 Z (· = a))),
      w432888 (w063112.w366782 h' (w063112.w733382 Z' (· = a))), w631387, w631387, w932335.v780494, w932335.v780494,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold w515671
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩

theorem conj' {Z Z' : w131897 → Γ} (h : Loc Z) (h' : Loc Z') (hl : w294322 Z Z') : ∃ g : w328301, w205776 g Z = Z' :=
  let ⟨_, hI, hI'⟩ := w063112.w334028 h h'
  (conj hI hI' hl).imp fun _ => And.right

namespace w063112
theorem w058781 {Z Y : w131897 → Γ} {Z' Y' : w131897 → Δ} (h : Loc (v908891 Z Z')) (h' : Loc (v908891 Y Y'))
    (hl : w294322 (v908891 Z Z') (v908891 Y Y')) : ∃ g : w328301, w205776 g Z = Y ∧ w205776 g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩

open Classical in
theorem w955866 {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    w932335.v780494 (fun x => f x ≠ f' (e x)) = w932335.v780494 (fun x => f x ∈ A) - w932335.v780494 fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have w821279 : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← w836704 e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold w932335.v780494
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint w821279).symm.trans (congrArg Finset.card split.symm)
end w063112

theorem w872715 {Z Z' : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603))
    (h' : DependsOn Z' (I : Set v642603)) {ε : ℝ}
    (hl : ∀ A : Set Γ, v780494 (fun ω => Z ω ∈ A) - v780494 (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : w328301, Renaming g.1 I ∧ v780494 (fun ω => w205776 g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := w063112.w955866 (fun x => Z (v973109 I x)) fun x => Z' (v973109 I x)
  obtain ⟨g, hg, act⟩ := w707871 I e
  let g' : w328301 := ⟨g, I, hg⟩
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set v642603) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (w359708.w947243.1 (hg.2 _ _ (w359708.w947243.2 eq))))
  have move : (fun ω => w205776 g' Z ω ≠ Z' ω) = w205776 g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, w428642 g' ⟨I, dep⟩, w432888 dep, w432888 (w063112.w366782 h (w063112.w733382 Z (· ∈ A))),
    w432888 (w063112.w366782 h' (w063112.w733382 Z' (· ∈ A))), w631387, w631387, w631387, ← he]
  refine congrArg w932335.v780494 (funext fun x => ?_)
  have : w886509 I (g (v973109 I x)) = e x := (funext (act _)).trans (congrArg e (w063112.w465715 I x))
  rw [← w063112.w977548 h' (g _), this]

theorem w707265 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    ∃ g : w328301, w205776 g E = (fun ω => e (Z ω) (E ω)) ∧ w205776 g Z = Z :=
  let ⟨hu, hi⟩ := h.w381272 hE e
  w063112.w058781 (h.1.v908891 h.2.1) (hi.1.v908891 hi.2.1) (w063112.w083852 h hi (w063112.w664926 hE hu) fun _ => rfl)

theorem Renaming.w238273 {g : w328301} {I J : Finset v642603} (h : Renaming g.1 I) (hd : Disjoint I J) {Z : w131897 → Γ}
    (w512847 : DependsOn Z (J : Set v642603)) : w205776 g Z = Z :=
  funext fun ω => w512847 fun n hn => w359708.w741378.1 (h.v308409.1 ω) n (Finset.disjoint_right.1 hd hn)

namespace w063112
theorem w807743 (τ : ℕ → Equiv.Perm ℕ) (ω : w131897) (n : v642603) : (w266480 τ).symm ω n = ω (w066047 τ n) := rfl

theorem w419674 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, w066047 τ (w066047 τ n) = n) : (w266480 τ).symm = w266480 τ := by
  have : ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (this n.1 n.2).symm

theorem w192030 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, w066047 τ (w066047 τ n) = n) {S : Finset v642603}
    (fix : ∀ n ∉ S, w066047 τ n = n) : Renaming (w266480 τ) S := by
  rw [← w419674 inv]
  refine ⟨fun ω => w359708.w741378.2 fun n hn => ?_, fun ω ω' e => w359708.w947243.2 fun n hn => ?_⟩
  · exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine w359708.w947243.1 e (w066047 τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end w063112

theorem w617952.renaming {g : w328301} {I I' : Finset v642603} (h : w617952 g I I') : Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ w063112.w192030 inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← w063112.w419674 inv]
    exact (w266480 τ).symm_apply_apply ω

theorem w070184 (I J : Finset v642603) : ∃ (g : w328301) (I' : Finset v642603), Disjoint I' (I ∪ J) ∧ w617952 g I I' := by
  obtain ⟨σ, size, sq, w821279, fix⟩ := v970255 I J
  have inv : ∀ n, σ (σ n) = n := fun n => congrArg (fun p : Equiv.Perm v642603 => p n) sq
  have pair : ∀ n : v642603, ((n.1, (σ n).2) : v642603) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ : ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ : w066047 τ = σ := funext pair
  have inv' : ∀ n, w066047 τ (w066047 τ n) = n := hτ ▸ inv
  refine ⟨⟨w266480 τ, _, w063112.w192030 inv' (hτ ▸ fix)⟩, I.image σ, Finset.union_comm J I ▸ w821279,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'

theorem w617952.v006956 {g : w328301} {I I' J : Finset v642603} (h : w617952 g I I') (w513829 : Disjoint J (I ∪ I')) {Z : w131897 → Γ}
    (w512847 : DependsOn Z ((J ∪ I : Finset v642603) : Set v642603)) :
    DependsOn (w205776 g Z) ((J ∪ I' : Finset v642603) : Set v642603) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine w512847 fun n hn => ?_
  rw [hg, w063112.w807743, w063112.w807743]
  refine e (w066047 τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 w513829 hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn

namespace w063112
theorem w413485 {Z : w131897 → Γ} (h : Loc Z) (J : Finset v642603) :
    ∃ (g : w328301) (I' : Finset v642603), Disjoint J I' ∧ DependsOn (w205776 g Z) (I' : Set v642603) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := w070184 I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.v006956 (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end w063112

theorem w380137.w731748 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) :
    ∃ (g : w328301) (I : σ → Finset v642603), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (w205776 g (Z α)) (I α : Set v642603) := by
  obtain ⟨I, hI⟩ := Loc.v361912 h.1
  let c : σ → ℕ := fun α => Fintype.equivFin σ α
  have inj : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k w253013 _ _ using fun α => w828516 (c α) I
  have w821279 : Pairwise fun α β => Disjoint (I.image (v642603.v602423 (c α))) (I.image (v642603.v602423 (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (v642603.w613597 e).1).symm
  have dep : ∀ α, DependsOn (w205776 (k α) (Z α)) (I.image (v642603.v602423 (c α)) : Finset v642603) := fun α => by
    rw [w736670, v973332.w662836, ← w253013 α, w651897, v973332.w529775]
    exact w736670.1 fun _ _ e => congrFun (hI e) α
  have ind := w063112.w902886 dep w821279
  obtain ⟨g, hg⟩ := conj' (Loc.v361912 h.1) (Loc.v361912 ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (w063112.w846984 (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, w821279, fun α => ?_⟩
  have : w205776 g (Z α) = w205776 (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α

end w357961.w080701
