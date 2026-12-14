module

public import P.M22798
public import P.M93310
public import P.M71736
public import P.M47491
public import P.M42796
public import P.M10057
public import P.M01645
public import P.M58996
public import P.M04517
public import P.M81169

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w052532
open w357961 w357961.w080701 w357961.w560388 w903466 w883580 w883580.Field w883580.Field.v690086
open w920300.v476373.w275940 w920300.v476373.w671407

section w911996

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

theorem w400886 {κ : Type} [DecidableEq κ] {k : κ} {B : Finset κ} (w892758 : k ∉ B) (i : κ) :
    insert i (insert k B) = insert i B ∪ (if i = k then ∅ else {k}) ∧
      Disjoint (insert i B) (if i = k then ∅ else {k}) := by
  by_cases h : i = k
  · subst h
    simp
  · rw [if_neg h]
    refine ⟨?_, Finset.disjoint_singleton_right.2 ?_⟩
    · ext l
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    · simp [w892758, Ne.symm h]

include S in
theorem v200390 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, w849085 n (a i))
    (w118788 : ∀ k l τ, k ≠ l → w883580.Cone.v376252 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → w131897 → ZMod (p ^ n)} (hE : ∀ τ, w369767 (E τ)) {X : w131897 → κ × T → ZMod (p ^ n)} (hX : w369767 X)
    (k : κ) (B : Finset κ) (w892758 : k ∉ B) :
    w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 (insert k B)) α.2) X =
      w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 B) α.2) X ⊞₂
        w883580.Cone.v896483 S n (fun α => v512875 a (if α.1 = k then ∅ else {k}) α.2) (v761929 k X) := by
  have hs : ∀ (C : κ × T → Finset κ) α, w849085 n (v512875 a (C α) α.2) := fun C α => w538534 a ha _ _
  have w617340 := w947846 S k hX (A := fun α => v512875 a {k} α.2) (fun α => w538534 a ha _ _) fun _ _ _ _ _ => le_rfl
  have hU : w369767 (v761929 k X) := w617340.1
  set U := w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 B) α.2) X with w563258
  set w123946 := w883580.Cone.v896483 S n (fun α => v512875 a (if α.1 = k then ∅ else {k}) α.2) (v761929 k X) with w215668
  set w801339 := w883580.Cone.v896483 S n (fun α => v512875 a (if α.1 = k then ∅ else {k}) α.2) X with w082912
  set x := w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 (insert k B)) α.2) X with hxd
  have hx : x = U ⊞₂ w801339 := by
    rw [hxd, w563258, w082912, ← w883580.Cone.w422331 S (fun α => w538534 a ha _ _) (fun α => w538534 a ha _ _) hX]
    congr 1
    funext α
    simp only [Pi.add_apply]
    rw [(w400886 w892758 α.1).1, w129481 a (w400886 w892758 α.1).2]
  have w088047 : w530770 U w801339 = 0 := by
    rw [w563258, w082912, w557115 S a ha w118788 hE hX]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.disjoint_iff_inter_eq_empty.1 (w400886 w892758 α.1).2, Finset.sum_empty]
  have hQ : w530770 w801339 w801339 = w530770 w123946 w123946 := by
    rw [w082912, w215668, w557115 S a ha w118788 hE hX, w557115 S a ha w118788 hE hU]
  have w697620 : w530770 U w123946 ≤ 0 := by
    have hVs : ∀ i, insert i B ⊆ (if i = k then Finset.univ else Finset.univ.erase k) := by
      intro i
      by_cases h : i = k
      · rw [if_pos h]
        exact Finset.subset_univ _
      · rw [if_neg h]
        intro l hl
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_insert.1 hl with h' | h'
        · exact h h'.symm
        · exact w892758 h'
    have w833412 : w883580.Cone.v896483 S n (fun α => v512875 a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) X =
        U ⊞₂ w883580.Cone.v896483 S n
          (fun α => v512875 a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X := by
      rw [w563258, ← w883580.Cone.w422331 S (fun α => w538534 a ha _ _) (fun α => w538534 a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← w129481 a Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hVs α.1)]
    have w098767 := (w947846 S k hX
      (A := fun α => v512875 a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (fun α => w538534 a ha _ _)
      fun i τ m μ _ => w090531 a (by rw [if_pos rfl]; exact Finset.subset_univ _) τ m μ).2
    have h0 : w530770 w123946 (w883580.Cone.v896483 S n
        (fun α => v512875 a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (v761929 k X)) = 0 := by
      rw [w215668, w557115 S a ha w118788 hE hU]
      refine Finset.sum_eq_zero fun α _ => ?_
      by_cases h : α.1 = k
      · rw [if_pos h, if_pos h, Finset.empty_inter, Finset.sum_empty]
      · rw [if_neg h, if_neg h, Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), Finset.sum_empty]
    have hR : 0 ≤ w530770 w123946 (w883580.Cone.v896483 S n
        (fun α => v512875 a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X) :=
      w009962 S (fun α => w538534 a ha _ _) (fun α => w538534 a ha _ _) hU hX
    have w046396 := w903466.w828581 w123946 U (w883580.Cone.v896483 S n
      (fun α => v512875 a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X)
    rw [← w833412, ← w098767, h0] at w046396
    rw [w044525]
    linarith
  have w415822 : w530770 w123946 w123946 ≤ w530770 x w123946 := by
    have hsplit : x = w883580.Cone.v896483 S n (fun α => v512875 a {k} α.2) X ⊞₂
        w883580.Cone.v896483 S n (fun α => v512875 a ((insert α.1 (insert k B)).erase k) α.2) X := by
      rw [hxd, ← w883580.Cone.w422331 S (fun α => w538534 a ha _ _) (fun α => w538534 a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← w129481 a (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), ← Finset.insert_eq,
        Finset.insert_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self k B))]
    have h1 : w530770 w123946 (w883580.Cone.v896483 S n (fun α => v512875 a {k} α.2) (v761929 k X)) = w530770 w123946 w123946 := by
      rw [w215668, w557115 S a ha w118788 hE hU, w557115 S a ha w118788 hE hU]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α.1 = k <;> simp [h]
    have hR : 0 ≤ w530770 w123946 (w883580.Cone.v896483 S n (fun α => v512875 a ((insert α.1 (insert k B)).erase k) α.2) X) :=
      w009962 S (fun α => w538534 a ha _ _) (fun α => w538534 a ha _ _) hU hX
    have w046396 := w903466.w828581 w123946 (w883580.Cone.v896483 S n (fun α => v512875 a {k} α.2) X)
      (w883580.Cone.v896483 S n (fun α => v512875 a ((insert α.1 (insert k B)).erase k) α.2) X)
    rw [← hsplit, ← w617340.2, h1] at w046396
    rw [w044525 x w123946]
    linarith
  have hnx : w225675 x ^ 2 = w225675 U ^ 2 + w530770 w123946 w123946 := by
    rw [hx, w903466.w909958, w088047, ← w206583 w801339, hQ]
    ring
  have hxU : w530770 x U = w225675 U ^ 2 := by
    rw [hx, w044525, Top.w387179, w088047, add_zero]
  have hy : w225675 (U ⊞₂ w123946) ^ 2 = w225675 U ^ 2 + w530770 w123946 w123946 + 2 * w530770 U w123946 := by
    rw [w903466.w909958, ← w206583 w123946]
  have hxy := w903466.w828581 x U w123946
  apply Top.w714819
  · linarith
  · linarith

include S in
theorem w929871 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, w849085 n (a i))
    (w118788 : ∀ k l τ, k ≠ l → w883580.Cone.v376252 p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ}
    (w512847 : w369767 Z) (E' : Unit × T → w131897 → ZMod (p ^ n)) (w745764 : w369767 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (w513829 : w369767 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o))) :
    w530770 (w381257 Finset.univ fun i => w255659 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (w851296 W Z) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [show (Finset.univ : Finset (κ × T)) = ∅ from Finset.univ_eq_empty]
    simp [w381257]
  set X : w131897 → κ × T → ZMod (p ^ n) := fun o i => E' ((), i.2) o + g i (Z o) with w660390
  have w131366 : ∀ τ : T, w369767 (E' ((), τ)) := fun τ => ((w834876 (E := E')).1 w745764).1 ((), τ)
  have w707145 : v050344 Z (w851296 W Z) := w866599 w512847.1
  have hdiff : ∀ k (α : κ × T), α.1 ≠ k → ∀ ω, v761929 k X ω α = g α (Z ω) - g (k, α.2) (Z ω) := by
    intro k α h ω
    simp only [v761929, if_neg h, w660390]
    ring
  have w522437 : ∀ k (α : κ × T), α.1 ≠ k → w704569 (fun ω => v761929 k X ω α) Z := by
    intro k α h ω ω' e
    simp only [hdiff k α h, e]
  have w793068 : ∀ k, w369767 (v761929 k X) := fun k =>
    (w947846 S k w513829 (A := fun α => v512875 a {k} α.2) (fun α => w538534 a ha _ _)
      fun _ _ _ _ _ => le_rfl).1
  have w579418 : ∀ k (α : κ × T), w255659 S n (v512875 a ∅ α.2) (fun ω => v761929 k X ω α) = 0 := by
    intro k α
    rw [show v512875 a (∅ : Finset κ) α.2 = 0 by simp [v512875], w883580.Cone.w549911 S (w750216 (w793068 k) α)]
  have hind : ∀ B : Finset κ, w530770 (w851296 W Z) (w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 ∅) α.2) X) +
      ∑ k ∈ B, w530770 (w851296 W Z) (w883580.Cone.v896483 S n (fun α => v512875 a (if α.1 = k then ∅ else {k}) α.2) (v761929 k X)) ≤
        w530770 (w851296 W Z) (w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 B) α.2) X) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert k B hk ih =>
      rw [Finset.sum_insert hk, v200390 S a ha w118788 w131366 w513829 k B hk]
      have h1 := w903466.w828581 (w851296 W Z) (w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 B) α.2) X)
        (w883580.Cone.v896483 S n (fun α => v512875 a (if α.1 = k then ∅ else {k}) α.2) (v761929 k X))
      linarith
  have w789970 : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else w883580.Cone.v296260 p n (a (k, α.2))) ≤
      w530770 (w851296 W Z) (w883580.Cone.v896483 S n (fun α => v512875 a (if α.1 = k then ∅ else {k}) α.2) (v761929 k X)) := by
    intro k
    have hb := w357961.w080701.w667358 (w851296 W Z) (Finset.univ : Finset (κ × T))
      fun α => w255659 S n (v512875 a (if α.1 = k then ∅ else {k}) α.2) fun ω => v761929 k X ω α
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k
    · rw [if_pos h, if_pos h, w579418, w087532]
    · rw [if_neg h, if_neg h, show v512875 a {k} α.2 = a (k, α.2) by simp [v512875]]
      exact (w101297 S w512847 (ha _) (w750216 (w793068 k) α) (w522437 k α h)).symm
  have htop : w530770 (w851296 W Z) (w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 Finset.univ) α.2) X) =
      ∑ α : κ × T, (if α.1 = k₀ then 0 else w883580.Cone.v296260 p n (v512875 a Finset.univ α.2)) := by
    have e1 : (fun α : κ × T => v512875 a (insert α.1 Finset.univ) α.2) = fun α => v512875 a Finset.univ α.2 := by
      funext α
      rw [Finset.insert_eq_of_mem (Finset.mem_univ _)]
    have e2 := (w947846 S k₀ w513829 (A := fun α => v512875 a Finset.univ α.2) (fun α => w538534 a ha _ _)
      fun _ _ _ _ _ => le_rfl).2
    have w694113 : (fun α : κ × T => v512875 a Finset.univ α.2) =
        (fun α => v512875 a (if α.1 = k₀ then Finset.univ else ∅) α.2) +
          fun α => v512875 a (if α.1 = k₀ then ∅ else Finset.univ) α.2 := by
      funext α
      simp only [Pi.add_apply]
      by_cases h : α.1 = k₀ <;> simp [h, v512875]
    rw [e1, ← e2, w694113, w883580.Cone.w422331 S (fun α => w538534 a ha _ _) (fun α => w538534 a ha _ _) (w793068 k₀)]
    set w409123 : w131897 → Unit × T → ZMod (p ^ n) := fun ω q => E' q ω + g (k₀, q.2) (Z ω) with w406903
    have w931850 : w369767 w409123 ∧ Indep w409123 Z :=
      Indep.w381272 w745764 hi fun d => Equiv.addRight fun q : Unit × T => g (k₀, q.2) d
    have hfx : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        v050344 w409123 (w255659 S n (v512875 a (if α.1 = k₀ then Finset.univ else ∅) α.2) fun ω => v761929 k₀ X ω α) := by
      rintro ⟨i, τ⟩ -
      by_cases h : i = k₀
      · subst h
        rw [if_pos rfl]
        refine v050344.mono ((w883580.Cone.w005909 S (w538534 a ha _ _)).eqv.v062926 (w750216 (w793068 i) (i, τ))) ?_
        intro ω ω' e
        have e' := congrFun e ((), τ)
        simp only [w406903] at e'
        simp only [v761929, if_pos rfl, w660390]
        exact e'
      · rw [if_neg h]
        have hz := w579418 k₀ (i, τ)
        rw [hz]
        exact fun g _ => w834850 g
    have hfy : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        v050344 Z (w255659 S n (v512875 a (if α.1 = k₀ then ∅ else Finset.univ) α.2) fun ω => v761929 k₀ X ω α) := by
      intro α _
      by_cases h : α.1 = k₀
      · rw [if_pos h, w579418]
        exact fun g _ => w834850 g
      · rw [if_neg h]
        exact v050344.mono ((w883580.Cone.w005909 S (w538534 a ha _ _)).eqv.v062926 (w750216 (w793068 k₀) α)) (w522437 k₀ α h)
    have hx := w883580.Cone.w095176 w931850.1 _ _ hfx
    have hy := w883580.Cone.w095176 w512847 _ _ hfy
    have hN := (w883580.Cone.w339247 S (fun α => w538534 a ha (if α.1 = k₀ then Finset.univ else ∅) α.2)).w252960 _
      (w793068 k₀)
    simp only [w883580.Cone.v896483, w381257] at hN ⊢
    rw [w044525, w368836.w627729 w931850.2 hN hx.1 hy.1 w707145, w044525]
    refine hy.2.trans ?_
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k₀
    · rw [if_pos h, if_pos h, w579418, w087532]
    · rw [if_neg h, if_neg h]
      exact w101297 S w512847 (w538534 a ha _ _) (w750216 (w793068 k₀) α) (w522437 k₀ α h)
  set M : T → ℝ := fun τ => ∑ l, w883580.Cone.v296260 p n (a (l, τ)) with w588167
  have w578022 : w530770 (w851296 W Z) (w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 Finset.univ) α.2) X) =
      (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ := by
    have hm : ∀ τ, w883580.Cone.v296260 p n (v512875 a Finset.univ τ) = M τ := fun τ => w303070 S a ha (w131366 τ) Finset.univ τ
    rw [htop]
    simp only [hm]
    exact eq_sub_of_add_eq (w751799 k₀ M)
  have hsum : (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ ≤
      ∑ k, w530770 (w851296 W Z) (w883580.Cone.v896483 S n (fun α => v512875 a (if α.1 = k then ∅ else {k}) α.2) (v761929 k X)) := by
    have hk : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else w883580.Cone.v296260 p n (a (k, α.2))) =
        (Fintype.card κ : ℝ) * ∑ τ, w883580.Cone.v296260 p n (a (k, τ)) - ∑ τ, w883580.Cone.v296260 p n (a (k, τ)) :=
      fun k => eq_sub_of_add_eq (w751799 k fun τ => w883580.Cone.v296260 p n (a (k, τ)))
    have hc : ∑ k, ∑ τ, w883580.Cone.v296260 p n (a (k, τ)) = ∑ τ, M τ := Finset.sum_comm
    calc (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ =
        ∑ k, ((Fintype.card κ : ℝ) * ∑ τ, w883580.Cone.v296260 p n (a (k, τ)) - ∑ τ, w883580.Cone.v296260 p n (a (k, τ))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
      _ = ∑ k, ∑ α : κ × T, (if α.1 = k then 0 else w883580.Cone.v296260 p n (a (k, α.2))) :=
          Finset.sum_congr rfl fun k _ => (hk k).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => w789970 k
  have h0 := hind Finset.univ
  have hu0 : w883580.Cone.v896483 S n (fun α => v512875 a (insert α.1 ∅) α.2) X =
      w381257 Finset.univ fun i => w255659 S n (a i) fun o => X o i := by
    simp only [w883580.Cone.v896483]
    congr 1
    funext α
    simp [v512875]
  rw [hu0] at h0
  rw [w044525]
  linarith

end w911996

theorem w778023 {K : Type} [Field K] {W : w058570 K} {σ : Type} (s : Finset σ) :
    w381257 s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold w381257
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, w903466.w360789]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w116424 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, w849085 n (a i)) (w350689 : ∀ i j μ, a i j μ ≤ 1) (w254759 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (w118788 : ∀ k l τ, k ≠ l → w883580.Cone.v376252 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ}
    (w512847 : w369767 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (w745764 : w369767 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (w513829 : w369767 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    w530770 (w381257 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.v886128.v439092 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.v040221 P (w851296 w.W Z)) ≤ 0 := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · rw [w.w936106 hP w512847.1]
    erw [← (w.v886128.core P).w740514 w512847.1]
    simp only [w883580.w178017.v439092, dif_pos h7]
    rw [← w883580.w544622, ((w.v886128.core P).w870966 _ _).1]
    exact w929871 (w.v886128.sys P h7) a ha w118788 w512847 E' w745764 hi g w513829
  · simp only [w883580.w178017.v439092, dif_neg h7, w778023]
    exact le_of_eq (w468558 _)

end w920300.v476373.w052532
