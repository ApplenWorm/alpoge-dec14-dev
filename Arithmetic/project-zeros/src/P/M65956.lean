module

public import P.M23067
public import P.M71033
public import P.M07017
public import P.M02957
public import P.M26108
public import P.M64917
public import P.M20407

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w400859

open w883580 w357961 w357961.w080701 w903466
open v477383

variable {w : w883580.w178017}

theorem w876882 (g : w328301) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [w357961.w058570.v050755, w357961.w058570.v050755]
  exact (w.A.tow058570.w342734 g).dist_eq a b

theorem w246169 {Δ : Type} {g : w328301} {I I' : Finset v642603} (hg : w617952 g I I') {Z : w131897 → Δ}
    (w512847 : DependsOn Z (I : Set v642603)) : DependsOn (w205776 g Z) (I' : Set v642603) := by
  obtain ⟨τ, hτ, -, w102701, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply w512847
  intro n hn
  rw [w063112.w807743, w063112.w807743]
  apply hω
  rw [← w102701, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

theorem w028809 {σ : Type} (u : σ → w.A.M.F) {R : ℝ} (h : ∀ i, w032032 (u i) R) :
    ∀ l : List σ, w032032 ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R)
  | [] => by simpa using (IsRat.v665726 w.w727006).range
  | a :: l => by
    have := w032032.box (h a) (w028809 u h l)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    convert this using 1
    push_cast
    ring

theorem w811067 {σ : Type} (u : σ → w.A.M.F) (h : ∀ i, (u i).v463997 = 0) :
    ∀ l : List σ, ((l.map u).foldr (· ⊞₂ ·) 0).v463997 = 0
  | [] => by
    simp only [List.map_nil, List.foldr_nil]
    exact w560912.w745794
  | a :: l => by
    simp only [List.map_cons, List.foldr_cons]
    rw [w560912.w115079, h a, w811067 u h l, add_zero]

theorem w322854 {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R D o : ℝ} {N : ℕ} {X : w131897 → (Fin N → Γ)}
    (hX : w369767 X) {J : Fin N → Finset v642603} (w513829 : Pairwise fun i j => Disjoint (J i) (J j))
    (w422429 : ∀ i, DependsOn (fun ω => X ω i) (J i : Set v642603)) {u : Fin N → w.A.M.F}
    (hu : ∀ i, IsRat w.d (u i) R D)
    (hw : ∀ i a, v747052.v968609 (w127576 w142571.v818032 w.A.F (J i)) Unit ((u i).step a))
    (hd : ∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) :
    w032032 (w381257 Finset.univ u) (N * R) ∧ (w381257 Finset.univ u).v463997 = 0 ∧
      dist (w381257 Finset.univ u) ((w889322.v361912 fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(w381257 Finset.univ u).v008408 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).v008408 := by
  have hU := (w834876 (E := fun i ω => X ω i)).1 hX
  refine ⟨?_, w811067 u (fun i => (hu i).mean) _, ?_,
    w969117.w456865 w513829 (fun i => (hu i).fin) (fun i => (hu i).range) hw⟩
  · have := w028809 u (fun i => (hu i).range) (Finset.univ : Finset (Fin N)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have hx : ∀ i, w964890 (J i) (u i) ∧ (u i).v463997 = 0 :=
      fun i => ⟨w494930 fun a => w322504.w684433 (hw i a), (hu i).mean⟩
    have hx' : ∀ i, w964890 (J i) (y.Y fun ω => X ω i) ∧ (y.Y fun ω => X ω i).v463997 = 0 := fun i =>
      ⟨v050344.w658189 (fun g hg => y.fix _ (hU.1 i) g hg) (w422429 i), y.mean _ (hU.1 i)⟩
    have hb := w969117.w735197 w513829 hx hx'
    change dist (w381257 Finset.univ u) (w381257 Finset.univ fun α => y.Y fun ω => X ω α) ≤ _
    have hsum : ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ N * o ^ 2 := by
      calc ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ ∑ _i : Fin N, o ^ 2 :=
            Finset.sum_le_sum fun i _ => by gcongr; exact hd i
        _ = N * o ^ 2 := by simp
    have hle : dist (w381257 Finset.univ u) (w381257 Finset.univ fun α => y.Y fun ω => X ω α) ≤
        Real.sqrt N * |o| := by
      calc _ ≤ |dist (w381257 Finset.univ u) (w381257 Finset.univ fun α => y.Y fun ω => X ω α)| := le_abs_self _
        _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
        _ = Real.sqrt N * |o| := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq_eq_abs]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using hle
    · rwa [abs_of_nonneg (dist_nonneg.trans (hd ⟨0, hN⟩))] at hle

theorem w427422 {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R D o : ℝ} (h : v542217 y R D o) (N : ℕ)
    (X₀ : w131897 → (Fin N → Γ)) (w640087 : w369767 X₀) :
    ∃ X : w131897 → (Fin N → Γ), w369767 X ∧ ∃ u : Fin N → w.A.M.F,
      (∀ i, IsRat w.d (u i) R D) ∧ (∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) ∧
      (∀ i, w225675 (u i) ≤ w117493 y + o) ∧ w032032 (w381257 Finset.univ u) (N * R) ∧
      (w381257 Finset.univ u).v463997 = 0 ∧
      dist (w381257 Finset.univ u) ((w889322.v361912 fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(w381257 Finset.univ u).v008408 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).v008408 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨hR, hm, hd, w967129⟩ := w322854 (y := y) (R := R) (D := D) (o := o) w640087
      (J := fun i => i.elim0) (by intro i; exact i.elim0) (fun i => i.elim0) (u := fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨X₀, w640087, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hR, hm, hd, w967129⟩
  · have hU := (w834876 (E := fun i ω => X₀ ω i)).1 w640087
    have hX₁ : w369767 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
    obtain ⟨u₀, w407711, hd₀⟩ := h _ hX₁
    obtain ⟨I, hI⟩ := w407711.fin.w086469
    obtain ⟨I₂, hI₂⟩ := hX₁.1
    obtain ⟨σ, J, hσ, -, w513829⟩ := w046331.w137082 (I ∪ I₂) ∅
    have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
    have w512847 : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset v642603) : Set v642603) := fun ω ω' h' =>
      hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
    have w422429 : ∀ i : Fin N, DependsOn (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set v642603) :=
      fun i => w246169 (hσ i) w512847
    have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => w513829 (Fin.val_injective.ne hij)
    have hX : w369767 fun ω (i : Fin N) => w205776 (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
      (w834876 (E := fun (i : Fin N) => w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
        ⟨fun i => hX₁.w205776 (σ i), w063112.w902886 w422429 hJ'⟩
    have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (w205776 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
      rw [← y.eqv (σ i) _ hX₁, w876882]
      exact hd₀
    obtain ⟨hR, hm, hd, w967129⟩ := w322854 hX hJ' w422429 (u := fun i => σ i • u₀)
      (fun i => IsRat.g w.w727006 w407711 (σ i)) (fun i => w969117.w189988 (hσ i) hw₀) hdist
    refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.w727006 w407711 (σ i), hdist, fun i => ?_, hR, hm, hd, w967129⟩
    have h0 : w225675 (σ i • u₀) = w225675 u₀ := by
      have e := w876882 (w := w) (σ i) u₀ 0
      rw [w357961.w080701.w834850] at e
      simpa only [w225675] using e
    rw [h0, v477383.w865476 y _ hX₁]
    simp only [w225675]
    linarith [dist_triangle u₀ (y.Y fun ω => X₀ ω ⟨0, hN⟩) 0]

end w920300.w400859
