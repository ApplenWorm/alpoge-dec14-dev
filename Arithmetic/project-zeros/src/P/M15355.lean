module
public import P.M78747

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w920300.v477383.w103652
open w357961 w357961.w080701

section Metric

variable {X : Type} [MetricSpace X] [MulAction w328301 X] [IsIsometricSMul w328301 X]

theorem w927921 (c : w328301) (u : X) : dist (c⁻¹ • u) u = dist (c • u) u := by
  calc dist (c⁻¹ • u) u = dist (c • c⁻¹ • u) (c • u) := (dist_smul c (c⁻¹ • u) u).symm
    _ = dist u (c • u) := by rw [smul_inv_smul]
    _ = dist (c • u) u := dist_comm _ _

theorem w567598 (ς b : w328301) {u : X} (hb : b • u = u) : dist ((ς * b * ς⁻¹) • u) u ≤ 2 * dist (ς • u) u := by
  have e1 : dist ((ς * b * ς⁻¹) • u) (ς • u) = dist (ς⁻¹ • u) u := by
    rw [mul_smul, mul_smul, dist_smul]
    calc dist (b • ς⁻¹ • u) u = dist (b • ς⁻¹ • u) (b • u) := by rw [hb]
      _ = dist (ς⁻¹ • u) u := dist_smul b (ς⁻¹ • u) u
  calc dist ((ς * b * ς⁻¹) • u) u ≤ dist ((ς * b * ς⁻¹) • u) (ς • u) + dist (ς • u) u := dist_triangle _ _ _
    _ = 2 * dist (ς • u) u := by rw [e1, w927921]; ring

theorem w132722 (π c : w328301) {u : X} (hπ : π • u = u) :
    dist ((π⁻¹ * c⁻¹ * π * c) • u) u ≤ 2 * dist (c • u) u := by
  have hπ' : π⁻¹ • u = u := by rw [inv_smul_eq_iff, hπ]
  simp only [mul_smul]
  have e1 : dist (π⁻¹ • c⁻¹ • π • c • u) u = dist (c⁻¹ • π • c • u) u := by
    have e := dist_smul π⁻¹ (c⁻¹ • π • c • u) u
    rwa [hπ'] at e
  have e2 : dist (c⁻¹ • π • c • u) (c⁻¹ • u) = dist (c • u) u := by
    rw [dist_smul]
    have e := dist_smul π (c • u) u
    rwa [hπ] at e
  rw [e1]
  calc dist (c⁻¹ • π • c • u) u ≤ dist (c⁻¹ • π • c • u) (c⁻¹ • u) + dist (c⁻¹ • u) u := dist_triangle _ _ _
    _ = 2 * dist (c • u) u := by rw [e2, w927921]; ring

end Metric

section w153885

def top (F : Finset v642603) : ℕ := F.sup (fun m : v642603 => m.2) + 1

theorem w696518 {F : Finset v642603} {n : v642603} (h : top F ≤ n.2) : n ∉ F := fun hn => by
  have := Finset.le_sup (f := fun m : v642603 => m.2) hn
  unfold top at h
  exact Nat.not_succ_le_self _ (h.trans this)

variable {G : Type} [AddCommGroup G] [Fintype G]

def w292208 (F : Finset v642603) (s : ℕ) (α : G) : v642603 := (s, top F + (Fintype.equivFin G α : ℕ))

def w742231 (G : Type) [Fintype G] (F : Finset v642603) (s : ℕ) : Finset v642603 :=
  Finset.univ.image fun α : G => ((s, top F + (Fintype.equivFin G α : ℕ)) : v642603)

def w501155 (F : Finset v642603) (n : v642603) : G :=
  (Fintype.equivFin G).symm ⟨(n.2 - top F) % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩

theorem w165480 (F : Finset v642603) (s : ℕ) (α : G) : w501155 F (w292208 F s α) = α := by
  unfold w501155 w292208
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Fintype.equivFin G α).2])

omit [AddCommGroup G] in
theorem w987829 (F : Finset v642603) (s : ℕ) (α : G) : w292208 F s α ∈ w742231 G F s :=
  Finset.mem_image_of_mem _ (Finset.mem_univ α)

omit [AddCommGroup G] in
theorem w741220 (F : Finset v642603) (s : ℕ) (α : G) : w292208 F s α ∉ F :=
  w696518 (by simp [w292208])

omit [AddCommGroup G] in
theorem w011163 {F : Finset v642603} {s : ℕ} {n : v642603} (h : n ∈ w742231 G F s) : ∃ α : G, w292208 F s α = n := by
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨α, rfl⟩

omit [AddCommGroup G] in
theorem w317476 {F : Finset v642603} {s : ℕ} {n : v642603} (h : n ∈ w742231 G F s) : n ∉ F := by
  obtain ⟨α, rfl⟩ := w011163 h
  exact w741220 F s α

omit [AddCommGroup G] in
theorem w759170 {F : Finset v642603} {s : ℕ} {n : v642603} (h : n ∈ w742231 G F s) : w855532.size n = s + 2 := by
  obtain ⟨α, rfl⟩ := w011163 h
  rfl

end w153885

section w065918

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : Type} [Group Q] [Fintype Q]
  (F : Finset v642603) (s : ℕ) (hs : s + 2 = Fintype.card Q) (hf : G → Q)

def w295101 (n : v642603) (hn : w855532.size n = s + 2) : Fin (w855532.size n) ≃ Q :=
  (finCongr (hn.trans hs)).trans (Fintype.equivFin Q).symm

def w434347 (ω : w131897) (α : G) : Q := w295101 s hs (w292208 F s α) rfl (ω (w292208 F s α))

def w035463 (x : G) (n : v642603) : Equiv.Perm (Fin (w855532.size n)) :=
  if h : n ∈ w742231 G F s then (w295101 s hs n (w759170 h)).symm.permCongr (Equiv.mulRight (hf (x - w501155 F n)))
  else 1

theorem w427957 (x : G) {n : v642603} (h : n ∉ w742231 G F s) : w035463 F s hs hf x n = 1 := dif_neg h

def w381272 (a : w131897 → G) (ha : ∀ ω ω', (∀ n ∉ w742231 G F s, ω n = ω' n) → a ω = a ω') : Equiv.Perm w131897 :=
  w364621 (w742231 G F s) (fun ω => w035463 F s hs hf (a ω)) (fun _ _ hn => w427957 F s hs hf _ hn)
    (fun ω ω' h => congrArg (w035463 F s hs hf) (ha ω ω' h))

variable {a : w131897 → G} {ha : ∀ ω ω', (∀ n ∉ w742231 G F s, ω n = ω' n) → a ω = a ω'}

theorem w192244 (ω : w131897) (n : v642603) : w381272 F s hs hf a ha ω n = w035463 F s hs hf (a ω) n (ω n) := rfl

theorem w020233 (ω : w131897) (n : v642603) :
    (w381272 F s hs hf a ha).symm ω n = (w035463 F s hs hf (a ω) n).symm (ω n) := rfl

theorem w996830 (ω : w131897) {n : v642603} (h : n ∉ w742231 G F s) : w381272 F s hs hf a ha ω n = ω n :=
  w393079 ω h

theorem w920744 (ω : w131897) (α : G) :
    w434347 F s hs (w381272 F s hs hf a ha ω) α = w434347 F s hs ω α * hf (a ω - α) := by
  simp only [w434347, w192244, w035463, dif_pos (w987829 F s α), Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.coe_mulRight, w165480]

theorem w949766 {ω ω' : w131897} (h : ∀ n ∈ w742231 G F s, ω n = ω' n) : w434347 (G := G) F s hs ω = w434347 F s hs ω' := by
  funext α
  unfold w434347
  rw [h _ (w987829 F s α)]

end w065918

section Core

variable {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem v343950 {I J I' : Finset v642603} (hIJ : Disjoint I J) (w005810 : Disjoint I I') (w918586 : Disjoint J I')
    {T : w131897 → Γ} (hT : (w036615.v114596 I).Is T) {A : w131897 → G} (w662867 : DependsOn A (J : Set v642603)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : w328301} (w772462 : Renaming ς.1 (I ∪ J))
    (w761197 : w205776 ς A = fun ω => A ω + ι (T ω)) {g : w328301} (hg : w540561 g I I') :
    ∃ π b : w328301, (∃ S : Finset v642603, Renaming π.1 S ∧ Disjoint I S) ∧
      (∃ S : Finset v642603, Renaming b.1 S ∧ Disjoint I S) ∧ g = π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹) := by
  classical
  by_cases hQ : Fintype.card (Equiv.Perm (w172546 I')) ≤ 1
  · have hsub : Subsingleton (Equiv.Perm (w172546 I')) := Fintype.card_le_one_iff_subsingleton.1 hQ
    have hg1 : g = 1 := by
      refine Subtype.ext (Equiv.ext fun ω => ?_)
      rw [hg.w859487, Subsingleton.elim (w433116 hg ω) 1]
      exact w599090 I' ω
    refine ⟨1, 1, ⟨∅, Renaming.v122109 _, Finset.disjoint_empty_right _⟩,
      ⟨∅, Renaming.v122109 _, Finset.disjoint_empty_right _⟩, ?_⟩
    rw [hg1]
    group
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s + 2 = Fintype.card (Equiv.Perm (w172546 I')) :=
    ⟨Fintype.card (Equiv.Perm (w172546 I')) - 2, by omega⟩
  set F : Finset v642603 := I ∪ J ∪ I'
  set K : Finset v642603 := w742231 G F s
  have hKI : ∀ n ∈ K, n ∉ I := fun n hn h => w317476 hn (by simp [F, h])
  have w439717 : ∀ n ∈ K, n ∉ J := fun n hn h => w317476 hn (by simp [F, h])
  have w326324 : ∀ n ∈ K, n ∉ I' := fun n hn h => w317476 hn (by simp [F, h])
  have w806241 : DependsOn T (I : Set v642603) := w063112.w963161 hT
  have w441061 : Setoid.ker T = w253013 I := w063112.w420725.1 hT
  let hf : G → Equiv.Perm (w172546 I') := fun x => if h : ∃ ω, ι (T ω) = x then w433116 hg h.choose else 1
  have w614159 : ∀ ω, hf (ι (T ω)) = w433116 hg ω := by
    intro ω
    have hex : ∃ ω', ι (T ω') = ι (T ω) := ⟨ω, rfl⟩
    simp only [hf, dif_pos hex]
    apply hg.w523517
    have e : T hex.choose = T ω := hι hex.choose_spec
    have w044520 : (w253013 I) hex.choose ω := by
      rw [← w441061]
      exact e
    exact w947243.1 w044520
  have w671926 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → A ω = A ω' := fun ω ω' h =>
    w662867 fun i hi => h i fun hk => w439717 i hk hi
  let a₁ : w131897 → G := fun ω => A ω + ι (T ω)
  have hA1 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → a₁ ω = a₁ ω' := fun ω ω' h => by
    simp only [a₁]
    rw [w671926 ω ω' h, w806241 fun i hi => h i fun hk => hKI i hk hi]
  let β := w381272 F s hs hf A w671926
  let β' := w381272 F s hs hf a₁ hA1
  let Φ : w131897 → Equiv.Perm (w172546 I') := fun ω => w434347 F s hs ω (A ω)
  have hΦ : ∀ ω ω', (∀ n ∉ I', ω n = ω' n) → Φ ω = Φ ω' := fun ω ω' h => by
    simp only [Φ]
    rw [w949766 F s hs fun n hn => h n (w326324 n hn), w662867 fun i hi => h i fun hk => Finset.disjoint_left.1 w918586 hi hk]
  let π := v224228 I' Φ hΦ
  have w668084 : Renaming β (J ∪ K) :=
    w405035 Finset.subset_union_right fun ω ω' h =>
      congrArg (w035463 F s hs hf) (w662867 fun i hi => h i (Finset.mem_union_left _ hi))
  have w960712 : Renaming π (J ∪ K ∪ I') := by
    refine w555458 Finset.subset_union_right fun ω ω' h => ?_
    simp only [Φ]
    rw [w949766 F s hs fun n hn => h n (Finset.mem_union_left _ (Finset.mem_union_right _ hn)),
      w662867 fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))]
  let b : w328301 := ⟨β, J ∪ K, w668084⟩
  let w910108 : w328301 := ⟨π, J ∪ K ∪ I', w960712⟩
  have w612586 : Disjoint I (J ∪ K) := Finset.disjoint_union_right.2 ⟨hIJ, Finset.disjoint_left.2 fun n hn hk => hKI n hk hn⟩
  have hconj : (ς * b * ς⁻¹).1 = β' := by
    refine Equiv.ext fun ω => funext fun n => ?_
    show ς.1 (β (ς.1.symm ω)) n = β' ω n
    have hoff : ∀ (x : w131897) (k : v642603), k ∉ I ∪ J → ς.1 x k = x k := fun x k hk => w741378.1 (w772462.1 x) k hk
    have w325487 : ∀ (x : w131897) (k : v642603), k ∉ I ∪ J → ς.1.symm x k = x k := fun x k hk =>
      w741378.1 (w772462.v308409.1 x) k hk
    by_cases hn : n ∈ I ∪ J
    · have w941284 : n ∉ K := fun hk => by
        rcases Finset.mem_union.1 hn with h | h
        · exact hKI n hk h
        · exact w439717 n hk h
      have e1 : ∀ k ∈ I ∪ J, β (ς.1.symm ω) k = ς.1.symm ω k := fun k hk => by
        apply w996830
        intro hk'
        rcases Finset.mem_union.1 hk with h | h
        · exact hKI k hk' h
        · exact w439717 k hk' h
      rw [w947243.1 (w772462.2 _ _ (w947243.2 e1)) n hn, Equiv.apply_symm_apply, w996830 _ _ _ _ _ w941284]
    · have hA' : A (ς.1.symm ω) = a₁ ω := congrFun w761197 ω
      rw [hoff _ n hn, w192244, w192244, hA', w325487 ω n hn]
  have w601594 : ∀ ω, π.symm (β'.symm (π (β' ω))) = g.1 ω := by
    intro ω
    have h1 : ∀ n ∉ K, β' ω n = ω n := fun n hn => w996830 _ _ _ _ ω hn
    have w888057 : A (β' ω) = A ω := w671926 _ _ h1
    have w857782 : T (β' ω) = T ω := w806241 fun i hi => h1 i fun hk => hKI i hk hi
    have hx1 : w886509 I' (β' ω) = w886509 I' ω := funext fun m => h1 m.1 fun hk => w326324 m.1 hk m.2
    have w721042 : w434347 F s hs (β' ω) (A ω) = w434347 F s hs ω (A ω) * w433116 hg ω := by
      rw [w920744]
      simp only [a₁, add_sub_cancel_left, w614159]
    have h2 : π (β' ω) = v569708 I' (β' ω) ((w434347 F s hs ω (A ω) * w433116 hg ω) (w886509 I' ω)) := by
      show v569708 I' (β' ω) (w434347 F s hs (β' ω) (A (β' ω)) (w886509 I' (β' ω))) = _
      rw [w888057, w721042, hx1]
    have h3 : β'.symm (π (β' ω)) = v569708 I' ω ((w434347 F s hs ω (A ω) * w433116 hg ω) (w886509 I' ω)) := by
      have ha : a₁ (π (β' ω)) = a₁ ω := by
        rw [← hA1 _ _ h1]
        simp only [a₁]
        rw [h2, w662867 fun i hi => w475804 _ _ fun h => Finset.disjoint_left.1 w918586 hi h,
          w806241 fun i hi => w475804 _ _ fun h => Finset.disjoint_left.1 w005810 hi h]
      funext n
      rw [w020233, ha]
      by_cases w890199 : n ∈ I'
      · have w941284 : n ∉ K := fun hk => w326324 n hk w890199
        rw [w427957 F s hs hf _ w941284, h2, w288698 _ _ w890199, w288698 _ _ w890199]
        rfl
      · rw [h2, w475804 _ _ w890199, w475804 _ _ w890199, w192244, Equiv.symm_apply_apply]
    rw [h3, hg.w859487]
    show v569708 I' (v569708 I' ω _) ((w434347 F s hs (v569708 I' ω _) (A (v569708 I' ω _))).symm (w886509 I' (v569708 I' ω _))) = _
    rw [w949766 F s hs (fun n hn => w475804 _ _ fun h => w326324 n hn h),
      w662867 fun i hi => w475804 _ _ fun h => Finset.disjoint_left.1 w918586 hi h, w874578, w687853,
      Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  refine ⟨w910108, b, ⟨J ∪ K ∪ I', w960712, Finset.disjoint_union_right.2 ⟨w612586, w005810⟩⟩, ⟨J ∪ K, w668084, w612586⟩, ?_⟩
  generalize hc : ς * b * ς⁻¹ = c at hconj
  refine Subtype.ext (Equiv.ext fun ω => ?_)
  show g.1 ω = π.symm (c.1.symm (π (c.1 ω)))
  rw [hconj]
  exact (w601594 ω).symm

theorem w639240 {X : Type} [MetricSpace X] [MulAction w328301 X] [IsIsometricSMul w328301 X]
    {I J I' : Finset v642603} (hIJ : Disjoint I J) (w005810 : Disjoint I I') (w918586 : Disjoint J I')
    {T : w131897 → Γ} (hT : (w036615.v114596 I).Is T) {A : w131897 → G} (w662867 : DependsOn A (J : Set v642603)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : w328301} (w772462 : Renaming ς.1 (I ∪ J))
    (w761197 : w205776 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : w964890 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : w328301} (hg : w540561 g I I') : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨π, b, ⟨S, hS, hIS⟩, ⟨S', hS', w006720⟩, rfl⟩ := v343950 hIJ w005810 w918586 hT w662867 hι w772462 w761197 hg
  have hπ : π • u = u := hu π S hS hIS
  have hb : b • u = u := hu b S' hS' w006720
  calc dist ((π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹)) • u) u ≤ 2 * dist ((ς * b * ς⁻¹) • u) u :=
        w132722 π _ hπ
    _ ≤ 2 * (2 * dist (ς • u) u) := by gcongr; exact w567598 ς b hb
    _ ≤ 4 * δ := by linarith

end Core

end w920300.v477383.w103652
