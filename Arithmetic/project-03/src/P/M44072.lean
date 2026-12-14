module
public import P.M46938

@[expose] public section

noncomputable section

namespace w387988.w898504
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace w403676
variable {Ω α β γ : Type}

private theorem w915344 (μ : w403676 Ω) (X : Ω → α) :
    μ.w536605 X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.w987722 fun ω' => X ω' = X ω)) := by
  unfold w536605
  refine Finset.sum_image' _ fun ω _ => ?_
  have h : ∀ j ∈ μ.supp.filter (fun j => X j = X ω),
      -(μ.w j * Real.log (μ.w987722 fun ω' => X ω' = X j)) =
        -(μ.w j * Real.log (μ.w987722 fun ω' => X ω' = X ω)) := by
    intro j hj; rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp only [Real.negMulLog, w987722, neg_mul]

private theorem w860075 (μ : w403676 Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.w536605 X = μ.w536605 Y := by
  rw [w915344, w915344]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have : (μ.w987722 fun ω' => X ω' = X ω) = μ.w987722 fun ω' => Y ω' = Y ω := by
    unfold w987722; rw [Finset.filter_congr fun ω' w399353 => h ω hω ω' w399353]
  rw [this]

private theorem w693795 (s : Finset Ω) (E : Ω → Prop) :
    (v656763 s).w987722 E = (#(s.filter E) : ℝ) / #s := by
  simp [w987722, v656763, div_eq_mul_inv]

private theorem w656302 {s : Finset Ω} (hs : s.Nonempty) : (v656763 s).w249543 := by
  refine ⟨fun _ => by simp [v656763], ?_⟩
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  simp [v656763]; field_simp

private theorem w538721 (s u : Finset Ω) (Z : Ω → α) (hu : u ⊆ s) (hu0 : u.Nonempty)
    (w512847 : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ u ↔ ω ∈ u)) :
    ∑ ω ∈ u, -((v656763 s).w ω * Real.log ((v656763 s).w987722 fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) + (#u / #s : ℝ) * (v656763 u).w536605 Z := by
  have hs : (0:ℝ) < #s := by exact_mod_cast (hu0.mono hu).card_pos
  have hu' : (0:ℝ) < #u := by exact_mod_cast hu0.card_pos
  rw [w915344, Finset.mul_sum]
  have key : ∀ ω ∈ u, -((v656763 s).w ω * Real.log ((v656763 s).w987722 fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) / #u +
        (#u / #s : ℝ) * -((v656763 u).w ω * Real.log ((v656763 u).w987722 fun ω' => Z ω' = Z ω)) := by
    intro ω hω
    have hf : s.filter (fun ω' => Z ω' = Z ω) = u.filter (fun ω' => Z ω' = Z ω) := by
      ext ω'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(w512847 ω (hu hω) ω' h1 h2).2 hω, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hu h1, h2⟩
    have hc : (0:ℝ) < #(u.filter fun ω' => Z ω' = Z ω) := by
      exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [hω]⟩
    rw [w693795, w693795, hf]
    have : (#(u.filter fun ω' => Z ω' = Z ω) / #s : ℝ) =
        (#u / #s) * (#(u.filter fun ω' => Z ω' = Z ω) / #u) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    simp only [v656763, Real.negMulLog]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rfl

private theorem w791434 [DecidableEq Ω] (s t : Finset Ω) (Z : Ω → α) (ht : t ⊆ s) (w846707 : t.Nonempty)
    (hu0 : (s \ t).Nonempty) (w512847 : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ t ↔ ω ∈ t)) :
    (v656763 s).w536605 Z = negMulLog (#t / #s) + negMulLog (#(s \ t) / #s) +
      (#t / #s : ℝ) * (v656763 t).w536605 Z + (#(s \ t) / #s : ℝ) * (v656763 (s \ t)).w536605 Z := by
  have h1 := w538721 s t Z ht w846707 w512847
  have h2 := w538721 s (s \ t) Z Finset.sdiff_subset hu0 (fun ω hω ω' w399353 he => by
    simp only [Finset.mem_sdiff, hω, w399353, true_and]; exact not_congr (w512847 ω hω ω' w399353 he))
  rw [w915344]
  change ∑ ω ∈ s, _ = _
  rw [← Finset.sum_sdiff ht, h1, h2]
  ring

private theorem w042130 [DecidableEq Ω] (s t : Finset Ω) (X : Ω → α) (Y : Ω → β) (ht : t ⊆ s)
    (w846707 : t.Nonempty) (hu0 : (s \ t).Nonempty) :
    (v656763 s).w974530 X (fun ω => (Y ω, ω ∈ t)) =
      (#t / #s : ℝ) * (v656763 t).w974530 X Y + (#(s \ t) / #s : ℝ) * (v656763 (s \ t)).w974530 X Y := by
  have d1 : ∀ ω ∈ s, ∀ ω' ∈ s, (X ω', (Y ω', ω' ∈ t)) = (X ω, (Y ω, ω ∈ t)) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2.2) h)
  have d2 : ∀ ω ∈ s, ∀ ω' ∈ s, (Y ω', ω' ∈ t) = (Y ω, ω ∈ t) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2) h)
  unfold w974530
  rw [w791434 s t _ ht w846707 hu0 d1, w791434 s t _ ht w846707 hu0 d2]
  have e1 : (v656763 t).w536605 (fun ω => (X ω, (Y ω, ω ∈ t))) = (v656763 t).w536605 (fun ω => (X ω, Y ω)) :=
    w860075 _ fun ω hω ω' w399353 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := w399353
      simp [Prod.ext_iff, h1, h2]
  have e2 : (v656763 t).w536605 (fun ω => (Y ω, ω ∈ t)) = (v656763 t).w536605 Y :=
    w860075 _ fun ω hω ω' w399353 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := w399353
      simp [Prod.ext_iff, h1, h2]
  have w694113 : (v656763 (s \ t)).w536605 (fun ω => (X ω, (Y ω, ω ∈ t))) =
      (v656763 (s \ t)).w536605 (fun ω => (X ω, Y ω)) :=
    w860075 _ fun ω hω ω' w399353 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 w399353).2
      simp [Prod.ext_iff, h1, h2]
  have w033666 : (v656763 (s \ t)).w536605 (fun ω => (Y ω, ω ∈ t)) = (v656763 (s \ t)).w536605 Y :=
    w860075 _ fun ω hω ω' w399353 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 w399353).2
      simp [Prod.ext_iff, h1, h2]
  rw [e1, e2, w694113, w033666]; ring

private theorem w509066 (hE : w003576) (μ : w403676 Ω) (hμ : μ.w249543)
    (w713276 : μ.supp.Nonempty) (X : Ω → α) (Y : Ω → β) (b : Ω → Prop) :
    μ.w974530 X Y ≤ Real.log 2 + μ.w974530 X (fun ω => (Y ω, b ω)) := by
  have hA := (hE μ X Y b hμ).2.2.2.2.2
  have hB := (hE μ b Y X hμ).2.2.2.2.2
  have h0 := (hE μ b (fun ω => (Y ω, X ω)) X hμ).1
  have h1 := (hE μ b Y X hμ).2.1
  have h2 := (hE μ b Y X hμ).2.2.1
  have w221939 : μ.w974530 (fun ω => (X ω, b ω)) Y = μ.w974530 (fun ω => (b ω, X ω)) Y := by
    unfold w974530
    rw [w860075 μ (X := fun ω => ((X ω, b ω), Y ω)) (Y := fun ω => ((b ω, X ω), Y ω))
      fun _ _ _ _ => by simp only [Prod.ext_iff]; tauto]
  have h3 : μ.w536605 b ≤ Real.log 2 := h2.trans (by
    have hp := (w713276.image b).card_pos
    have hl := Finset.card_le_univ (μ.supp.image b)
    rw [Fintype.card_prop] at hl
    apply Real.log_le_log
    · norm_cast; convert hp
    · norm_cast; convert hl)
  rw [w221939, hB] at hA
  linarith

private theorem w861787 (s : Finset α) (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    #((s ×ˢ t).filter p) = ∑ a ∈ s, #(t.filter fun y => p (a, y)) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

end w403676

namespace v750023
variable {K : Type} [Field K] [NumberField K]

private def w772755 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : v750023 K) (L : Finset (v750023 K)) : Prop :=
  (∀ τ ∈ L, τ.v225906 P A C ∧ σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F ∧
      (τ.w587621 P A B C ε κ R₀ ∨ τ.w993365 P ∨ τ.w386871 B C R₀)) ∧
    (L : Set (v750023 K)).PairwiseDisjoint v750023.A' ∧ L.biUnion v750023.A' = σ.A'

private def w397575 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : v750023 K)
    (L : Finset (v750023 K)) : ℝ :=
  ∑ τ ∈ L, (#τ.A' / #σ.A' : ℝ) * τ.w630835 P B C

private def bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) : ℤ :=
  ((P ×ˢ A ×ˢ A).sup fun t => (v121985 t.1 (t.2.2 - t.2.1)).toNat : ℕ)

private def w140197 (C : Finset K) (σ : v750023 K) : ℕ :=
  #((σ.A' ×ˢ σ.A').filter fun p => σ.lam.r p.1 p.2) + #((C ×ˢ C).filter fun p => σ.mu.r p.1 p.2) +
    #(((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter fun p => σ.F.r p.1 p.2)

private def w973506 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : v750023 K) : ℕ :=
  ∑ q ∈ P, (bound P A + 1 - σ.n q).toNat

private theorem w367468 (hE : w003576) (P : Finset (HeightOneSpectrum (𝓞 K))) {B C : Finset K}
    (σ : v750023 K) (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 0 ≤ σ.w250974 P B C := by
  have hμ : (σ.v008408 B C).w249543 := w403676.w656302 (hA.product (hB.product hC))
  unfold w250974
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    exact (hE _ _ _ (fun _ => ()) hμ).1

private theorem w389345 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : v750023 K) (w573381 : σ.v225906 P A C) (hk : σ.w587621 P A B C ε κ R₀ ∨ σ.w993365 P ∨ σ.w386871 B C R₀) :
    w772755 P A B C ε κ R₀ σ {σ} ∧ w397575 P B C σ {σ} = σ.w630835 P B C := by
  refine ⟨⟨fun τ hτ => ?_, by simp, by simp⟩, ?_⟩
  · rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨w573381, le_rfl, le_rfl, le_rfl, le_rfl, hk⟩
  · have : (0 : ℝ) < #σ.A' := by exact_mod_cast w573381.2.1.card_pos
    simp [w397575, this.ne']

private theorem w364003 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ : v750023 K) (L : Finset (v750023 K)) (hL : w772755 P A B C ε κ R₀ τ L) (hA : τ.A' = σ.A')
    (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F) :
    w772755 P A B C ε κ R₀ σ L ∧ w397575 P B C σ L = w397575 P B C τ L := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨w057762, w072722, w517237, w371417⟩ := hr
  refine ⟨⟨fun τ' hτ' => ?_, h2, h3.trans hA⟩, by simp only [w397575, hA]⟩
  obtain ⟨a1, a2, a3, w560602, w531508, w142267⟩ := h1 τ' hτ'
  exact ⟨a1, w057762.trans a2, a3.trans w072722, w560602.trans w517237, w531508.trans w371417, w142267⟩

private theorem w737556 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ₁ τ₂ : v750023 K) (L₁ L₂ : Finset (v750023 K)) (h1 : w772755 P A B C ε κ R₀ τ₁ L₁)
    (h2 : w772755 P A B C ε κ R₀ τ₂ L₂) (hr1 : σ.n ≤ τ₁.n ∧ τ₁.lam ≤ σ.lam ∧ τ₁.mu ≤ σ.mu ∧ τ₁.F ≤ σ.F)
    (w367731 : σ.n ≤ τ₂.n ∧ τ₂.lam ≤ σ.lam ∧ τ₂.mu ≤ σ.mu ∧ τ₂.F ≤ σ.F) (hd : Disjoint τ₁.A' τ₂.A')
    (hu : τ₁.A' ∪ τ₂.A' = σ.A') (hn1 : τ₁.A'.Nonempty) (hn2 : τ₂.A'.Nonempty) :
    w772755 P A B C ε κ R₀ σ (L₁ ∪ L₂) ∧ w397575 P B C σ (L₁ ∪ L₂) =
      (#τ₁.A' / #σ.A' : ℝ) * w397575 P B C τ₁ L₁ + (#τ₂.A' / #σ.A' : ℝ) * w397575 P B C τ₂ L₂ := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨w747348, w583709, w462446⟩ := h2
  have w255330 : ∀ τ ∈ L₁, τ.A' ⊆ τ₁.A' := fun τ hτ => by
    rw [← a3]; exact Finset.subset_biUnion_of_mem v750023.A' hτ
  have w804401 : ∀ τ ∈ L₂, τ.A' ⊆ τ₂.A' := fun τ hτ => by
    rw [← w462446]; exact Finset.subset_biUnion_of_mem v750023.A' hτ
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨x, hx⟩ := (a1 τ h₁).1.2.1
    exact Finset.disjoint_left.1 hd (w255330 τ h₁ hx) (w804401 τ h₂ hx)
  refine ⟨⟨fun τ hτ => ?_, ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hτ with hτ | hτ
    · obtain ⟨c1, c2, w915672, w905775, w383179, w550517⟩ := a1 τ hτ
      exact ⟨c1, hr1.1.trans c2, w915672.trans hr1.2.1, w905775.trans hr1.2.2.1, w383179.trans hr1.2.2.2, w550517⟩
    · obtain ⟨c1, c2, w915672, w905775, w383179, w550517⟩ := w747348 τ hτ
      exact ⟨c1, w367731.1.trans c2, w915672.trans w367731.2.1, w905775.trans w367731.2.2.1, w383179.trans w367731.2.2.2, w550517⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨a2, w583709, fun τ hτ τ' hτ' _ => hd.mono (w255330 τ hτ) (w804401 τ' hτ')⟩
  · rw [Finset.union_biUnion, a3, w462446, hu]
  · have w860464 : (0 : ℝ) < #τ₁.A' := by exact_mod_cast hn1.card_pos
    have h2' : (0 : ℝ) < #τ₂.A' := by exact_mod_cast hn2.card_pos
    have hσ : (0 : ℝ) < #σ.A' := by
      rw [← hu]; exact_mod_cast (hn1.mono  Finset.subset_union_left).card_pos
    unfold w397575
    rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr    rfl fun τ _ => ?_ <;> field_simp

private theorem w162517 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : v750023 K)
    (hA : σ.A' ⊆ A) (h : ¬ σ.w993365 P) : ∀ q ∈ P, σ.n q ≤ bound P A := by
  intro q hq
  by_contra hlt
  push Not at hlt
  apply h
  intro a ha a' ha' he
  have h1 := congrFun he q
  simp only [v711957, hq, ite_true] at h1
  have h2 : a' ∈ {y : K | y = a ∨ σ.n q ≤ v121985 q (y - a)} := by rw [h1]; exact Or.inl rfl
  rcases h2 with h2 | h2
  · exact h2.symm
  · exfalso
    have hm : (q, a, a') ∈ P ×ˢ A ×ˢ A := by simp [hq, hA ha, hA ha']
    have := Finset.le_sup (f := fun t : HeightOneSpectrum (𝓞 K) × K × K => (v121985 t.1 (t.2.2 - t.2.1)).toNat) hm
    have h3 : v121985 q (a' - a) ≤ bound P A :=
      calc v121985 q (a' - a) ≤ ((v121985 q (a' - a)).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ _ := by unfold bound; exact_mod_cast this
    omega

private theorem w224572 {Ω α β β' : Type} (μ : w403676 Ω) (X : Ω → α) {Y : Ω → β} {Y' : Ω → β'}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω' = Y ω ↔ Y' ω' = Y' ω) : μ.w974530 X Y = μ.w974530 X Y' := by
  unfold w403676.w974530
  rw [w403676.w860075 μ (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, Y' ω)) fun ω hω ω' w399353 => by
      simp only [Prod.mk.injEq, h ω hω ω' w399353], w403676.w860075 μ h]

private theorem w620751 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ τ : v750023 K)
    (hA : τ.A' = σ.A') (hres : v711957 P τ.n = v711957 P σ.n)
    (hl : ∀ a ∈ σ.A', ∀ a' ∈ σ.A', τ.lam.r a a' ↔ σ.lam.r a a')
    (hm : ∀ c ∈ C, ∀ c' ∈ C, τ.mu.r c c' ↔ σ.mu.r c c')
    (hF : ∀ x ∈ σ.A' ×ˢ C, ∀ y ∈ σ.A' ×ˢ C, τ.F.r x y ↔ σ.F.r x y) : τ.w250974 P B C = σ.w250974 P B C := by
  have w451795 : τ.v008408 B C = σ.v008408 B C := by unfold v750023.v008408; rw [hA]
  have hs : ∀ ω ∈ (σ.v008408 B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [v750023.v008408, w403676.v656763] using hω
  have w823203 : (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => Quotient.mk τ.lam ω.1) =
      (σ.v008408 B C).w974530 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) :=
    w224572 _ _ fun ω hω ω' w399353 => by
      rw [Quotient.eq, Quotient.eq]; exact hl _ (hs ω' w399353).1 _ (hs ω hω).1
  have w748634 : (σ.v008408 B C).w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk τ.mu ω.2.2) =
      (σ.v008408 B C).w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) :=
    w224572 _ _ fun ω hω ω' w399353 => by
      rw [Quotient.eq, Quotient.eq]; exact hm _ (hs ω' w399353).2.2 _ (hs ω hω).2.2
  have w874698 : (σ.v008408 B C).w974530 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk τ.F (ω.1, ω.2.2)) =
      (σ.v008408 B C).w974530 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
    w224572 _ _ fun ω hω ω' w399353 => by
      rw [Quotient.eq, Quotient.eq]
      exact hF (ω'.1, ω'.2.2) (Finset.mem_product.2 ⟨(hs ω' w399353).1, (hs ω' w399353).2.2⟩) (ω.1, ω.2.2)
        (Finset.mem_product.2 ⟨(hs ω hω).1, (hs ω hω).2.2⟩)
  unfold w250974
  rw [w451795, hres, w823203, w748634, w874698]

private theorem w067276 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ τ : v750023 K)
    (hA : τ.A' = σ.A') (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F)
    (hle : ∀ q ∈ P, σ.n q ≤ bound P A)
    (h : τ.w250974 P B C < σ.w250974 P B C ∨ ∃ q ∈ P, τ.n = Function.update σ.n q (σ.n q + 1)) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (#τ.A', w140197 C τ, w973506 P A τ)
      (#σ.A', w140197 C σ, w973506 P A σ) := by
  obtain ⟨hn, hl, hm, hF⟩ := hr
  have s1 : (τ.A' ×ˢ τ.A').filter (fun p => τ.lam.r p.1 p.2) ⊆
      (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hl hx.2⟩
  have s2 : (C ×ˢ C).filter (fun p => τ.mu.r p.1 p.2) ⊆ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hm hx.2⟩
  have w624511 : ((τ.A' ×ˢ C) ×ˢ (τ.A' ×ˢ C)).filter (fun p => τ.F.r p.1 p.2) ⊆
      ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hF hx.2⟩
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have w915672 := Finset.card_le_card w624511
  have w618899 : w140197 C τ ≤ w140197 C σ := by unfold w140197; omega
  have hnl : ∀ q ∈ P, (bound P A + 1 - τ.n q).toNat ≤ (bound P A + 1 - σ.n q).toNat :=
    fun q _ => by have : σ.n q ≤ τ.n q := hn q; omega
  have hstrict : (∃ q ∈ P, σ.n q < τ.n q) → w973506 P A τ < w973506 P A σ := by
    rintro ⟨q, hq, hlt⟩
    exact Finset.sum_lt_sum hnl ⟨q, hq, by have := hle q hq; omega⟩
  rw [hA]
  rcases lt_or_eq_of_le w618899 with hlt | heq
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  rw [heq]
  refine Prod.Lex.right _ (Prod.Lex.right _ (hstrict ?_))
  rcases h with w849384 | ⟨q, hq, w974735⟩
  · by_contra hno
    push Not at hno
    have hneq : ∀ q ∈ P, τ.n q = σ.n q := fun q hq => le_antisymm (hno q hq) (hn q)
    have hres : v711957 P τ.n = v711957 P σ.n := by
      funext x q
      unfold v711957
      split_ifs with hq
      · rw [hneq q hq]
      · rfl
    unfold w140197 at heq
    have w926895 := Finset.eq_of_subset_of_card_le s1 (by omega)
    have E2 := Finset.eq_of_subset_of_card_le s2 (by omega)
    have w209888 := Finset.eq_of_subset_of_card_le w624511 (by omega)
    refine absurd (w620751 P B C σ τ hA hres ?_ ?_ ?_) w849384.ne
    · intro a ha a' ha'
      refine ⟨fun h => hl h, fun h => ?_⟩
      have hx : (a, a') ∈ (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, ha'⟩, h⟩
      rw [← w926895] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro c hc c' hc'
      refine ⟨fun h => hm h, fun h => ?_⟩
      have hx : (c, c') ∈ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, hc'⟩, h⟩
      rw [← E2] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro x hx y hy
      refine ⟨fun h => hF h, fun h => ?_⟩
      have hz : (x, y) ∈ ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, h⟩
      rw [← w209888] at hz
      exact (Finset.mem_filter.1 hz).2
  · exact ⟨q, hq, by rw [w974735, Function.update_self]; omega⟩

private theorem w209051 (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (σ : v750023 K)
    (w573381 : σ.v225906 P A C) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) :
    ({ σ with A' := D } : v750023 K).v225906 P A C := by
  obtain ⟨h1, -, h3, h4, h5⟩ := w573381
  exact ⟨hD.trans h1, hD0, fun a ha a' ha' c hc c' hc' h => h3 a (hD ha) a' (hD ha') c hc c' hc' h,
    fun a ha a' ha' c hc c' hc' h h' => h4 a (hD ha) a' (hD ha') c hc c' hc' h h',
    fun a ha a' ha' c hc h => h5 a (hD ha) a' (hD ha') c hc h⟩

private theorem w197457 (B C : Finset K) (R₀ : ℕ) (σ : v750023 K)
    (h : ∀ a ∈ σ.A', #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.w949345 C a p.2 < R₀)) : σ.w386871 B C R₀ := by
  unfold w386871
  rw [w403676.w861787, Finset.mul_sum, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum h

private theorem w520566 (B C : Finset K) (R₀ : ℕ) (σ : v750023 K) :
    ({ σ with A' := σ.w757149 B C R₀ } : v750023 K).w386871 B C R₀ := by
  refine w197457 B C R₀ _ fun _ ha => ?_
  have hb := (Finset.mem_filter.1 ha).2
  refine hb.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) hp.2⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
  exact ⟨⟨Finset.filter_subset _ _ hx.1.1, hx.1.2⟩, hx.2⟩

private theorem w160769 (B C : Finset K) (R₀ : ℕ) (σ : v750023 K) (h : σ.A' ⊆ σ.w757149 B C R₀) :
    σ.w386871 B C R₀ :=
  w197457 B C R₀ σ fun _ ha => (Finset.mem_filter.1 (h ha)).2

private theorem w847283 (hE : w003576) {α β : Type} (B C : Finset K) (σ : v750023 K) (D : Finset K)
    (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (w221876 : (σ.A' \ D).Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (X : K × K × K → α) (Y : K × K × K → β) :
    (σ.v008408 B C).w974530 X Y ≤ Real.log 2 + (#D / #σ.A' : ℝ) * (w403676.v656763 (D ×ˢ B ×ˢ C)).w974530 X Y +
        (#(σ.A' \ D) / #σ.A' : ℝ) * (w403676.v656763 ((σ.A' \ D) ×ˢ B ×ˢ C)).w974530 X Y ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * (w403676.v656763 ((σ.A' \ D) ×ˢ B ×ˢ C)).w974530 X Y ≤
        (σ.v008408 B C).w974530 X Y := by
  have hs : σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C = (σ.A' \ D) ×ˢ B ×ˢ C := by
    ext ⟨a, b, c⟩; simp only [Finset.mem_sdiff, Finset.mem_product]; tauto
  have ht : D ×ˢ B ×ˢ C ⊆ σ.A' ×ˢ B ×ˢ C := Finset.product_subset_product_left hD
  have w846707 : (D ×ˢ B ×ˢ C).Nonempty := hD0.product (hB.product hC)
  have hu0 : (σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C).Nonempty := by rw [hs]; exact w221876.product (hB.product hC)
  have w671926 : (0 : ℝ) < #σ.A' := by exact_mod_cast (hD0.mono hD).card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have w819175 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have p1 : (#(D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #D / #σ.A' := by
    simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have p2 : (#(σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #(σ.A' \ D) / #σ.A' := by
    rw [hs]; simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have w217862 := w403676.w656302 (w846707.mono ht)
  have split := w403676.w042130 _ _ X Y ht w846707 hu0
  rw [p1, p2, hs] at split
  have h1 := w403676.w509066 hE _ w217862 (w846707.mono ht) X Y (· ∈ D ×ˢ B ×ˢ C)
  have h2 := (hE (w403676.v656763 (σ.A' ×ˢ B ×ˢ C)) X Y (fun ω => (Y ω, ω ∈ D ×ˢ B ×ˢ C)) w217862).2.2.2.1
    fun _ _ _ _ h => congrArg Prod.fst h
  have h3 := (hE (w403676.v656763 (D ×ˢ B ×ˢ C)) X Y X (w403676.w656302 w846707)).1
  have h4 : (0 : ℝ) ≤ #D / #σ.A' := by positivity
  show (w403676.v656763 (σ.A' ×ˢ B ×ˢ C)).w974530 X Y ≤ _ ∧ _ ≤ (w403676.v656763 (σ.A' ×ˢ B ×ˢ C)).w974530 X Y
  rw [split] at h1 h2
  exact ⟨by linarith, by nlinarith [mul_nonneg h4 h3]⟩

private theorem w443997 (hE : w003576) (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K)
    (σ : v750023 K) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (w221876 : (σ.A' \ D).Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    σ.w630835 P B C ≤ (#D / #σ.A' : ℝ) * ({ σ with A' := D } : v750023 K).w630835 P B C +
        (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : v750023 K).w630835 P B C + 2 * Real.log 2 ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : v750023 K).w250974 P B C ≤ σ.w250974 P B C := by
  obtain ⟨a1, -⟩ := w847283 hE B C σ D hD hD0 w221876 hB hC (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1))
  obtain ⟨a2, -⟩ := w847283 hE B C σ D hD hD0 w221876 hB hC (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
  obtain ⟨-, w747348⟩ := w847283 hE B C σ D hD hD0 w221876 hB hC (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1)
  obtain ⟨-, w583709⟩ := w847283 hE B C σ D hD hD0 w221876 hB hC (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1)
  obtain ⟨-, w462446⟩ := w847283 hE B C σ D hD hD0 w221876 hB hC (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
  obtain ⟨-, w810668⟩ := w847283 hE B C σ D hD hD0 w221876 hB hC (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
  obtain ⟨-, w623347⟩ := w847283 hE B C σ D hD hD0 w221876 hB hC (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
  constructor
  · simp only [w630835, v008408] at *; linarith
  · simp only [w250974, v008408, mul_add] at *; linarith

end v750023

open v750023 in
private theorem w922287 (hE : w003576) (ε κ : ℝ) (R₀ : ℕ) {K : Type} [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (hε : 0 < ε) (hκ : 0 < κ)
    (hB : B.Nonempty) (hC : C.Nonempty) (σ : v750023 K) (w573381 : σ.v225906 P A C) :
    ∃ L, w772755 P A B C ε κ R₀ σ L ∧
      σ.w630835 P B C - ε * σ.w250974 P B C - 4 * Real.log 2 / κ ≤ w397575 P B C σ L := by
  induction σ using (InvImage.wf (fun σ : v750023 K => (#σ.A', w140197 C σ, w973506 P A σ))
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))).induction
    with
  | _ σ ih =>
  have hc0 : 0 ≤ 4 * Real.log 2 / κ := by positivity
  by_cases hk : σ.w587621 P A B C ε κ R₀ ∨ σ.w993365 P ∨ σ.w386871 B C R₀
  · obtain ⟨h1, h2⟩ := w389345 P A B C ε κ R₀ σ w573381 hk
    refine ⟨{σ}, h1, ?_⟩
    have := w367468 hE P σ w573381.2.1 hB hC
    rw [h2]; nlinarith
  obtain ⟨hS, w883164, hXD⟩ : ¬ σ.w587621 P A B C ε κ R₀ ∧ ¬ σ.w993365 P ∧ ¬ σ.w386871 B C R₀ := by tauto
  have hle := w162517 P A σ w573381.1 w883164
  have w286148 : ∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ v711957 P σ.n a = v711957 P σ.n a' := by
    by_contra h
    push Not at h
    exact w883164 fun a ha a' ha' he => by_contra fun w713276 => h a ha a' ha' w713276 he
  by_cases w773502 : ∃ τ₁ τ₂, w163250 P A B C σ τ₁ τ₂ ε
  · obtain ⟨τ₁, τ₂, ⟨hv1, w291978, hd, hu, hr⟩, hl, hp⟩ := w773502
    have hr1 := hr τ₁ (by simp)
    have w367731 := hr τ₂ (by simp)
    have w732630 : (0 : ℝ) < #σ.A' := by exact_mod_cast w573381.2.1.card_pos
    rcases w291978 with w032940 | w291978
    · have hA1 : τ₁.A' = σ.A' := by rw [← hu, w032940, Finset.union_empty]
      have hlt := w067276 P A B C σ τ₁ hA1 hr1 hle (by
        rcases hp with hp | ⟨-, -, -, -, -, hq⟩
        · left; simpa [v463997, hA1, w032940, w732630.ne'] using hp
        · exact Or.inr hq)
      obtain ⟨L, hL, hm⟩ := ih τ₁ hlt hv1
      obtain ⟨hL', he⟩ := w364003    P A B C ε κ R₀ σ τ₁ L hL hA1 hr1
      refine ⟨L, hL', ?_⟩
      rw [he]
      simp only [v463997, hA1, w032940, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero,
        div_self w732630.ne', one_mul] at hl
      linarith
    · have hn1 := hv1.2.1
      have hn2 := w291978.2.1
      have hs1 : τ₁.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => by
          obtain ⟨x, hx⟩ := hn2
          exact Finset.disjoint_left.1 hd (h ▸ Finset.mem_union_right _ hx) hx⟩
      have w344415 : τ₂.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => by
          obtain ⟨x, hx⟩ := hn1
          exact Finset.disjoint_right.1 hd (h ▸ Finset.mem_union_left _ hx) hx⟩
      obtain ⟨L₁, hL₁, hm₁⟩ := ih τ₁ (Prod.Lex.left _ _ (Finset.card_lt_card hs1)) hv1
      obtain ⟨L₂, hL₂, hm₂⟩ := ih τ₂ (Prod.Lex.left _ _ (Finset.card_lt_card w344415)) w291978
      obtain ⟨h, hsum⟩ := w737556 P A B C ε κ R₀ σ τ₁ τ₂ L₁ L₂ hL₁ hL₂ hr1 w367731 hd hu hn1 hn2
      refine ⟨L₁ ∪ L₂, h, ?_⟩
      rw [hsum]
      have hp1 : (0 : ℝ) ≤ #τ₁.A' / #σ.A' := by positivity
      have hp2 : (0 : ℝ) ≤ #τ₂.A' / #σ.A' := by positivity
      have w703883 : (#τ₁.A' / #σ.A' : ℝ) + #τ₂.A' / #σ.A' = 1 := by
        rw [← add_div, div_eq_one_iff_eq w732630.ne', ← hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
      unfold v463997 at hl
      nlinarith [mul_le_mul_of_nonneg_left hm₁ hp1, mul_le_mul_of_nonneg_left hm₂ hp2]
  · have w373821 : κ / 2 * #σ.A' ≤ #(σ.w757149 B C R₀) := by
      by_contra h
      push Not at h
      exact hS ⟨w573381, w286148, h, fun τ₁ τ₂ hc => w773502 ⟨τ₁, τ₂, hc⟩⟩
    have w732630 : (0 : ℝ) < #σ.A' := by exact_mod_cast w573381.2.1.card_pos
    have w440627 : σ.w757149 B C R₀ ⊆ σ.A' := Finset.filter_subset _ _
    have hD0 : (σ.w757149 B C R₀).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < #(σ.w757149 B C R₀) := lt_of_lt_of_le (by positivity) w373821
      exact_mod_cast this
    have w221876 : (σ.A' \ σ.w757149 B C R₀).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hXD (w160769 B C R₀ σ h)
    have w889214 := w209051 P A C σ w573381 _ w440627 hD0
    have w910205 := w209051 P A C σ w573381 _ Finset.sdiff_subset w221876
    obtain ⟨w677806, w646408, w944736⟩ := ih { σ with A' := σ.A' \ σ.w757149 B C R₀ }
      (Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset w440627 hD0))) w910205
    obtain ⟨hs1, w344415⟩ := w389345 P A B C ε κ R₀ _ w889214 (Or.inr (Or.inr (w520566 B C R₀ σ)))
    obtain ⟨h, hsum⟩ := w737556 P A B C ε κ R₀ σ _ _ _ w677806 hs1 w646408
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset w440627) hD0 w221876
    refine ⟨_, h, ?_⟩
    rw [hsum, w344415]
    obtain ⟨hc1, w009678⟩ := w443997 hE P B C σ _ w440627 hD0 w221876 hB hC
    have w718960 : (0 : ℝ) ≤ #(σ.A' \ σ.w757149 B C R₀) / #σ.A' := by positivity
    have w703883 : (#(σ.w757149 B C R₀) / #σ.A' : ℝ) + #(σ.A' \ σ.w757149 B C R₀) / #σ.A' = 1 := by
      rw [← add_div, div_eq_one_iff_eq w732630.ne', ← Nat.cast_add, add_comm, Finset.card_sdiff_add_card_eq_card w440627]
    have w105227 : κ / 2 ≤ (#(σ.w757149 B C R₀) / #σ.A' : ℝ) := by rw [le_div_iff₀ w732630]; exact w373821
    have w844735 : 2 * Real.log 2 ≤ 4 * Real.log 2 / κ * (#(σ.w757149 B C R₀) / #σ.A' : ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc 2 * Real.log 2 = 4 * Real.log 2 / κ * (κ / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left w105227 (by positivity)
    have w449617 := w367468 hE P ({ σ with A' := σ.A' \ σ.w757149 B C R₀ } : v750023 K) w221876 hB hC
    nlinarith [mul_le_mul_of_nonneg_left w944736 w718960, mul_le_mul_of_nonneg_left w009678 hε.le]

theorem w097710 : w109878 := by
  intro hE ε κ R₀ K _ _ P A B C σ₀ hε hκ _ hB hC _ w573381
  obtain ⟨L, ⟨h1, h2, h3⟩, h4⟩ := w922287 hE ε κ R₀ P A B C hε hκ hB hC σ₀ w573381
  exact ⟨L, h1, h2, h3, h4⟩

end w387988.w898504
