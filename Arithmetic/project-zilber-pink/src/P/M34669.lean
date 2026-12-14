module
public import P.M74610
public import P.M28100
public import P.M19182
public import P.M45706

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w839973

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w659733 {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) : w408918 β a (i, β) = a i := by
  simp [w408918]

theorem w196653 {ν : Type} {β τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ β) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) :
    w408918 β a (i, τ') = 0 := by
  simp [w408918, h]

theorem w797619 (n : ℕ) : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w860238 (g : w566519) : g.w616240 (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem w973200 {ν : Type} (n : ℕ) (g : w566519) (β : L ≃ₐ[ℚ] L) {a : ν → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i, w849085 n (a i) ∧ g.w616240 (a i) ∧ ∀ m μ, a i m μ ≤ 1) (t : ν × (L ≃ₐ[ℚ] L)) :
    w849085 n (w408918 β a t) ∧ g.w616240 (w408918 β a t) ∧ ∀ m μ, w408918 β a t m μ ≤ 1 := by
  obtain ⟨i, τ'⟩ := t
  by_cases h : τ' = β
  · subst h
    rw [w659733]
    exact ha i
  · rw [w196653 h]
    exact ⟨w797619 n, w860238 g, fun _ _ => by simp⟩

theorem w403454 : NumberField.house (0 : L) = 0 := by
  simp [NumberField.house]

theorem w517661 (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem w854891 (σ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    NumberField.house ((σ • x : 𝓞 L) : L) ≤ NumberField.house (x : L) := by
  have hc : ((σ • x : 𝓞 L) : L) = σ (x : L) := by first | rfl | simp [AlgEquiv.smul_def]
  rw [hc]
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun φ => ?_
  exact NumberField.norm_embedding_le_house (x : L) (φ.comp (σ : L →+* L))

end w839973

theorem w964974 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : w555471 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g →
    ∀ (w501155 : L ≃ₐ[ℚ] L) (p : v921748 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T →
    ∀ (S : σ → v088177 g) (hi : σ → ℝ), (∀ α, (S α).w098372 (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (w166199 w073512 : σ → ℕ) [∀ α, NeZero (w166199 α)] [∀ α, NeZero (w073512 α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ w073512 α) → (∀ α, (w073512 α : ℝ) * sc.T ^ c ≤ w166199 α) →
      (∀ α, 4 * (Fintype.card w.D : ℝ) * w.w809109 ^ 3 * NumberField.house (π : L) * (w073512 α : ℝ) ≤ sc.τ * w166199 α) →
      ∑ α, ((Fintype.card w.D : ℝ) * Real.log (w166199 α) + (Fintype.card w.D : ℝ) * Real.log (w073512 α)) ≤ sc.T →
    ∀ (U : ∀ α, w131897 → w778835 w.D (w166199 α)) (w249891 : ∀ α, w131897 → w778835 w.D (w073512 α)), w369767 (fun ω α => (U α ω, w249891 α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → w131897 → 𝓞 L),
      (∀ A α, V A (.inl α) = if α ∈ A then w.w623945 1 (w.w425505 w501155 (U α) fun o => -(π * w.w623945 w501155 (w249891 α) o))
        else w.w623945 1 (U α)) → (∀ A α, V A (.inr α) = w.w623945 1 (w249891 α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P' : ℕ) ^ sc.n),
        w.w356504 P' sc.n (sc.τ / 4) E (V A)) →
    ∀ x : Finset σ → w.W.M.F,
      (∀ A, w.w937997 sc (w408918 w501155 fun k : σ ⊕ σ => k.elim
        (fun α => w775606 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
        (fun α => w775606 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x ∅))
        ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  refine ⟨Exists.choose hS, ?_⟩
  set c := Exists.choose hS
  intro w sc g hR w501155 p hP π hπ _ _ _ σ _ _ hσ S hi w773264 hf s hs w166199 w073512 _ _ w715305 w908310 w556389 w463900 U w249891 hUY
    V hVl hVr hE x hx
  have hβ := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w852036 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.w971371
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have w359332 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  set st : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun k => k.elim
    (fun α => w775606 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
    (fun α => w775606 g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)
  have hb : ∀ k : σ ⊕ σ, w849085 sc.n (st k) ∧ g.w616240 (st k) ∧ ∀ m μ, st k m μ ≤ 1 := by
    rintro (β | β)
    · exact w883580.w389565 sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (w359332 β) 0
    · exact w883580.w389565 sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (w359332 β) 1
  have w894379 : ∀ k : σ ⊕ σ, NeZero (w883580.w775997.w343640 w166199 w073512 k) := by
    rintro (β | β) <;> simp only [w883580.w775997.w343640, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have w890963 : ∀ β, (Fintype.card w.D : ℝ) * Real.log (w166199 β) ≤ sc.T ∧
      (Fintype.card w.D : ℝ) * Real.log (w073512 β) ≤ sc.T := by
    intro β
    have hnn : ∀ β, 0 ≤ (Fintype.card w.D : ℝ) * Real.log (w166199 β) + (Fintype.card w.D : ℝ) * Real.log (w073512 β) :=
      fun β => add_nonneg (mul_nonneg w579870 (Real.log_natCast_nonneg _)) (mul_nonneg w579870 (Real.log_natCast_nonneg _))
    have h1 := Finset.single_le_sum (f := fun β =>
      (Fintype.card w.D : ℝ) * Real.log (w166199 β) + (Fintype.card w.D : ℝ) * Real.log (w073512 β))
      (fun β _ => hnn β) (Finset.mem_univ β)
    have h2 := mul_nonneg w579870 (Real.log_natCast_nonneg (w166199 β))
    have h3 := mul_nonneg w579870 (Real.log_natCast_nonneg (w073512 β))
    constructor <;> linarith
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (w883580.w775997.w343640 w166199 w073512 k : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (w883580.w775997.w343640 w166199 w073512 k) ≤ sc.T := by
    rintro (β | β)
    · refine ⟨?_, ?_⟩
      · have h1 := w715305 β
        have h2 := w908310 β
        have h3 : (w073512 β : ℝ) ≤ w073512 β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)
        simp only [w883580.w775997.w343640, Sum.elim_inl]
        linarith
      · simpa only [w883580.w775997.w343640, Sum.elim_inl] using (w890963 β).1
    · simpa only [w883580.w775997.w343640, Sum.elim_inr] using And.intro (w715305 β) (w890963 β).2
  have w570746 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (w778835 w.D q) : ℝ) = Real.exp ((Fintype.card w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [w778835, Fintype.card_pi, ZMod.card]
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ),
      V A k = w.w623945 1 (w883580.Field.v690086.w775997.w730396 w w501155 π A U w249891 k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases w393177 : β ∈ A <;> simp only [w883580.Field.v690086.w775997.w730396, w393177, ↓reduceIte] <;> rfl
    · rw [hVr]; rfl
  have w144190 : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have w713276 : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, w713276]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x A))
        ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α w097204
    have w196010 : w369767 (v908891 (U α) (w249891 α)) := (w834876.1 hUY).1 α
    have w072843 : w369767 (U α) := w063112.w812984 w196010
    obtain ⟨lo, hi', hlo, w475534, hhi, w502249, hdiff⟩ :=
      w883580.w517326 sc g hK hn p.1.P (S α) (hi α) (w773264 α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card w.D : ℝ) *
        Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) ≤ sc.T := by
      rw [Fintype.card_congr (w883580.w775997.w395880 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      exact (mul_le_mul_of_nonneg_left this w579870).trans hσ
    have w220781 : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, w249891 j ω)) = (fun j : {β // β ≠ α} => (U j ω', w249891 j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ w249891 j ω = w249891 j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have w882960 : (Fintype.card (w778835 w.D (w073512 α)) : ℝ) ≤ Real.exp sc.T := by
      rw [w570746]; exact Real.exp_le_exp.2 (w890963 α).2
    have w796717 : (Fintype.card (∀ j : {β // β ≠ α}, w778835 w.D (w166199 j) × w778835 w.D (w073512 j)) : ℝ) ≤ Real.exp sc.T := by
      have heq : ∏ j : {β // β ≠ α}, ((Fintype.card (w778835 w.D (w166199 j) × w778835 w.D (w073512 j)) : ℕ) : ℝ) =
          Real.exp (∑ j : {β // β ≠ α},
            ((Fintype.card w.D : ℝ) * Real.log (w166199 j) + (Fintype.card w.D : ℝ) * Real.log (w073512 j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.card_prod, Nat.cast_mul, w570746, w570746, Real.exp_add]
      rw [Fintype.card_pi, Nat.cast_prod, heq]
      refine Real.exp_le_exp.2 (le_trans ?_ w463900)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => (Fintype.card w.D : ℝ) * Real.log (w166199 β) +
          (Fintype.card w.D : ℝ) * Real.log (w073512 β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (mul_nonneg w579870 (Real.log_natCast_nonneg _)) (mul_nonneg w579870 (Real.log_natCast_nonneg _))
    have w015004 : w369767 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, w249891 j ω)), w249891 α ω)) :=
      w063112.w523873 hUY ((Equiv.piSplitAt α fun β => w778835 w.D (w166199 β) × w778835 w.D (w073512 β)).trans
        { toFun := fun z => (z.1.1, z.2, z.1.2), invFun := fun z => ((z.1, z.2.2), z.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, w369767 (w883580.Field.v690086.w775997.w730396 w w501155 π A U w249891 k) := by
      rintro (β | β)
      · have hp : w369767 (v908891 (U β) (w249891 β)) := (w834876.1 hUY).1 β
        by_cases w393177 : β ∈ A
        · simp only [w883580.Field.v690086.w775997.w730396, w393177, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := w250976.1 hp
          exact (Indep.w381272 hX hXY fun y =>
            Equiv.addRight (w909024 (w.v072991 w501155) (w166199 β) (-(π * w136914 (w.v072991 w501155) y)))).1
        · simp only [w883580.Field.v690086.w775997.w730396, w393177, ↓reduceIte]
          exact w063112.w812984 hp
      · exact w063112.w949131 ((w834876.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        w704569 (w883580.Field.v690086.w775997.w730396 w w501155 π A U w249891 (w883580.w775997.w395880 α (some (.inl b))))
          (fun ω j => (U j ω, w249891 j ω) : w131897 → ∀ j : {β // β ≠ α}, w778835 w.D (w166199 j) × w778835 w.D (w073512 j)) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have w713276 : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := w220781 ω ω' h ⟨β, w713276⟩
        have w791086 : U β ω = U β ω' := e1
        have w376330 : w249891 β ω = w249891 β ω' := e2
        show w883580.Field.v690086.w775997.w730396 w w501155 π A U w249891 (.inl β) ω =
          w883580.Field.v690086.w775997.w730396 w w501155 π A U w249891 (.inl β) ω'
        by_cases w393177 : β ∈ A
        · simp only [w883580.Field.v690086.w775997.w730396, w393177, ↓reduceIte, w178017.w425505, w178017.w623945, w791086, w376330]
        · simp only [w883580.Field.v690086.w775997.w730396, w393177, ↓reduceIte]
          exact w791086
      · have w713276 : β ≠ α := fun e => h2 (by rw [e])
        exact (w220781 ω ω' h ⟨β, w713276⟩).2
    have w148147 : ∀ P' ∈ sc.ω.S, ∃ E : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) → w131897 →
        ZMod ((P' : ℕ) ^ sc.n), w.w356504 P' sc.n (sc.τ / 4) E (fun γ => w.w623945 1
          (w883580.Field.v690086.w775997.w730396 w w501155 π A U w249891 (w883580.w775997.w395880 α (some γ)))) := by
      intro P' hP'
      obtain ⟨E, w271495⟩ := hE A P' hP'
      obtain ⟨w904687, w655835⟩ := w271495
      refine ⟨fun t => E (w883580.w775997.w395880 α (some t.1), t.2), ?_⟩
      unfold w178017.w356504
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (σ ⊕ σ) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) := fun a b => Classical.propDecidable (a = b)
      have hinj : Function.Injective (fun t : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) =>
          (w883580.w775997.w395880 α (some t.1), t.2)) := by
        rintro ⟨γ, τ₁⟩ ⟨γ', τ₂⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have := Option.some_injective _ ((w883580.w775997.w395880 α).injective h1)
        rw [this, h2]
      have hU' := w369767.v182645 w904687 hinj
      refine ⟨by convert hU' using 1, fun γ τ' => ?_⟩
      have h := w655835 (w883580.w775997.w395880 α (some γ)) τ'
      rw [hVc A] at h
      exact h
    have hx0 := w883580.Field.v690086.w775997.w779773 w sc (w883580.w775997.w395880 α)
      (fun t => (w839973.w973200 sc.n g w501155 hb t).1) (hx A)
    have hx1 := w883580.Field.v690086.w775997.w779773 w sc (w883580.w775997.w395880 α)
      (fun t => (w839973.w973200 sc.n g w501155 hb t).1) (hx (insert α A))
    have hV0 : V A (.inl α) = w.w623945 1 (U α) := by rw [hVl]; simp only [w097204, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) = w.w623945 1 (w.w425505 w501155 (U α) fun o => -(π * w.w623945 w501155 (w249891 α) o)) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have w113084 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp w072843.1 (fun z : w778835 w.D (w166199 α) => w136914 (w.v072991 1) z)
    have w262874 : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp w196010.1 (fun z : w778835 w.D (w166199 α) × w778835 w.D (w073512 α) =>
        w136914 (w.v072991 1) (w251105 (w.v072991 w501155) z.1 (-(π * w136914 (w.v072991 w501155) z.2))))
    have hp0 : v780494 (fun o => V A (.inl α) o ≠ w.w623945 1 (U α) o + (0 : 𝓞 L) * w.w623945 1 (w249891 α) o) ≤ sc.τ / 4 := by
      have : v780494 (fun o => V A (.inl α) o ≠ w.w623945 1 (U α) o + (0 : 𝓞 L) * w.w623945 1 (w249891 α) o) = 0 := by
        simp [hV0, v780494]
      rw [this]; linarith [sc.w282656]
    have hp1 : v780494 (fun o => V (insert α A) (.inl α) o ≠
        w.w623945 1 (U α) o + (w501155⁻¹ • (-π)) * w.w623945 1 (w249891 α) o) ≤ sc.τ / 4 := by
      rw [hV1]; exact w883580.Field.v690086.w775997.w605293 w w501155 w196010 π (w556389 α)
    have hu0 : p.1.ι (w501155 • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
    have hu1 : p.1.ι (w501155 • (w501155⁻¹ • (-π))) = 0 := by rw [_root_.smul_inv_smul, map_neg, hπ, neg_zero]
    have w308160 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
      have h0 : (0 : ℝ) ≤ sc.T := by linarith
      simpa [w839973.w403454] using h0
    have w239942 : Real.log (1 + NumberField.house ((w501155⁻¹ • (-π) : 𝓞 L) : L)) ≤ sc.T := by
      have h1 := w839973.w854891 w501155⁻¹ (-π)
      rw [show ((-π : 𝓞 L) : L) = -(π : L) from rfl, w839973.w517661] at h1
      have h2 := NumberField.house_nonneg ((w501155⁻¹ • (-π) : 𝓞 L) : L)
      have h3 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + NumberField.house ((w501155⁻¹ • (-π) : 𝓞 L) : L) by linarith)
      linarith
    have w399242 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V A (w883580.w775997.w395880 α o)) = fun o => o.elim (V A (.inl α)) fun β => w.w623945 1
          (w883580.Field.v690086.w775997.w730396 w w501155 π A U w249891 (w883580.w775997.w395880 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have w623127 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V (insert α A) (w883580.w775997.w395880 α o)) = fun o => o.elim (V (insert α A) (.inl α)) fun β =>
          w.w623945 1 (w883580.Field.v690086.w775997.w730396 w w501155 π A U w249891 (w883580.w775997.w395880 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, w144190 A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [w883580.w775997.w395880]
    rw [w399242] at hx0
    rw [w623127] at hx1
    haveI : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit,
        NeZero (w883580.w775997.w343640 w166199 w073512 (w883580.w775997.w395880 α (some β))) := fun β => w894379 _
    let w696289 : w646399 w sc g c {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit
        (∀ j : {β // β ≠ α}, w778835 w.D (w166199 j) × w778835 w.D (w073512 j)) (w778835 w.D (w073512 α)) (w166199 α)
        (fun β => w883580.w775997.w343640 w166199 w073512 (w883580.w775997.w395880 α (some β))) :=
      { j := ()
        τ := w501155
        card := hcard
        a := fun t => w408918 w501155 st (w883580.w775997.w395880 α t.1, t.2)
        w321324 := fun t => (w839973.w973200 sc.n g w501155 hb _).1
        w877958 := fun t => (w839973.w973200 sc.n g w501155 hb _).2.1
        le_one := fun t => (w839973.w973200 sc.n g w501155 hb _).2.2
        w056814 := g.β * sc.T
        w163821 := le_mul_of_one_le_right hβ.le w857782
        w288613 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
        int := fun m μ => by
          simp only [w839973.w659733]
          exact w883580.w775997.w268120 g (S α) (hi α) (s α) p.1.P (hs0 α) w852036 m μ
        w938749 := fun m μ hd => by
          simp only [w839973.w659733] at hd ⊢
          exact (hdiff m μ hd).2
        eq := fun τ' hτ' => by simp only [w839973.w196653 hτ']
        X := U α
        T₀ := fun ω j => (U j ω, w249891 j ω)
        T₁ := w249891 α
        w630560 := w796717
        w590745 := w882960
        w405995 := w015004
        U := fun β => w883580.Field.v690086.w775997.w730396 w w501155 π A U w249891 (w883580.w775997.w395880 α (some β))
        w154405 := fun β => hUc _
        w459856 := hF₀
        w380393 := fun _ => w063112.w656511 _
        w725041 := fun β => hQb _
        w290250 := w148147
        w868008 := ⟨w908310 α, (w890963 α).1⟩ }
    have w685318 : w696289.w875043 lo hi' := by
      intro m μ hd
      simp only [w696289, w839973.w659733] at hd
      exact (hdiff m μ hd).1
    exact (Exists.choose_spec hS) w sc g hR _ Unit _ _ (w166199 α) _ w696289 p hP lo hi' hlo w475534 hhi w502249 w685318 0 (w501155⁻¹ • (-π)) hu0 hu1
      w308160 w239942 (V A (.inl α)) (V (insert α A) (.inl α)) w113084 w262874 hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x ∅))
      ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x ∅)) ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x A))
              ((w.v485645 p).v885041 ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end w883580.Field.v690086
