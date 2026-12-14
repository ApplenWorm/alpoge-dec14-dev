module

public import P.M53389
public import P.M72478
public import P.M02033
public import P.M77977
public import P.M08107

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w903466

theorem w517326 (sc : w816080) (g : w566519) (hK : Real.exp (g.K * g.η) ≤ sc.T) (hn : (sc.n : ℝ) ≤ sc.T)
    (P : Nat.Primes) (S : v088177 g) (hi : ℝ) (hS : S.w098372 hi) (hf : ∀ i, S.f i ≤ sc.n) (s : ℝ)
    (hs : s = 0 ∨ g.β / sc.T ≤ s ∧ s ≤ g.β * sc.T) :
    ∃ lo hi' : ℝ, g.β ≤ lo ∧ lo ≤ hi' ∧ hi' ≤ g.β * sc.T ^ 2 ∧ hi' / lo ≤ P * (1 - 1 / sc.T) ∧
      ∀ m μ, ((w775606 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          w775606 g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
        (lo ≤ μ ∧ μ ≤ hi') ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((w775606 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          w775606 g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((w775606 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          w775606 g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
  have hβ := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w106705 : 0 < g.β * sc.T := by positivity
  have hs0 : 0 ≤ s := by
    rcases hs with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have key : ∀ m μ, ((w775606 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
      w775606 g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
      max g.β (3 * hi / (P : ℕ)) < μ ∧ μ ≤ min hi (g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((w775606 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          w775606 g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((w775606 g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          w775606 g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
    · obtain ⟨i, w838541, w494011⟩ := hμ
      rw [w775997.w378446 g S hi s P _ 0 w838541 w494011, w775997.w378446 g S hi s P _ 1 w838541 w494011]
        at hd ⊢
      unfold w726018 at hd ⊢
      by_cases hc : S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / ((P : ℕ) : ℝ) ≤ g.β * Real.exp (i * g.η)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hd ⊢
        set st := min (g.β * Real.exp (i * g.η)) (s / S.f i) with hst
        have he : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le))
        have w055818 : 0 ≤ st := le_min (by positivity) (div_nonneg hs0 (Nat.cast_nonneg _))
        have hmf : m < S.f i := by
          by_contra hm
          have h0 : S.f i - (m + 0) = 0 := by omega
          have h1 : S.f i - (m + 1) = 0 := by omega
          rw [h0, h1] at hd
          simp at hd
        have hcast : ((S.f i - (m + 0) : ℕ) : ℝ) = ((S.f i - (m + 1) : ℕ) : ℝ) + 1 := by
          have : S.f i - (m + 0) = S.f i - (m + 1) + 1 := by omega
          rw [this]; push_cast; ring
        have hd' : g.β * sc.T * (((((S.f i - (m + 0) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ) -
            ((((S.f i - (m + 1) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ)) = st := by
          rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), hcast]
          field_simp
          ring
        rw [hd']
        have hμ1 : g.β * Real.exp (i * g.η) < μ := w494011.1
        have w989617 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := w494011.2
        have w151538 : st ≠ 0 := by
          intro h0
          apply hd
          rcases mul_eq_zero.1 (hd'.trans h0) with h3 | h3
          · exact absurd h3 w106705.ne'
          · exact h3
        have w974735 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T := by
          have e1 := w775997.w680659 g (show i + 1 ≤ g.K by omega)
          rw [Nat.cast_succ] at e1
          have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
          linarith
        refine ⟨max_lt (by linarith) (by linarith [hc.2.2]), le_min (w989617.trans (hS i w838541 hc.1 hc.2.1))
          (w989617.trans w974735), ?_, (min_le_left _ _).trans hμ1.le⟩
        rcases hs with h | h
        · exfalso
          apply w151538
          rw [hst, h, zero_div]
          exact min_eq_right (by positivity)
        · have hf1 : (1 : ℝ) ≤ S.f i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc.2.1
          have w860469 : (S.f i : ℝ) ≤ sc.T := (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n).trans hn
          refine le_min ?_ ?_
          · calc g.β / sc.T ^ 2 ≤ g.β := div_le_self hβ.le (by nlinarith)
              _ ≤ _ := he
          · calc g.β / sc.T ^ 2 = g.β / sc.T / sc.T := by ring
              _ ≤ s / sc.T := div_le_div_of_nonneg_right h.1 w404670.le
              _ ≤ s / S.f i := div_le_div_of_nonneg_left hs0 (by linarith) w860469
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hd
        simp at hd
    · push Not at hμ
      simp [w775997.w140978 g S hi s P _ _ hμ] at hd
  by_cases hc : max g.β (3 * hi / (P : ℕ)) ≤ min hi (g.β * sc.T)
  · refine ⟨max g.β (3 * hi / (P : ℕ)), min hi (g.β * sc.T), le_max_left _ _, hc, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le)
    · have hhi : 0 < hi := by
        have := (le_max_left g.β (3 * hi / (P : ℕ))).trans (hc.trans (min_le_left _ _))
        linarith
      have h3 : 0 < 3 * hi / ((P : ℕ) : ℝ) := by positivity
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      calc min hi (g.β * sc.T) / max g.β (3 * hi / (P : ℕ)) ≤ hi / (3 * hi / (P : ℕ)) :=
            div_le_div₀ hhi.le (min_le_left _ _) h3 (le_max_right _ _)
        _ = ((P : ℕ) : ℝ) / 3 := by field_simp
        _ ≤ ((P : ℕ) : ℝ) * (1 - 1 / sc.T) := by nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, h3, h4⟩ := key m μ hd
      exact ⟨⟨h1.le, h2⟩, h3, h4⟩
  · refine ⟨g.β, g.β, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · exact le_mul_of_one_le_right hβ.le (by nlinarith)
    · rw [div_self hβ.ne']
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, -, -⟩ := key m μ hd
      exact absurd (h1.le.trans h2) hc

section

attribute [-instance] w357961.w075803.instNeZeroNatHPowValPrime_p

theorem w964974 (hS : w555471) : ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    ∀ (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (2 * Fintype.card σ + 1 : ℝ) ≤ sc.T →
    ∀ (S : σ → v088177 g) (hi : σ → ℝ), (∀ α, (S α).w098372 (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (w166199 w073512 : σ → ℕ) [∀ α, NeZero (w166199 α)] [∀ α, NeZero (w073512 α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ w073512 α) → (∀ α, (w073512 α : ℝ) * sc.T ^ c ≤ w166199 α) →
      (∀ α, 4 * (P : ℝ) * w073512 α ≤ sc.τ * w166199 α) → ∑ α, (Real.log (w166199 α) + Real.log (w073512 α)) ≤ sc.T →
    ∀ (U : ∀ α, w131897 → ZMod (w166199 α)) (w249891 : ∀ α, w131897 → ZMod (w073512 α)), w369767 (fun ω α => (U α ω, w249891 α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → w131897 → ℤ),
      (∀ A α, V A (.inl α) = if α ∈ A then w136914 (fun ω => U α ω - ((P * (w249891 α ω).val : ℕ) : ZMod (w166199 α)))
        else w136914 (U α)) → (∀ A α, V A (.inr α) = w136914 (w249891 α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : σ ⊕ σ → w131897 → ZMod ((P' : ℕ) ^ sc.n), w369767 (fun ω k => E k ω) ∧
        ∀ k, v780494 (fun ω => E k ω ≠ w398963 _ (V A k) ω) ≤ sc.τ / 4) →
    ∀ x : Finset σ → w.A.M.F,
      (∀ A, w.w937997 sc (fun k : σ ⊕ σ => k.elim
        (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x ∅))
        ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR P hP σ _ _ hσ S hi w773264 hf s hs w166199 w073512 _ _ w715305 w908310 w556389 w463900 U w249891 hUY V hVl hVr hE x hx
  have hβ := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w852036 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.w971371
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
  have hb : ∀ k : σ ⊕ σ, w849085 sc.n ((fun k : σ ⊕ σ => k.elim
      (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      g.w616240 ((fun k : σ ⊕ σ => k.elim
      (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      ∀ m μ, (fun k : σ ⊕ σ => k.elim
      (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k m μ ≤ 1 := by
    rintro (β | β)
    · exact w389565 sc.n g P (S β) (hi β) (hf β) (hs0 β) (w359332 β) 0
    · exact w389565 sc.n g P (S β) (hi β) (hf β) (hs0 β) (w359332 β) 1
  have w894379 : ∀ k : σ ⊕ σ, NeZero (w775997.w343640 w166199 w073512 k) := by
    rintro (β | β) <;> simp only [w775997.w343640, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have w502370 : ∀ k : σ ⊕ σ, Real.log (w775997.w343640 w166199 w073512 k) ≤ sc.T := by
    have hnn : ∀ β, 0 ≤ Real.log (w166199 β) + Real.log (w073512 β) := fun β =>
      add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    rintro (β | β)
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [w775997.w343640, Sum.elim_inl]
      linarith [Real.log_natCast_nonneg (w073512 β)]
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [w775997.w343640, Sum.elim_inr]
      linarith [Real.log_natCast_nonneg (w166199 β)]
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (w775997.w343640 w166199 w073512 k : ℝ) ∧
      (w775997.w343640 w166199 w073512 k : ℝ) ≤ Real.exp sc.T := by
    intro k
    have hpos : (0 : ℝ) < w775997.w343640 w166199 w073512 k := by
      have := (w894379 k).out
      exact_mod_cast Nat.pos_of_ne_zero this
    refine ⟨?_, ?_⟩
    · rcases k with β | β
      · have h1 := w715305 β
        have h2 := w908310 β
        have h3 : (w073512 β : ℝ) ≤ w073512 β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)
        simp only [w775997.w343640, Sum.elim_inl]
        linarith
      · simpa only [w775997.w343640, Sum.elim_inr] using w715305 β
    · calc (w775997.w343640 w166199 w073512 k : ℝ) = Real.exp (Real.log (w775997.w343640 w166199 w073512 k)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (w502370 k)
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ), V A k = w136914 (w775997.w730396 P A U w249891 k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases w393177 : β ∈ A
      · simp only [w775997.w730396, w393177, ↓reduceIte]; rfl
      · simp only [w775997.w730396, w393177, ↓reduceIte]; rfl
    · rw [hVr]; rfl
  have w144190 : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have w713276 : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, w713276]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x A))
        ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α w097204
    have w196010 : w369767 (v908891 (U α) (w249891 α)) := (w834876.1 hUY).1 α
    have w072843 : w369767 (U α) := w063112.w812984 w196010
    obtain ⟨lo, hi', hlo, w475534, hhi, w502249, hdiff⟩ :=
      w517326 sc g hK hn P (S α) (hi α) (w773264 α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) : ℝ) ≤ sc.T := by
      rw [Fintype.card_congr (w775997.w395880 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      linarith
    have w220781 : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, w249891 j ω)) = (fun j : {β // β ≠ α} => (U j ω', w249891 j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ w249891 j ω = w249891 j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have w882960 : (Fintype.card (ZMod (w073512 α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact (hQb (.inr α)).2
    have w796717 : (Fintype.card (∀ j : {β // β ≠ α}, ZMod (w166199 j) × ZMod (w073512 j)) : ℝ) ≤ Real.exp sc.T := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, ZMod.card]
      push_cast
      have hpos : ∀ j : {β // β ≠ α}, (0 : ℝ) < (w166199 j : ℝ) * w073512 j := fun j => by
        have h1 : (0 : ℝ) < w166199 j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h2 : (0 : ℝ) < w073512 j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        positivity
      have heq : ∏ j : {β // β ≠ α}, ((w166199 j : ℝ) * w073512 j) =
          Real.exp (∑ j : {β // β ≠ α}, (Real.log (w166199 j) + Real.log (w073512 j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (w166199 j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        have h2 : (w073512 j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        rw [← Real.log_mul h1 h2, Real.exp_log (hpos j)]
      rw [heq]
      refine Real.exp_le_exp.2 (le_trans ?_ w463900)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => Real.log (w166199 β) + Real.log (w073512 β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    have w015004 : w369767 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, w249891 j ω)), w249891 α ω)) :=
      w063112.w523873 hUY ((Equiv.piSplitAt α fun β => ZMod (w166199 β) × ZMod (w073512 β)).trans
        { toFun := fun p => (p.1.1, p.2, p.1.2), invFun := fun q => ((q.1, q.2.2), q.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, w369767 (w775997.w730396 P A U w249891 k) := by
      rintro (β | β)
      · have hp : w369767 (v908891 (U β) (w249891 β)) := (w834876.1 hUY).1 β
        by_cases w393177 : β ∈ A
        · simp only [w775997.w730396, w393177, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := w250976.1 hp
          exact (Indep.w381272 hX hXY fun y => Equiv.subRight ((P * y.val : ℕ) : ZMod (w166199 β))).1
        · simp only [w775997.w730396, w393177, ↓reduceIte]
          exact w063112.w812984 hp
      · exact w063112.w949131 ((w834876.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        w704569 (w775997.w730396 P A U w249891 (w775997.w395880 α (some (.inl b)))) (fun ω j => (U j ω, w249891 j ω) : w131897 → ∀ j : {β // β ≠ α}, _) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have w713276 : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := w220781 ω ω' h ⟨β, w713276⟩
        show w775997.w730396 P A U w249891 (.inl β) ω = w775997.w730396 P A U w249891 (.inl β) ω'
        by_cases w393177 : β ∈ A
        · simp only [w775997.w730396, w393177, ↓reduceIte]; rw [e1, e2]
        · simp only [w775997.w730396, w393177, ↓reduceIte]; exact e1
      · have w713276 : β ≠ α := fun e => h2 (by rw [e])
        exact (w220781 ω ω' h ⟨β, w713276⟩).2
    have w148147 : ∀ P' ∈ sc.ω.S, ∃ E : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit → w131897 → ZMod ((P' : ℕ) ^ sc.n),
        w369767 (fun ω β => E β ω) ∧
        ∀ β, v780494 (fun ω => E β ω ≠ w398963 _ (w136914 (w775997.w730396 P A U w249891 (w775997.w395880 α (some β)))) ω) ≤ sc.τ / 4 := by
      intro P' hP'
      obtain ⟨E, w904687, w655835⟩ := hE A P' hP'
      refine ⟨fun β => E (w775997.w395880 α (some β)), w369767.v182645 w904687 ?_, fun β => ?_⟩
      · intro β β' h
        exact Option.some_injective _ ((w775997.w395880 α).injective h)
      · rw [← hVc]; exact w655835 _
    have hx0 := w775997.w779773 w sc (w775997.w395880 α) (fun k => (hb k).1) (hx A)
    have hx1 := w775997.w779773 w sc (w775997.w395880 α) (fun k => (hb k).1) (hx (insert α A))
    have hV0 : V A (.inl α) = w136914 (U α) := by rw [hVl]; simp only [w097204, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) =
        w136914 (fun ω => U α ω - ((P * (w249891 α ω).val : ℕ) : ZMod (w166199 α))) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have w113084 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp w072843.1 (fun z : ZMod (w166199 α) => ((z.val : ℕ) : ℤ))
    have w262874 : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp w196010.1
        (fun z : ZMod (w166199 α) × ZMod (w073512 α) => (((z.1 - ((P * z.2.val : ℕ) : ZMod (w166199 α))).val : ℕ) : ℤ))
    have hp0 : v780494 (fun ω => V A (.inl α) ω ≠ w136914 (U α) ω + (0 : ℤ) * w136914 (w249891 α) ω) ≤ sc.τ / 4 := by
      have : v780494 (fun ω => V A (.inl α) ω ≠ w136914 (U α) ω + (0 : ℤ) * w136914 (w249891 α) ω) = 0 := by
        simp [hV0, v780494]
      rw [this]; linarith [sc.w282656]
    have hp1 : v780494 (fun ω => V (insert α A) (.inl α) ω ≠ w136914 (U α) ω + (-((P : ℕ) : ℤ)) * w136914 (w249891 α) ω) ≤
        sc.τ / 4 := by
      rw [hV1]; exact w775997.w605293 w196010 P (w556389 α)
    have w245098 : (0 : ℤ) ≡ -((P : ℕ) : ℤ) [ZMOD ((P : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.2 (by simp))
    have hu0 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
    have hu1 : Real.log (1 + ((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) ≤ sc.T := by
      have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) = ((P : ℕ) : ℝ) := by
        rw [abs_neg, Nat.abs_cast]; push_cast; rfl
      rw [this]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((P : ℕ) : ℝ) by linarith)
      linarith
    have w399242 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V A (w775997.w395880 α o)) =
        fun o => o.elim (V A (.inl α)) fun β => w136914 (w775997.w730396 P A U w249891 (w775997.w395880 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have w623127 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V (insert α A) (w775997.w395880 α o)) =
        fun o => o.elim (V (insert α A) (.inl α)) fun β => w136914 (w775997.w730396 P A U w249891 (w775997.w395880 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, w144190 A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [w775997.w395880]
    rw [w399242] at hx0
    rw [w623127] at hx1
    have : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit, NeZero (w775997.w343640 w166199 w073512 (w775997.w395880 α (some β))) :=
      fun β => w894379 _
    exact hc w sc g hR P hP {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit () hcard
      (fun o => (fun k : σ ⊕ σ => k.elim
        (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => w775606 g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (w775997.w395880 α o))
      (fun o => (hb _).1) (fun o => (hb _).2.1) (fun o => (hb _).2.2) (g.β * sc.T) lo hi'
      (le_mul_of_one_le_right hβ.le w857782) (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le) hlo w475534 hhi w502249
      (fun m μ => w775997.w268120 g (S α) (hi α) (s α) P (hs0 α) w852036 m μ) hdiff
      (w166199 α) (∀ j : {β // β ≠ α}, ZMod (w166199 j) × ZMod (w073512 j)) (ZMod (w073512 α)) (U α)
      (fun ω j => (U j ω, w249891 j ω)) (w249891 α) w796717 w882960 w015004
      (fun β => w775997.w343640 w166199 w073512 (w775997.w395880 α (some β))) (fun β => w775997.w730396 P A U w249891 (w775997.w395880 α (some β)))
      (fun β => hUc _) hF₀ (fun _ => w063112.w656511 _)
      (fun β => hQb _) w148147 (w908310 α) (hQb (.inl α)).2 0 (-((P : ℕ) : ℤ)) w245098 hu0 hu1
      (V A (.inl α)) (V (insert α A) (.inl α)) w113084 w262874 hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x ∅))
      ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x ∅)) ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x A))
              ((w.A.pl P).v885041 ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end

end w883580
