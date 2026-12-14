import P.M61470
import P.M06717
set_option autoImplicit false

noncomputable section
namespace w258468.w699707.C
open Polynomial WithZero w803620 w258468.C Set

theorem w993186 (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (w840570 : w803620.w931621) (w988774 : w258468.C.w605964) (w342257 : w258468.W.w560818) : w258468.C.w867926 := by
  classical
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E w001209 g w864189 μ
  have rr := fun m => ((w988774 k K w001209.fg σ z D w001209).1 μ m).1
  have sp : ∀ (W : Valuation M ℤᵐ⁰) (γ : ℤᵐ⁰) c, (∀ s, W (algebraMap k M s) ≤ 1) → (∀ a ≤ c, ∀ h ∈ w608293 D μ a, W (algebraMap K M h * y ^ a) ≤ γ) →
      ∀ f ∈ v844034 D μ y c, W f ≤ γ := fun W γ c o h f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, l, s, n, rfl⟩ := m; exact h a l s n
    | zero => simp
    | add f f' _ _ a b => exact W.map_add_le a b
    | smul s f _ a => rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (o s)).trans a
  obtain ⟨I, w674330, w399631, w514551⟩ := v467638 g w001209 w864189
  have w761905 : I y = exp 1 := by simpa using w514551 1 one_ne_zero 1
  have q := I.isEquiv_valuation_valuationSubring
  have w912599 : ∀ f (c : ℕ), I.valuationSubring.valuation f ≤ I.valuationSubring.valuation y ^ c ↔ I f ≤ exp (c : ℤ) := fun f c => by
    rw [← map_pow, ← q, map_pow, w761905, ← exp_nsmul, nsmul_one]
  have w532452 : I y⁻¹ = exp (-1) := by rw [map_inv₀, w761905, exp_neg]
  refine ⟨{O | w380270 E (y ^ 2)⁻¹ O ∧ ∀ c, ∀ f ∈ v844034 D μ y c, f ∈ O}, I.valuationSubring, forall_mem_insert.2 ⟨w674330, fun O h => h.1⟩,
    ⟨inv_ne_zero (w253539 w001209 w864189), q.lt_one_iff_lt_one.1 (by rw [w532452, ← exp_zero, exp_lt_exp]; omega), fun a l => (q _ _).1 ((w891295 (q.lt_one_iff_lt_one.2 l)).trans w532452.ge)⟩,
    fun c f => ⟨fun m => ⟨fun O h => h.2 c f m, (w912599 f c).2 (sp I _ c w674330.1.2 (fun a l s _ => ?_) f m)⟩, fun ⟨h, l⟩ => ?_⟩⟩
  · by_cases n : s = 0
    · simp [n]
    · rw [w514551 s n, exp_le_exp]
      exact_mod_cast l
  obtain ⟨p, rfl⟩ := fin g w001209 w864189 (f := f) fun O a b => h O ⟨a, fun c f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, -, s, -, rfl⟩ := m; exact aeval_monomial (R := K) y ▸ b (monomial a s)
    | zero => exact zero_mem O
    | add f f' _ _ a b => exact add_mem a b
    | smul s f _ e => rw [Algebra.smul_def]; exact mul_mem (a.1.2 s) e⟩
  have w269440 : ∀ P (u : σ → K) i, w220459 k P u i → w369767 P (u i) → ∀ a π, w369767 P π → w588642 D P a (p.coeff a * π ^ (a - a ⌈/⌉ μ P)) 1 := fun P u i d n a π r => by
    obtain ⟨W, w247127, w187560, w850106⟩ := v439092 g w001209 w864189 w676138 w102785 d n (μ P)
    have w726233 := (w102785 k K w001209.fg σ P u i d).1
    have t : ∀ s a π, w369767 P π → (w588642 D P a (s * π ^ (a - a ⌈/⌉ μ P)) 1 ↔ W (algebraMap K M s * y ^ a) ≤ 1) := fun s a π r => by
      rw [(w840570 k K w001209.fg σ z D w001209 P w726233).2.1 u i _ _ _ d n, one_mul, ← map_pow, w850106 s a π r]
    exact (t _ a π r).2 ((w187560 p a).trans (h _ ⟨w247127, fun c => sp W 1 c w247127.1.2 fun a _ s m => (t s a _ n).1 ((rr a s).1 m P w726233 _ n)⟩))
  rw [v751435]
  refine sum_mem fun a m => Submodule.subset_span ⟨a, ?_, _, (rr a _).2 fun P d π r => ?_, rfl⟩
  · have := (w399631 p a).trans ((w912599 _ c).1 l)
    rw [w514551 _ (mem_support_iff.1 m), exp_le_exp] at this
    exact_mod_cast this
  rcases w824676 k K w001209.fg σ z D w001209 P d with e | ⟨u, i, e, n⟩
  swap
  · exact w269440 P u i e n a π r
  cases a with
  | succ a => simpa [add_comm] using (e (p.coeff (a + 1) * π ^ (a + 1 - (a + 1) ⌈/⌉ μ P))).mul ((e 1).pow a)
  | zero =>
    rw [w622566, Nat.zero_sub, pow_zero, mul_one, P.valuation_le_one_iff]
    have ex : ∀ j, ∃ w ∈ P, w = z j ∨ w⁻¹ = z j := fun j => (P.mem_or_inv_mem (z j)).elim (fun a => ⟨_, a, .inl rfl⟩) fun a => ⟨_, a, .inr (inv_inv _)⟩
    choose w w247127 w187560 using ex
    have le : IntermediateField.adjoin k (range z) ≤ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => by
      have : w j ∈ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.subset_adjoin k _ (by simp)
      exact (w187560 j).elim (· ▸ this) (· ▸ inv_mem this))
    have := w001209.fin
    refine w342257 k K w001209.fg σ z D w001209 (Finset.univ.image w) ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k (range z)) x).ringHom_of_comp_eq
      (IntermediateField.inclusion le).toRingHom (RingHom.id K) (IntermediateField.inclusion le).injective rfl⟩ _ (fun O ⟨_, u, i, t, _⟩ => ?_) P d.2 (by simpa using w247127)
    obtain ⟨-, -, ⟨ϖ, s⟩, b, -⟩ := w102785 k K w001209.fg σ O u i t
    have := w269440 O _ i (b ϖ s) (by rwa [Function.update_self]) 0 ϖ s
    rwa [w622566, Nat.zero_sub, pow_zero, mul_one, O.valuation_le_one_iff] at this
end w258468.w699707.C
