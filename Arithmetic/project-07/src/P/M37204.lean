module
public import P.M98568

@[expose] public section
noncomputable section
namespace w357961.w560388.v353820
open w080701
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
  {T : w131897 → A}

theorem w128043 (hT : w369767 T) (K : AddSubgroup A) (x : A) : v780494 (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have : Fintype (A ⧸ K) := Fintype.ofFinite _
  have w405995 := hT.comp (w904530 (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K))
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← w405995.2 (QuotientAddGroup.mk' K x)]
  exact w063112.w262259 fun ω => QuotientAddGroup.eq_iff_sub_mem.symm

omit [Fintype A] in
theorem w232134 (K K' : AddSubgroup A) : (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_right : K ⊓ K' ≤ K'),
    ← AddSubgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ K'), AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_sup_left, mul_right_comm]

theorem w286799 (hT : w369767 T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ) (w441061 : e.ker = f.ker ⊔ f'.ker) :
    w917932 (f ∘ T) (f' ∘ T) (e ∘ T) := by
  refine ⟨hT.1.comp f, hT.1.comp f', hT.1.comp e, fun c z t => ?_⟩
  have w621253 : ∀ {x y}, f x = f y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (w441061 ▸ AddSubgroup.mem_sup_left (f.sub_mem_ker_iff.2 h))
  have w202723 : ∀ {x y}, f' x = f' y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (w441061 ▸ AddSubgroup.mem_sup_right (f'.sub_mem_ker_iff.2 h))
  simp only [Function.comp_apply]
  by_cases hx : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := hx
    have h₁ : v780494 (fun ω => f (T ω) = f x ∧ f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / (f.ker ⊓ f'.ker).index := by
      rw [← w128043 hT _ x]
      refine w063112.w262259 fun ω => ?_
      rw [AddSubgroup.mem_inf, f.sub_mem_ker_iff, f'.sub_mem_ker_iff]
      exact and_congr_right fun h => and_iff_left (w621253 h)
    have h₂ : v780494 (fun ω => e (T ω) = e x) = 1 / (f.ker ⊔ f'.ker).index := by
      rw [← w128043 hT _ x, ← w441061]
      exact w063112.w262259 fun ω => e.sub_mem_ker_iff.symm
    have h₃ : v780494 (fun ω => f (T ω) = f x ∧ e (T ω) = e x) = 1 / f.ker.index := by
      rw [← w128043 hT _ x]
      exact w063112.w262259 fun ω => (and_iff_left_of_imp w621253).trans f.sub_mem_ker_iff.symm
    have h₄ : v780494 (fun ω => f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / f'.ker.index := by
      rw [← w128043 hT _ x]
      exact w063112.w262259 fun ω => (and_iff_left_of_imp w202723).trans f'.sub_mem_ker_iff.symm
    rw [h₁, h₂, h₃, h₄, one_div_mul_one_div, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.cast_mul,
      w232134]
  ·
    rw [w063112.w030168 fun ω h => hx ⟨T ω, h⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! both
    obtain ⟨ω, hc, ht⟩ := not_forall_not.1 fun h => both.1 (w063112.w030168 h)
    obtain ⟨ω', hz, ht'⟩ := not_forall_not.1 fun h => both.2 (w063112.w030168 h)
    obtain ⟨k, hk, k', hk', sum⟩ := AddSubgroup.mem_sup.1 (w441061 ▸ e.sub_mem_ker_iff.2 (ht.trans ht'.symm))
    have hf : f (T ω - k) = f (T ω) := by rw [map_sub, hk, sub_zero]
    have hf' : f' (T ω - k) = f' (T ω') := by
      rw [sub_eq_iff_eq_add.1 sum.symm, add_assoc, add_sub_cancel_left, map_add, hk', zero_add]
    exact hx ⟨T ω - k, hf.trans hc, hf'.trans hz, (w621253 hf).trans ht⟩

end w357961.w560388.v353820
