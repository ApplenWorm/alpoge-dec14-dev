import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431
import P.M15558
import P.M21923

namespace v648205.w538264.w107924

open NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w632105 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : ℕ)
    (hk : ∀ p ∈ S, w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (w223195 K n ⊔ w728110 K S k).index ≠ 0 := by
  classical
  set H : Subgroup Kˣ := ⨅ p ∈ S, (w223195 K n ⊔ w507089.w836705.w186004 K p k) with hH
  have h1 : ∀ T : Finset (Ideal (𝓞 K)), T ⊆ S →
      (⨅ p ∈ T, (w223195 K n ⊔ w507089.w836705.w186004 K p k)).index ≠ 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T w404379 ih =>
      intro hT
      rw [Finset.iInf_insert]
      have ha : a ∈ S := hT (Finset.mem_insert_self a T)
      exact Subgroup.index_inf_ne_zero
        (w647300 hn hζ a (hS a ha) k (hk a ha)).1
        (ih (fun q hq => hT (Finset.mem_insert_of_mem hq)))
  have h2 : H ≤ w223195 K n ⊔ w728110 K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, ∃ w : Kˣ, ∃ z : Kˣ, z ∈ w507089.w836705.w186004 K p k ∧ w ^ n * z = x := by
      intro p hp
      have hxp : x ∈ w223195 K n ⊔ w507089.w836705.w186004 K p k := by
        rw [hH] at hx
        exact (Subgroup.mem_iInf.mp hx p |> Subgroup.mem_iInf.mp) hp
      obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hxp
      obtain ⟨w, rfl⟩ := hy
      exact ⟨w, z, hz, hyz⟩
    choose w z hz hwz using hx'
    let a : Ideal (𝓞 K) → Kˣ := fun p => if h : p ∈ S then w p h else 1
    obtain ⟨b, hb, -⟩ := w507089.w836705.w435568 S hS (fun _ => k) a (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ w728110 K S k := by
      unfold w728110
      refine Subgroup.mem_iInf.mpr (fun p => Subgroup.mem_iInf.mpr (fun hp => ?_))
      have w539633 : b * (w p hp)⁻¹ ∈ w507089.w836705.w186004 K p k := by
        have := hb p hp
        simpa [a, hp] using this
      have w462571 := Subgroup.pow_mem _ w539633 n
      have heq : x * (b ^ n)⁻¹ = z p hp * ((b * (w p hp)⁻¹) ^ n)⁻¹ := by
        rw [← hwz p hp, mul_pow, inv_pow, mul_inv, inv_inv]
        simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
      rw [heq]
      exact Subgroup.mul_mem _ (hz p hp) (Subgroup.inv_mem _ w462571)
    have w872332 : b ^ n ∈ w223195 K n := ⟨b, rfl⟩
    have : x = b ^ n * (x * (b ^ n)⁻¹) := by simp
    rw [this]
    exact Subgroup.mul_mem_sup w872332 hc
  intro h0
  exact h1 S subset_rfl (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le h2))

end

end v648205.w538264.w107924
