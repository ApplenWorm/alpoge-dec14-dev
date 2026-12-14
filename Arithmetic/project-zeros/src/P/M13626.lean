import Mathlib
import P.M33870
import P.M96595
import P.M28548
import P.M27635
import P.M01647
import P.M82665

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem w851264 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}
    (hpos : 0 < w618426 K L m) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥ ∧ IsCoprime q m) {k : ℕ}
    (hk : w618426 K L m ∣ k) : w139705 K L m (q ^ k) ⊤ := by
  have hfin : Finite (v043024.w471688 K L m) :=
    Nat.finite_of_card_ne_zero (by rw [v043024.w619487]; omega)
  have := v043024.w590937 K L m
  let s : v043024.w204011 K m := ⟨q, hq⟩
  have hfo : ∀ y : v043024.w471688 K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => y ^ n)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ i)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq.symm
    · refine ⟨i - j, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ j)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq
  have w807791 : Nat.card (v043024.w471688 K L m)ˣ = w618426 K L m := by
    rw [← v043024.w619487 K L m]
    exact Nat.card_congr (Equiv.ofBijective (fun u => (u : v043024.w471688 K L m))
      ⟨fun u v h => Units.ext h, fun y => ⟨(hfo y).unit, rfl⟩⟩)
  have hx1 : ((v043024.w379686 K L m).mk' s) ^ k = 1 := by
    obtain ⟨c, rfl⟩ := hk
    have hu : (hfo ((v043024.w379686 K L m).mk' s)).unit ^ w618426 K L m = 1 := by
      rw [← w807791]
      exact pow_card_eq_one'
    have h2 : ((v043024.w379686 K L m).mk' s) ^ w618426 K L m = 1 := by
      have := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_one] at this
      exact this
    rw [pow_mul, h2, one_pow]
  have h3 : (v043024.w379686 K L m).mk' (s ^ k) = (v043024.w379686 K L m).mk' 1 := by
    rw [map_pow, map_one]
    exact hx1
  have h4 : w139705 K L m (s ^ k).1 (1 : v043024.w204011 K m).1 :=
    (Con.eq (v043024.w379686 K L m)).mp h3
  rwa [SubmonoidClass.coe_pow, OneMemClass.coe_one, Ideal.one_eq_top] at h4

theorem w031501 (hH : w632576) (h₁ : w603684)
    (h₂ : w854414) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ w988379 K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
        (w484103 K L ψ I = 1 ↔ w139705 K L m I ⊤) := by
  classical
  have hc : IsCyclic Gal(L/K) := w154471 ψ hψ
  obtain ⟨m₀, hm₀, hsupp, hle⟩ := h₁ K L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm w172518
  have hidx : w618426 K L m = Module.finrank K L :=
    le_antisymm (h₂ K L m hm) (hle m hm w172518)
  have w919261 : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K L p → m ≤ p :=
    fun p hp hr => w172518.trans ((hsupp p hp).2 hr)
  have hsurj := w059555 h₁ hc m hm
  refine w150928 ψ hψ hm w919261 hidx hsurj ?_
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hcard : Nat.card Gal(L/K) = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank (F := K) (E := L)
  have w730512 : orderOf g = Module.finrank K L := by
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨q₀, hq₀, w017249, -, u, hu, hfq⟩ := w579633 hab g hm
  have hgen : orderOf (v254319 K L q₀) = Module.finrank K L := by
    rw [hfq, hu.symm.orderOf_pow, w730512]
  have w713276 : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)
  have htop : ∀ x : Gal(L/K), ∃ a : ℕ, v254319 K L q₀ ^ a = x := by
    have hz : Subgroup.zpowers (v254319 K L q₀) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hgen, hcard])
    intro x
    have hx : x ∈ Subgroup.zpowers (v254319 K L q₀) := by
      rw [hz]
      exact Subgroup.mem_top x
    obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr hx
    exact ⟨a, ha⟩
  have w424931 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      ∃ k : ℕ, w139705 K L m I (q₀ ^ k) ∧
        w484103 K L ψ I = ((ψ (v254319 K L q₀) : ℂˣ) : ℂ) ^ k := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exact (h Ideal.zero_eq_bot).elim
    · intro x hx _ _
      rw [Ideal.isUnit_iff] at hx
      subst hx
      refine ⟨0, ?_, ?_⟩
      · rw [pow_zero, Ideal.one_eq_top]
        exact v043024.w988437 _
      · rw [w985646, pow_zero]
    · intro a p ha hp ih _ hcop
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have ha0 : a ≠ ⊥ := ha
      obtain ⟨w527694, ham⟩ := IsCoprime.mul_left_iff.mp hcop
      obtain ⟨k, w578897, w053627⟩ := ih ha0 ham
      have w271331 : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
      obtain ⟨b, hb⟩ := htop (v254319 K L p)
      refine ⟨b + k, ?_, ?_⟩
      · rw [pow_add]
        exact v043024.w038149 (w494428 hH h₁ h₂ ψ hψ m hm w919261 hidx
          w271331 hq₀ w527694 w017249 hgen b hb.symm) w578897
      · rw [w782079 ψ hp0 ha0, w737408 ψ w271331 hp0, w053627, ← hb, map_pow,
          Units.val_pow_eq_pow_val, pow_add]
  intro I hI hIm h1
  obtain ⟨k, w578897, w053627⟩ := w424931 I hI hIm
  have hdvd : Module.finrank K L ∣ k := by
    rw [← hgen, ← orderOf_injective ψ hψ (v254319 K L q₀)]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← w053627, h1, Units.val_one]
  have hpos : 0 < w618426 K L m := by
    rw [hidx]
    exact Module.finrank_pos
  exact v043024.w200502 w578897 (w851264 hpos ⟨w713276 q₀ hq₀, w017249⟩ (hidx ▸ hdvd))

end

end w507089

end v648205
