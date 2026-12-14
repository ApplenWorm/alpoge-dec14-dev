import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M98769
import P.M98714
import P.M23252
import P.M20016
import P.M38205
import P.M94297

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField NumberField.InfinitePlace w413431

private lemma w758080 {X : Type*} (π : Equiv.Perm X) (k : ℕ) (f : X → ℤ) :
    (w177461 π ^ k) f = f ∘ ⇑(π ^ k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    show (w177461 π ^ k) (w177461 π f) = _
    rw [ih]
    funext x
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]
    rfl

private lemma w044850 {X ι : Type*} (π : Equiv.Perm X) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (k : ℕ) (x : X) : c ((π ^ k) x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]

private lemma w367612 {A B : Type*} [AddCommGroup A] [AddCommGroup B] (σA : AddMonoid.End A)
    (w843171 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = w843171 (e a)) :
    (w878995 w843171 n → w878995 σA n) ∧ w020314 σA n = w020314 w843171 n := by
  obtain ⟨⟨w465394⟩, ⟨w926895⟩⟩ := v648205.w507089.w413431.w130122 σA w843171 n e he
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1
    have := h.2
    exact ⟨Finite.of_equiv _ w465394.toEquiv.symm, Finite.of_equiv _ w926895.toEquiv.symm⟩
  · unfold w020314
    rw [Nat.card_congr w465394.toEquiv, Nat.card_congr w926895.toEquiv]

private lemma w477625 (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    w878995 (w547387 (1 : AddMonoid.End ℤ) d) n ∧
      w020314 (w547387 (1 : AddMonoid.End ℤ) d) n = (n : ℚ) / d := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, ⟨w465394⟩, ⟨w926895⟩⟩ :=
    v648205.w507089.w413431.w792257 (1 : AddMonoid.End ℤ) d e hd (one_pow e)
  obtain ⟨⟨w085608, f1⟩, hq⟩ := v648205.w507089.w413431.w710513 e he
  refine ⟨⟨Finite.of_equiv _ w465394.toEquiv.symm, Finite.of_equiv _ w926895.toEquiv.symm⟩, ?_⟩
  unfold w020314
  rw [Nat.card_congr w465394.toEquiv, Nat.card_congr w926895.toEquiv]
  rw [show ((Nat.card (v019152 (1 : AddMonoid.End ℤ) e) : ℚ) / Nat.card (w881043 (1 : AddMonoid.End ℤ) e))
    = w020314 (1 : AddMonoid.End ℤ) e from rfl, hq]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

theorem w668869 {X ι : Type*} [Finite X] [Fintype ι] (π : Equiv.Perm X) (n : ℕ)
    (hn : 0 < n) (hπ : π ^ n = 1) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (hsurj : Function.Surjective c) (w208364 : ∀ x y, c x = c y → ∃ i : ℕ, (π ^ i) x = y) :
    w177461 π ^ n = 1 ∧ w878995 (w177461 π) n ∧
      w020314 (w177461 π) n = ∏ i : ι, ((n : ℚ) / Nat.card {x // c x = i}) := by
  have w462571 : w177461 π ^ n = 1 := by
    ext f x
    rw [w758080, hπ]
    rfl
  refine ⟨w462571, ?_⟩
  set x₀ : ι → X := Function.surjInv hsurj with w733347
  have hx₀ : ∀ i, c (x₀ i) = i := Function.surjInv_eq hsurj
  set p : ι → ℕ := fun i => Function.minimalPeriod (⇑π) (x₀ i) with w218842
  have hper : ∀ i, Function.IsPeriodicPt (⇑π) n (x₀ i) := by
    intro i
    show (⇑π)^[n] (x₀ i) = x₀ i
    rw [Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hp_pos : ∀ i, 0 < p i := fun i => (hper i).minimalPeriod_pos hn
  have w390196 : ∀ i, p i ∣ n := fun i => (hper i).minimalPeriod_dvd
  have w842629 : ∀ i, (π ^ p i) (x₀ i) = x₀ i := fun i => Function.iterate_minimalPeriod
  have w245098 : ∀ i k, (π ^ (k % p i)) (x₀ i) = (π ^ k) (x₀ i) := fun i k =>
    Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ i (j j' : ℕ), j < p i → j' < p i → (π ^ j) (x₀ i) = (π ^ j') (x₀ i) → j = j' :=
    fun i j j' hj hj' h => Function.iterate_injOn_Iio_minimalPeriod hj hj' h
  have w423081 : ∀ i, Nat.card {x // c x = i} = p i := by
    intro i
    let g : Fin (p i) → {x // c x = i} := fun j =>
      ⟨(π ^ (j : ℕ)) (x₀ i), by rw [w044850 π c hc, hx₀]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j j' h
        exact Fin.ext (hinj i j j' j.2 j'.2 (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := w208364 (x₀ i) x (by rw [hx₀, hx])
        refine ⟨⟨k % p i, Nat.mod_lt _ (hp_pos i)⟩, ?_⟩
        apply Subtype.ext
        show (π ^ (k % p i)) (x₀ i) = x
        rw [w245098, hk]
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ : (Σ i, Fin (p i)) → X := fun s => (π ^ (s.2 : ℕ)) (x₀ s.1)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hii : i = i' := by
        have := congrArg c h
        simp only [ψ, w044850 π c hc, hx₀] at this
        exact this
      subst hii
      have := Fin.ext (hinj i j j' j.2 j'.2 h)
      subst this
      rfl
    · intro x
      obtain ⟨k, hk⟩ := w208364 (x₀ (c x)) x (by rw [hx₀])
      exact ⟨⟨c x, ⟨k % p (c x), Nat.mod_lt _ (hp_pos _)⟩⟩, by
        show (π ^ (k % p (c x))) (x₀ (c x)) = x
        rw [w245098, hk]⟩
  let Ψ := Equiv.ofBijective ψ hψ
  let E : (X → ℤ) ≃+ (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i j => f (ψ ⟨i, j⟩)
      invFun := fun g x => g (Ψ.symm x).1 (Ψ.symm x).2
      left_inv := fun f => by
        funext x
        show f (Ψ (Ψ.symm x)) = f x
        rw [Ψ.apply_symm_apply]
      right_inv := fun g => by
        funext i j
        show g (Ψ.symm (Ψ ⟨i, j⟩)).1 (Ψ.symm (Ψ ⟨i, j⟩)).2 = g i j
        rw [Ψ.symm_apply_apply]
      map_add' := fun f g => rfl }
  let τ : AddMonoid.End (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i => w547387 (1 : AddMonoid.End ℤ) (p i) (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hE : ∀ f, E (w177461 π f) = τ (E f) := by
    intro f
    funext i j
    show f (π ((π ^ (j : ℕ)) (x₀ i))) =
      w547387 (1 : AddMonoid.End ℤ) (p i) (fun j => f ((π ^ (j : ℕ)) (x₀ i))) j
    show _ = if h : (j : ℕ) + 1 < p i then f ((π ^ ((j : ℕ) + 1)) (x₀ i))
      else (1 : AddMonoid.End ℤ) (f ((π ^ (0 : ℕ)) (x₀ i)))
    split_ifs with h
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hj : (j : ℕ) + 1 = p i := by have := j.2; omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hj, w842629]
      rfl
  obtain ⟨w768589, hτ⟩ := w503660 (fun i => w547387 (1 : AddMonoid.End ℤ) (p i)) τ
    (fun f i => rfl) n (fun i => (w477625 (p i) n (hp_pos i) hn (w390196 i)).1)
  obtain ⟨w266882, heq⟩ := w367612 (w177461 π) τ n E hE
  refine ⟨w266882 w768589, ?_⟩
  rw [heq, hτ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(w477625 (p i) n (hp_pos i) hn (w390196 i)).2, w423081]

theorem w657929 {X : Type*} [Fintype X] (π : Equiv.Perm X) :
    ∀ f ∈ w258399 X, w177461 π f ∈ w258399 X := by
  intro f hf
  rw [w258399, AddMonoidHom.mem_ker] at hf ⊢
  simp only [AddMonoidHom.mk'_apply] at hf ⊢
  show ∑ x, f (π x) = 0
  rw [Equiv.sum_comp π f]
  exact hf

end v502187

end w836705

end w507089

end v648205
