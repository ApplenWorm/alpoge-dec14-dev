import Mathlib
import P.M33870
import P.M51015

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def w204011 : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  mul_mem' := fun ha hb => w272714 ha hb
  one_mem' := by
    rw [Ideal.one_eq_top]
    exact w067565 m

def w379686 : Con (w204011 K m) where
  r I J := w139705 K M m I.1 J.1
  iseqv := ⟨fun I => w988437 I.1, fun h => w347216 h,
    fun h₁ h₂ => w200502 h₁ h₂⟩
  mul' := fun h h' => w038149 h h'

abbrev w471688 : Type := (w379686 K M m).Quotient

variable {K M m}

def w840589 {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) : w471688 K M m :=
  (w379686 K M m).mk' ⟨I, hI⟩

variable (K M m) in
theorem w619487 : Nat.card (w471688 K M m) = w618426 K M m := by
  unfold w618426
  symm
  apply Nat.card_congr
  exact Quot.congr
    { toFun := fun I => ⟨I.1, I.2⟩
      invFun := fun I => ⟨I.1, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ _ => Iff.rfl)

variable (K M m) in
theorem w590937 : IsCancelMul (w471688 K M m) := by
  have hl : ∀ a b c : w471688 K M m, a * b = a * c → b = c := by
    intro a b c
    induction a using Con.induction_on with
    | H x =>
    induction b using Con.induction_on with
    | H y =>
    induction c using Con.induction_on with
    | H z =>
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    rw [Con.eq]
    have h' : w139705 K M m (y.1 * x.1) (z.1 * x.1) := by
      rw [mul_comm y.1, mul_comm z.1]
      exact h
    exact w530772 x.2.1 h'
  exact
    { mul_left_cancel := fun a b c h => hl a b c h
      mul_right_cancel := fun a b c h => by
        have h' : a * b = a * c := by
          rw [mul_comm a b, mul_comm a c]
          exact h
        exact hl a b c h' }

theorem w827259 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (w513829 : J ≠ ⊥ ∧ IsCoprime J m) :
    w840589 (M := M) hI = w840589 w513829 ↔ w139705 K M m I J := by
  exact (w379686 K M m).eq

theorem w368251 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (w513829 : J ≠ ⊥ ∧ IsCoprime J m) :
    w840589 (M := M) (w272714 hI w513829) = w840589 hI * w840589 w513829 := by
  unfold w840589
  rw [← map_mul]
  rfl

theorem w533712 : w840589 (M := M) (w067565 m) = 1 := by
  unfold w840589
  rw [← map_one ((w379686 K M m).mk')]
  congr 1
  exact Subtype.ext Ideal.one_eq_top.symm

theorem w883925 (x : w471688 K M m) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m), w840589 hI = x := by
  obtain ⟨y, hy⟩ := Con.mk'_surjective x
  exact ⟨y.1, y.2, hy⟩

end v043024

end w507089

end v648205
