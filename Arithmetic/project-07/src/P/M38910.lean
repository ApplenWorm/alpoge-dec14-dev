module

public import P.M38574
public import P.M15246
public import P.M09446

@[expose] public section

namespace w387988

open UpperHalfPlane ModularForm

theorem w143660 : w949631 = w695924 := rfl

theorem w954309 {m : ℕ} (hm : 0 < m) :
    w927908 m = w243448.w579006 m := by
  ext x
  rw [w243448.w231995]
  simp only [w927908, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, hm.ne', h2⟩
  · rintro ⟨h1, -, h2⟩
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at h1; omega
    have hd : 0 < x.2.2 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at h1; omega
    have h3 : x.1 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_right x.1 hd
    have h4 : x.2.2 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_left x.2.2 ha
    exact ⟨⟨by omega, by omega, by omega⟩, h1, h2⟩

theorem w224797 {m : ℕ} (hm : 0 < m) {τ : ℍ} {pt : ℕ × ℕ × ℕ → ℍ}
    (w167635 : ∀ x ∈ w927908 m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) :
    ∀ x ∈ w243448.w579006 m, pt x = w243448.w476284 x τ := by
  intro x hx
  apply UpperHalfPlane.ext
  rw [w243448.w038588 hx, w167635 x (by rwa [w954309 hm])]

theorem w985377 : w704753 := by
  intro l hl
  refine ⟨w243448.w249286 l,
    w243448.w219836 hl,
    w243448.w552102 hl,
    w243448.w891301 hl, ?_⟩
  intro τ pt w167635
  rw [w954309 hl.pos, w143660, w243448.w209591]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [w224797 hl.pos w167635 x hx]

theorem w393407 : w851961 := by
  intro m hm hsq
  refine ⟨w243448.w249286 m,
    w243448.w343928 hm hsq, ?_⟩
  intro τ pt w167635
  rw [w954309 hm, w143660, w243448.w209591]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [w224797 hm w167635 x hx]

theorem w484676 : w616097 :=
  fun A hA τ hτ ↦ w243448.w893647 A hA τ hτ

theorem w408443 : w794603 := by
  intro m hm τ hτ hτ2 pt w167635
  rw [w954309 hm]
  calc ∑ x ∈ w243448.w579006 m, w387988.w884590 (pt x)
      = ∑ x ∈ w243448.w579006 m,
          w243448.w884590 (w243448.w476284 x τ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [w224797 hm w167635 x hx]; rfl
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        w243448.w067744 hm hτ hτ2

end w387988
