module
public import P.M31606
public import P.M44890
public import P.M82979

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141

open w883580 w920300.w771498 w920300.v468098.v811615

open Classical

theorem w471559 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (l : ℕ) : w719490 h η β r l = w719490 1 η β r l :=
  w282091 hh η β r l

theorem w378254 (η β : ℝ) (r h₀ : ℕ) (x : Fin (w021946 β r + 1) × Fin (2 ^ h₀)) (k : ℤ) :
    w881689 η β r h₀ x k ≤ r := by
  unfold w881689
  exact (Finset.card_filter_le _ _).trans (Finset.card_range r).le

theorem w516824 (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : w949598 Φ β r h₀) (k : ℤ) :
    w634396 η β r h₀ α k ≤ r :=
  w378254 η β r h₀ α.2.1 k

theorem w692482 {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (φ : Φ)
    (i : Fin (r + 1))
    (x : w857495 β r h₀) :
    w079898 h₀ (w934859 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      w323308 r (w634396 η β r h₀) (w508161 φ i x) :=
  w328583 hh (by linarith) φ i x

theorem w925081 {η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) :
    w875043 η (w634396 η β r h₀ (Φ := Φ)) := by
  intro ℓ k w713276
  obtain ⟨h1, h2⟩ := w666582 hβ' (w582639 w713276)
  exact ⟨w084705 hη (by norm_num at h1; linarith), by norm_num at h2 ⊢; linarith⟩

theorem w378508 {η : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (w018422 : η ≤ 1 / 10 ^ 4) (hr : 1 ≤ r) :
    w876736 (1 / 500) r η (w634396 η (1 / 20) r h₀ (Φ := Φ)) := by
  refine ⟨fun ℓ k w578897 w053627 => ?_, fun ℓ k w713276 => w666582 (by norm_num) (w582639 w713276)⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : ((ℓ.2.1.1 : ℕ) : ℝ) ≤ 3 * r := by
    have := ℓ.2.2.1
    have hR : ((w021946 (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [w482795]; push_cast; ring
    linarith
  have hlv : ((ℓ.2.1.2 : ℕ) : ℝ) + 1 ≤ 2 ^ h₀ / 1400 := by
    have := ℓ.2.2.2
    linarith
  have hsub : Finset.range ⌈(r : ℝ) / 500⌉₊ ⊆ (Finset.range r).filter fun ν =>
      ((ℓ.2.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * w719490 1 η (1 / 20) r (ℓ.2.1.1 : ℕ) ν k := by
    intro ν hν
    have w935400 : (ν : ℝ) < r / 500 := Nat.lt_ceil.mp (Finset.mem_range.mp hν)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have : (ν : ℝ) < r := by linarith
               exact_mod_cast this, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    have hP := w161039 hη hr hl w935400 w578897 w053627
    have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
    nlinarith
  show (1 / 500) * (r : ℝ) ≤ (w881689 η (1 / 20) r h₀ ℓ.2.1 k : ℝ)
  unfold w881689
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  have := Nat.le_ceil ((r : ℝ) / 500)
  linarith

theorem w090261 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : w386538 Φ β r) :
    (w934859 (Φ := Φ) (β := β) (r := r) h η x).v364617 r k₀ (w517947 η) := by
  have hl : (x.2 : ℕ) ≤ w021946 β r := Nat.lt_succ_iff.mp x.2.isLt
  have w960517 : β ≤ 4 := by linarith
  unfold w189047.v364617 w934859
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · exact w357729 hh η β r hl k (by omega)
  · exact w939170 hh η w960517 r hl _ k
  · exact w435895 hh η w960517 r _ (by omega) k
  · obtain ⟨h1, h2⟩ := w666582 hβ' ((w167371 hh η β k).1 (w736612 w713276))
    exact ⟨hk₀.trans (w084705 hη (by norm_num at h1; linarith)),
      w404293 hη (by norm_num at h2 ⊢; linarith)⟩

theorem w503337 {η : ℝ} {r h₀ : ℕ} {Φ : Type} {k₀ : ℤ} (hη : 0 < η) (w018422 : η ≤ 1 / 10 ^ 4)
    (hk₀ : k₀ ≤ 0) (α : w949598 Φ (1 / 20) r h₀ × Fin (r + 1)) :
    (w323308 r (w634396 η (1 / 20) r h₀) α).v364617 r k₀ (w517947 η) := by
  obtain ⟨ℓ, s⟩ := α
  have hf := fun k => w516824 η (1 / 20) r h₀ ℓ k
  have hs := s.isLt
  unfold w189047.v364617 w323308 w189047.w225257 w928885
  dsimp only
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · split_ifs <;> simp
  · have := hf k
    split_ifs with h'
    · exfalso; omega
    · rfl
  · split_ifs at w713276 with hj
    · have hne' : w634396 η (1 / 20) r h₀ ℓ k ≠ 0 := by omega
      obtain ⟨h1, h2⟩ := w925081 hη (by norm_num) (by    norm_num) ℓ k hne'
      exact ⟨hk₀.trans h1, w404293 hη (by norm_num       at h2 ⊢; linarith)⟩
    · exact absurd rfl w713276

theorem w237913 (Φ : Type) [Fintype Φ] (β : ℝ) (r h₀ : ℕ) :
    Fintype.card (w949598 Φ β r h₀) ≤ Fintype.card Φ * ((w021946 β r + 1) * 2 ^ h₀) := by
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_left
  have := Fintype.card_le_of_injective (fun x : w857495 β r h₀ => x.1) (fun a b h => Subtype.ext h)
  simpa [Fintype.card_prod, Fintype.card_fin] using this


theorem w449846 {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    ((w021946 (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ ≤ 640000 * Fintype.card (w857495 (1 / 20) r h₀) := by
  have hR := w482795 r
  have w255358 : ((2 ^ h₀ / 1400 : ℕ) : ℝ) * 1400 ≤ (2 : ℝ) ^ h₀ := by
    exact_mod_cast Nat.div_mul_le_self (2 ^ h₀) 1400
  let f : Fin (3 * r + 1) × Fin (2 ^ h₀ / 1400) → w857495 (1 / 20) r h₀ := fun y =>
    ⟨(⟨y.1, by have := y.1.isLt; rw [hR]; omega⟩,
      ⟨y.2, lt_of_lt_of_le y.2.isLt (Nat.div_le_self _ _)⟩), by
      constructor
      · show ((y.1 : ℕ) : ℝ) ≤ 1 / 20 * ((w021946 (1 / 20) r : ℕ) : ℝ) / 20
        rw [hR]; push_cast
        have : ((y.1 : ℕ) : ℝ) ≤ 3 * r := by exact_mod_cast Nat.lt_succ_iff.mp y.1.isLt
        linarith
      · show ((y.2 : ℕ) : ℝ) + 1 ≤ 1 / 20 * 2 ^ h₀ / 70
        have : ((y.2 : ℕ) : ℝ) + 1 ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast y.2.isLt
        linarith⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun z : w857495 (1 / 20) r h₀ => (z.1.1 : ℕ)) hab
    have h2 := congrArg (fun z : w857495 (1 / 20) r h₀ => (z.1.2 : ℕ)) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hc' : ((3 * r + 1 : ℕ) : ℝ) * ((2 ^ h₀ / 1400 : ℕ) : ℝ) ≤ Fintype.card (w857495 (1 / 20) r h₀) := by
    exact_mod_cast hc
  have w245098 : 2 ^ h₀ ≤ 1400 * (2 ^ h₀ / 1400) + 1399 := by
    have := Nat.div_add_mod (2 ^ h₀) 1400
    have := Nat.mod_lt (2 ^ h₀) (show 0 < 1400 by norm_num)
    omega
  have w550616 : (2 : ℝ) ^ h₀ ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 := by exact_mod_cast w245098
  rw [hR]
  push_cast at hc' ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hh),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 - 2 ^ h₀)]

theorem w124059 {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) : Nonempty (w857495 (1 / 20) r h₀) := by
  have h := w449846 (r := r) hh
  have h0 : (0 : ℝ) < ((w021946 (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ := by positivity
  have : (0 : ℝ) < Fintype.card (w857495 (1 / 20) r h₀) := by linarith
  exact Fintype.card_pos_iff.mp (by exact_mod_cast this)

end w920300.v468098.w784141
