import Mathlib
import P.M33870
import P.M27301
import P.M29640

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private theorem w668110 {I J : Ideal (𝓞 K)} (h : I = J) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (w513829 : J ≠ ⊥ ∧ IsCoprime J m) : w840589 (M := M) hI = w840589 w513829 := by
  subst h; rfl

private theorem w048023 (v : {v : InfinitePlace K // v.IsReal}) {a : 𝓞 K} (ha : a ≠ 0) :
    embedding_of_isReal v.2 (a : K) ≠ 0 := by
  rw [map_ne_zero]
  exact_mod_cast ha

private theorem w557509 (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by
  push_cast; ring

private theorem w708741 {a b : 𝓞 K} (h1 : a - 1 ∈ m) (w860464 : b - 1 ∈ m) :
    a * b - 1 ∈ m := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]; exact m.add_mem (m.mul_mem_right b h1) w860464

private theorem w330702 {a b : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) (hb : b ≠ 0)
    (w860464 : b - 1 ∈ m)
    (hs : ∀ v ∈ w685162 K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K))) :
    w840589 (M := M) (w901511 ha h1) = w840589 (w901511 hb w860464) := by
  rw [w827259]
  have w889257 : (1 : Ideal (𝓞 M)) ≠ ⊥ := by rw [Ideal.one_eq_top]; exact top_ne_bot
  refine ⟨b * b, a * b, 1, 1, ⟨mul_ne_zero hb hb, w708741 w860464 w860464, ?_⟩,
    ⟨mul_ne_zero ha hb, w708741 h1 w860464, ?_⟩, w889257, w889257,
    isCoprime_one_left, isCoprime_one_left, ?_⟩
  · intro v _
    rw [w557509, map_mul]
    exact mul_self_pos.mpr (w048023 v hb)
  · intro v w573381
    rw [w557509, map_mul]
    rcases lt_or_gt_of_ne (w048023 v ha) with hneg | hpos
    · have w872332 : embedding_of_isReal v.2 (b : K) < 0 := by
        rcases lt_or_gt_of_ne (w048023 v hb) with h | h
        · exact h
        · exact absurd ((hs v w573381).mpr h) (not_lt.mpr hneg.le)
      exact mul_pos_of_neg_of_neg hneg w872332
    · exact mul_pos hpos ((hs v w573381).mp hpos)
  · rw [map_one, mul_one, mul_one, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, show b * b * a = a * b * b by ring]

private noncomputable def w743629 (a : 𝓞 K) : {v // v ∈ w685162 K M} → ℤˣ :=
  fun v => if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1

private theorem w755202 : w743629 (M := M) (1 : 𝓞 K) = 1 := by
  funext v
  simp [w743629]

private theorem w051448 {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    w743629 (M := M) (a * b) = w743629 (M := M) a * w743629 (M := M) b := by
  funext v
  simp only [w743629, Pi.mul_apply, w557509, map_mul]
  rcases lt_or_gt_of_ne (w048023 v.1 ha) with h | h <;>
  rcases lt_or_gt_of_ne (w048023 v.1 hb) with h' | h'
  · rw [if_pos (mul_pos_of_neg_of_neg h h'), if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h h').le), if_neg (not_lt.mpr h.le), if_pos h']
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h h').le), if_pos h, if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_pos (mul_pos h h'), if_pos h, if_pos h']
    simp

private theorem w653003 {a b : 𝓞 K} (h : w743629 (M := M) a = w743629 (M := M) b) :
    ∀ v ∈ w685162 K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K)) := by
  intro v w573381
  have e := congrFun h ⟨v, w573381⟩
  simp only [w743629] at e
  by_cases ha : 0 < embedding_of_isReal v.2 (a : K) <;>
    by_cases hb : 0 < embedding_of_isReal v.2 (b : K)
  · exact iff_of_true ha hb
  · rw [if_pos ha, if_neg hb] at e
    exact absurd e (by decide)
  · rw [if_neg ha, if_pos hb] at e
    exact absurd e (by decide)
  · exact iff_of_false ha hb

private def w660961 : Subgroup ({v // v ∈ w685162 K M} → ℤˣ) where
  carrier := {u | ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ w743629 (M := M) a = u}
  one_mem' := ⟨1, one_ne_zero, by simp, w755202⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, h1, rfl⟩ ⟨b, hb, w860464, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, w708741 h1 w860464, w051448 ha hb⟩
  inv_mem' := by
    rintro _ ⟨a, ha, h1, rfl⟩
    refine ⟨a, ha, h1, ?_⟩
    funext v
    simp [Int.units_inv_eq_self]

private theorem w688412 {u : {v // v ∈ w685162 K M} → ℤˣ} :
    u ∈ w660961 (M := M) (m := m) ↔ ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ w743629 (M := M) a = u := Iff.rfl

private noncomputable def w294596 (χ : w471688 K M m →* ℂˣ) (x : w660961 (M := M) (m := m)) : ℂˣ :=
  χ (w840589 (w901511 (w688412.mp x.2).choose_spec.1 (w688412.mp x.2).choose_spec.2.1))

private theorem w377094 (χ : w471688 K M m →* ℂˣ) (x : w660961 (M := M) (m := m)) {a : 𝓞 K} (ha : a ≠ 0)
    (h1 : a - 1 ∈ m) (hs : w743629 (M := M) a = x) : w294596 χ x = χ (w840589 (w901511 ha h1)) := by
  unfold w294596
  congr 1
  exact w330702 (w688412.mp x.2).choose_spec.1 (w688412.mp x.2).choose_spec.2.1 ha h1
    (w653003 ((w688412.mp x.2).choose_spec.2.2.trans hs.symm))

private noncomputable def w424846 (χ : w471688 K M m →* ℂˣ) : w660961 (M := M) (m := m) →* ℂˣ where
  toFun := w294596 χ
  map_one' := by
    rw [w377094 χ 1 one_ne_zero (by simp) w755202,
      w668110 Ideal.span_singleton_one _ (w067565 m), w533712, map_one]
  map_mul' x y := by
    obtain ⟨a, ha, h1, hx⟩ := w688412.mp x.2
    obtain ⟨b, hb, w860464, hy⟩ := w688412.mp y.2
    rw [w377094 χ x ha h1 hx, w377094 χ y hb w860464 hy,
      w377094 χ (x * y) (mul_ne_zero ha hb) (w708741 h1 w860464)
        (by rw [w051448 ha hb, hx, hy]; rfl),
      w668110 (Ideal.span_singleton_mul_span_singleton a b).symm _
        (w272714 (w901511 ha h1) (w901511 hb w860464)), w368251, map_mul]

private theorem w561808 (χ : w471688 K M m →* ℂˣ) (x : w660961 (M := M) (m := m)) : w424846 χ x = w294596 χ x := rfl

theorem w272782 (χ : w471688 K M m →* ℂˣ) :
    ∃ A : Finset {v : InfinitePlace K // v.IsReal}, ∀ (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m),
      (χ (w840589 (M := M) (w901511 ha h1)) : ℂ) =
        ∏ v ∈ A, w527396 (embedding_of_isReal v.2 (a : K)) := by
  obtain ⟨A₀, hA₀⟩ := w942792 (w660961 (M := M) (m := m)) (w424846 χ)
  refine ⟨A₀.map (Function.Embedding.subtype _), fun a ha h1 => ?_⟩
  have hx : w743629 (M := M) a ∈ w660961 (M := M) (m := m) := ⟨a, ha, h1, rfl⟩
  have e := hA₀ ⟨w743629 (M := M) a, hx⟩
  rw [w561808, w377094 χ _ ha h1 rfl] at e
  rw [e, Finset.prod_map]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [w743629, Function.Embedding.coe_subtype, w527396]
  by_cases h : 0 < embedding_of_isReal v.1.2 (a : K)
  · simp [h]
  · simp [h]

end v043024

end w507089

end v648205
