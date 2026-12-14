module
public import P.M32709

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

omit [IsAlgClosed k] [w523590 k F] [Fact p.Prime] in
private theorem w709298 (D : Derivation k F F) (c : F) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [w523590 k F] [Algebra k F] in
private theorem w419542 (n : ℕ) : (n : F) ^ p = n := by
  have h := map_natCast (frobenius F p) n
  rwa [frobenius_def] at h

omit [Fact p.Prime] in
private theorem w354523 (hx : w903725 k x) (c : F) (n : ℕ) :
    w093574 k x (c ^ p * x ^ n) = c ^ p * ((n : F) * x ^ (n - 1)) := by
  rw [Derivation.leibniz, w709298 p (w093574 k x) c, Derivation.leibniz_pow,
    w853243 hx]
  simp [smul_eq_mul, nsmul_eq_mul]

private theorem w205836 (hx : w903725 k x) {h : F} (c : Fin p → F)
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) :
    w413698 p x h = c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := by
  have hu := w892709 p hx h
  unfold w413698 w964422
  simp only [hu, ↓reduceDIte]
  rw [hu.unique hu.exists.choose_spec hc]

private theorem w375166 (hx : w903725 k x) : w413698 p x 0 = 0 := by
  have h := w301947 p hx 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private theorem w491104 (hx : w903725 k x) {ι : Type} (s : Finset ι) (f : ι → F) :
    w413698 p x (∑ i ∈ s, f i) = ∑ i ∈ s, w413698 p x (f i) :=
  map_sum (AddMonoidHom.mk' (w413698 p x) (w301947 p hx)) f s

private theorem w522492 (hx : w903725 k x) (n : ℕ) (h : F) :
    w413698 p x (n * h) = n * w413698 p x h := by
  conv_lhs => rw [← w419542 p n]
  exact w481417 p hx _ h

private theorem w886884 (hx : w903725 k x) {m : ℕ} (hm : m < p - 1) :
    w413698 p x (x ^ m) = 0 := by
  have hmp : m < p := by omega
  rw [w205836 p hx (fun i => if (i : ℕ) = m then 1 else 0)]
  · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · rw [Finset.sum_eq_single ⟨m, hmp⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      simp [this, (Fact.out : p.Prime).ne_zero]
    · simp

theorem w930913 (hx : w903725 k x) (u : F) : w413698 p x (w093574 k x u) = 0 := by
  obtain ⟨c, hc, -⟩ := w892709 p hx u
  rw [hc, map_sum, w491104 p hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [w354523 p hx, w481417 p hx, w522492 p hx]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · rw [w886884 p hx (by omega), mul_zero, mul_zero]

private theorem w728496 (hx : w903725 k x) (u : F) {i : ℕ} (hi : i < p - 1) :
    w413698 p x (u ^ i * w093574 k x u) = 0 := by
  have w713276 : ((i + 1 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have key : ((i + 1 : ℕ) : F) * (u ^ i * w093574 k x u) = w093574 k x (u ^ (i + 1)) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have := congrArg (w413698 p x) key
  rw [w522492 p hx, w930913 p hx] at this
  exact (mul_eq_zero.mp this).resolve_left w713276

variable (k) in
private def w886895 (x f : F) : F := w413698 p x (f ^ (p - 1) * w093574 k x f)

private theorem w477521 (hx : w903725 k x) (f g : F) :
    w886895 k p x (f * g) = f * w886895 k p x g + g * w886895 k p x f := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have e : (f * g) ^ (p - 1) * w093574 k x (f * g) =
      f ^ p * (g ^ (p - 1) * w093574 k x g) + g ^ p * (f ^ (p - 1) * w093574 k x f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq, Nat.add_sub_cancel]
    ring
  simp only [w886895]
  rw [e, w301947 p hx, w481417 p hx, w481417 p hx]

private theorem w853686 (hx : w903725 k x) (u : F) :
    w886895 k p x (1 + u) = w886895 k p x u := by
  simp only [w886895]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, add_comm, add_pow, Finset.sum_mul,
    w491104 p hx, Finset.sum_eq_single (p - 1)]
  · simp
  · intro b hb w713276
    have hb' : b < p - 1 := by
      rw [Finset.mem_range] at hb
      omega
    have e : u ^ b * 1 ^ (p - 1 - b) * ((p - 1).choose b : F) * w093574 k x u =
        ((p - 1).choose b : F) * (u ^ b * w093574 k x u) := by ring
    rw [e, w522492 p hx, w728496 p hx u hb', mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem w448007 (hx : w903725 k x) (f g : F) :
    w886895 k p x (f + g) = w886895 k p x f + w886895 k p x g := by
  by_cases hf : f = 0
  · subst hf
    simp [w886895, w375166 p hx]
  · have e : f + g = f * (1 + g / f) := by field_simp
    have e2 : g = f * (g / f) := by field_simp
    rw [e, w477521 p hx, w853686            p hx]
    conv_rhs => rw [e2, w477521 p hx]
    ring

private def w520911 (hx : w903725 k x) : Derivation k F F :=
  Derivation.mk'
    { toFun := w886895 k p x
      map_add' := w448007 p hx
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [w477521 p hx]
        simp [w886895, Derivation.map_algebraMap, w375166 p hx] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact w477521 p hx f g

private theorem w448526 (hx : w903725 k x) (t : F) :
    w413698 p x (t ^ (p - 1) * w093574 k x t) = w093574 k x t := by
  have h := congrArg (fun d : Derivation k F F => d t)
    (w980338 hx (w520911 p hx))
  have h1 : w520911 p hx x = 1 := by
    change w413698 p x (x ^ (p - 1) * w093574 k x x) = 1
    rw [w853243 hx, mul_one, w505093 p hx]
  simp only [h1, one_smul] at h
  exact h

theorem w132332 {t : F} (hx : w903725 k x) (ht : w903725 k t) (h : F) :
    w413698 p x (h * w093574 k x t) = w413698 p t h * w093574 k x t := by
  obtain ⟨c, hc, -⟩ := w892709 p ht h
  rw [w205836 p ht c hc, hc, Finset.sum_mul, w491104 p hx,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_assoc, w481417 p hx, w448526 p hx]
  · intro i _ hi
    have hi' : (i : ℕ) < p - 1 := by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun e => hi (Fin.ext e)
      omega
    rw [mul_assoc, w481417 p hx, w728496 p hx t hi', mul_zero]
  · simp

theorem w794051 (hx : w903725 k x) (h : F) :
    w413698 p x h = 0 ↔ ∃ u : F, h = w093574 k x u := by
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => hu ▸ w930913 p hx u⟩
  have hlt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  obtain ⟨c, hc, -⟩ := w892709 p hx h
  have hc0 : c ⟨p - 1, hlt⟩ = 0 := by rw [← w205836 p hx c hc]; exact h0
  refine ⟨∑ i : Fin p, (c i * (((i : ℕ) + 1 : ℕ) : F)⁻¹) ^ p * x ^ ((i : ℕ) + 1), ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w354523 p hx, Nat.add_sub_cancel, mul_pow, inv_pow, w419542 p]
  by_cases hi : (i : ℕ) = p - 1
  · have : i = ⟨p - 1, hlt⟩ := Fin.ext hi
    rw [this, hc0]
    simp [(Fact.out : p.Prime).ne_zero]
  · have w713276 : (((i : ℕ) + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.2; omega)
    field_simp

end w655421
