import P.M31453

namespace w439130.v240138
namespace w299654
open w563048.V IsLocalRing Polynomial IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : v005280 L W) (D : Derivation K L L)

theorem v791575 (w573381 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {v : L} (v0 : v ≠ 0) :
    ∃ (a : K) (u : L), a ≠ 0 ∧ V.V.valuation u = 1 ∧ v = algebraMap K L a * u := by
  obtain ⟨a, ha⟩ := w573381 v
  have a0 : algebraMap K L a ≠ 0 := fun e => v0 (by simpa [e] using ha)
  exact ⟨a, v / algebraMap K L a, by simpa using a0, by rw [map_div₀, ha, div_self (by simpa using a0)],
    (mul_div_cancel₀ _ a0).symm⟩

theorem w632689 (a : K) (u : L) : D (algebraMap K L a * u) = algebraMap K L a * D u := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]

theorem v478784 (w573381 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) (hD : ∀ y ∈ V.V, D y ∈ V.V) :
    ∃ δ : Derivation (ResidueField W) V.v760515 V.v760515, ∀ y ∈ V.V, V.v040221 (D y) = δ (V.v040221 y) := by
  have z : ∀ y ∈ V.V, V.v040221 y = 0 → V.v040221 (D y) = 0 := fun y hy e => by
    rcases eq_or_ne y 0 with rfl | w253539
    · rw [map_zero, V.w156057]
    obtain ⟨a, u, -, hu, rfl⟩ := v791575 V w573381 w253539
    rw [V.w149667 hy, map_mul, hu, mul_one] at e
    rw [V.w149667 (hD _ hy), w632689, map_mul]
    exact mul_lt_one_of_lt_of_le e ((V.V.valuation_le_one_iff _).2 (hD _ ((V.V.valuation_le_one_iff _).1 hu.le)))
  choose l w222759 hl using V.w032077
  have key : ∀ y ∈ V.V, V.v040221 (D (l (V.v040221 y))) = V.v040221 (D y) := fun y hy => by
    rw [← sub_eq_zero, ← V.w286203 (hD _ (w222759 _)) (hD _ hy), ← map_sub]
    exact z _ (sub_mem (w222759 _) hy) (by rw [V.w286203 (w222759 _) hy, hl, sub_self])
  refine ⟨.mk' { toFun z := V.v040221 (D (l z)), map_add' a b := ?_, map_smul' c a := ?_ } fun a b => ?_,
    fun y hy => (key y hy).symm⟩
  · rw [← V.w315292 (hD _ (w222759 _)) (hD _ (w222759 _)), ← map_add, ← key _ (add_mem (w222759 a) (w222759 b)), V.w315292 (w222759 a) (w222759 b),
      hl, hl]
  · obtain ⟨c, rfl⟩ := residue_surjective c
    have m := (V.above c).2 c.2
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← V.w369072, ← V.w574632 m (hD _ (w222759 _)), ← w632689,
      ← key _ (mul_mem m (w222759 a)), V.w574632 m (w222759 a), hl]
  · have := key _ (mul_mem (w222759 a) (w222759 b))
    rw [V.w574632 (w222759 a) (w222759 b), hl, hl, D.leibniz, smul_eq_mul, smul_eq_mul,
      V.w315292 (mul_mem (w222759 a) (hD _ (w222759 b))) (mul_mem (w222759 b) (hD _ (w222759 a))), V.w574632 (w222759 a) (hD _ (w222759 b)),
      V.w574632 (w222759 b) (hD _ (w222759 a)), hl, hl] at this
    exact this

theorem v687809 {s y : L} (hs : V.V.valuation s = 1) (hy : y ∈ V.V) (h₁ : D s ∈ V.V) (h₂ : D (s * y) ∈ V.V) :
    D y ∈ V.V := by
  have := sub_mem h₂ (mul_mem hy h₁)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, ← V.V.valuation_le_one_iff, map_mul, hs,
    one_mul] at this
  exact (V.V.valuation_le_one_iff _).1 this

theorem w129731 (w573381 : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) {x : L}
    (hp : ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) (hx : D x ∈ V.V) {r : L} (hr : r ∈ K⟮x⟯) (m : r ∈ V.V) :
    D r ∈ V.V := by
  have poly : ∀ p : K[X], aeval x p ∈ V.V → D (aeval x p) ∈ V.V := fun p h => by
    rw [D.map_aeval, smul_eq_mul]
    refine mul_mem ((hp _).2 fun n => ?_) hx
    rw [coeff_derivative]
    exact mul_mem ((hp p).1 h _) (add_mem (natCast_mem W n) (one_mem W))
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K r).1 hr
  rcases eq_or_ne (aeval x q) 0 with q0 | q0
  · simp [q0]
  obtain ⟨a, u, a0, hu, e⟩ := v791575 V w573381 q0
  have w308026 : algebraMap K L a ≠ 0 := by simpa using a0
  have mu := (V.V.valuation_le_one_iff _).1 hu.le
  have e₁ : u = aeval x (C a⁻¹ * q) := by rw [map_mul, aeval_C, e, map_inv₀, inv_mul_cancel_left₀ w308026]
  have e₂ : u * (aeval x p / aeval x q) = aeval x (C a⁻¹ * p) := by
    rw [e₁, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ q0]
  exact v687809 V D hu m (e₁ ▸ poly _ (e₁ ▸ mu)) (e₂ ▸ poly _ (e₂ ▸ mul_mem mu m))

variable [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w978984) (hW : ∀ q : ℚ, (q : K) ∈ W) {x : L}
  (hx : w492574 K V.V x)
include h hW hx

theorem v017853 : ∃ s : Finset L, (∀ y ∈ s, y ∈ V.V) ∧ ∀ D : Derivation K L L, D x ∈ V.V → (∀ y ∈ s, D y ∈ V.V) →
    ∀ y ∈ V.V, D y ∈ V.V := by
  classical
  obtain ⟨-, w573381, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, hp⟩ := hp x hx
  obtain ⟨-, -, -, -, cl, -, -, den, -⟩ := h.closure K L W hW x t
  obtain ⟨β, -, -, m, -, -, hβ⟩ := (h.frame K L W hW x t).2.2
  have w142726 : ∀ a, β a ∈ V.V := fun a => ((cl _).1 (m a)).2 V hx
  refine ⟨Finset.univ.image β, by simpa using w142726, fun D w287158 w271599 y hy => ?_⟩
  have : ∀ z ∈ w163803 W.toSubring x, D z ∈ V.V := fun z hz => by
    rw [← β.sum_repr z, map_sum]
    refine sum_mem fun a _ => ?_
    have r := hβ z ((cl z).1 hz).2 a V hx
    rw [IntermediateField.smul_def, smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem r (w271599 _ (by simp))) (mul_mem (w142726 a) (w129731 V D w573381 hp w287158 (β.repr z a).2 r))
  obtain ⟨s, ms, hs, e⟩ := den V hx y hy
  exact v687809 V D hs hy (this _ ms) (this _ e)

theorem w990904 (hD : D x = 1) : ∀ y ∈ V.V, D y ∈ V.V := by
  obtain ⟨s, m, hs⟩ := v017853 V h hW hx
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, w573381, mv, -⟩ := hV V
  refine hs D (hD ▸ one_mem _) fun y hy => by_contra fun n => ?_
  obtain ⟨z, hz, top⟩ := s.exists_max_image (fun z => V.V.valuation (D z)) ⟨y, hy⟩
  rw [← V.V.valuation_le_one_iff, not_le] at n
  have w641148 := n.trans_le (top y hy)
  have pos := zero_lt_one.trans w641148
  have z0 : D z ≠ 0 := by simpa using pos.ne'
  have e : ∀ w, ((D z)⁻¹ • D) w = (D z)⁻¹ * D w := fun _ => rfl
  have small : V.V.valuation (((D z)⁻¹ • D) x) < 1 := by rwa [e, hD, mul_one, map_inv₀, inv_lt_one₀ pos]
  have w382937 := (V.V.valuation_le_one_iff _).1 small.le
  obtain ⟨δ, hδ⟩ := v478784 V ((D z)⁻¹ • D) w573381 (hs _ w382937 fun w hw => by
    rw [← V.V.valuation_le_one_iff, e, map_mul, map_inv₀, inv_mul_le_one₀ pos]; exact top w hw)
  have := w275895 ((mv x).1 hx)
  have d0 := w123365 inferInstance δ ((hδ x hx.1).symm.trans ((V.w149667 w382937).2 small))
  have := hδ z (m z hz)
  rw [d0, e, inv_mul_cancel₀ z0, V.w668737] at this
  exact one_ne_zero this

end w299654
open w299654 w563048.V

theorem w842760 (h : w978984) : w723644 := by
  intro K L _ _ _ _ _ _ W hW d d0 V x hx
  obtain ⟨-, w573381, -, hp⟩ := (h.basic K L W hW).2.2.1 V
  have x0 := w823926 d0 (hp x hx).1
  have e : ∀ w, ((d x)⁻¹ • d) w = d w / d x := fun _ => (div_eq_inv_mul _ _).symm
  have k := w990904 V ((d x)⁻¹ • d) h hW hx (by rw [e, div_self x0])
  obtain ⟨δ, hδ⟩ := v478784 V _ w573381 k
  simp only [e] at k hδ
  refine ⟨x0, fun v => ?_, δ, by rw [← hδ x hx.1, div_self x0, V.w668737], fun y hy => ⟨k y hy, hδ y hy⟩⟩
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  obtain ⟨a, u, a0, hu, rfl⟩ := v791575 V w573381 v0
  rw [w632689, mul_div_mul_left _ _ (by simpa using a0), div_right_comm, ← V.V.valuation_le_one_iff, map_div₀, hu,
    div_one, V.V.valuation_le_one_iff]
  exact k _ ((V.V.valuation_le_one_iff _).1 hu.le)

end w439130.v240138
