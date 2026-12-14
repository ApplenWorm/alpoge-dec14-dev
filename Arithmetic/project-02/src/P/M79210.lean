import P.M84505

namespace w439130.v240138.w692647
open w563048.V IsLocalRing WithZero
open scoped Classical LaurentSeries
namespace w135456
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem w313619 {P : v921748 K L} {u : L} (h : P.v121985 u = 1) : P.1 u = exp (-1) := by
  have u0 : u ≠ 0 := fun e => by simp [e, v921748.v121985] at h
  rw [P.w719894 u0, h]

theorem v815630 {P x : v921748 K L} {k : ℕ} {z : L} (hz : z ∈ w169090 (k • v749107 x)) (h : P ≠ x) : P.1 z ≤ 1 := by
  simpa [Finsupp.single_eq_of_ne h] using w459524.1 hz P

theorem w604309 {x : v921748 K L} {k : ℕ} {z : L} (hz : z ∈ w169090 (k • v749107 x)) : x.1 z ≤ exp (k : ℤ) := by
  simpa using w459524.1 hz x

theorem v305383 (J : L →ₐ[K] K⸨X⸩) (a : K) (z : L) (l : ℤ) : (J (a • z)).coeff l = a * (J z).coeff l := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

variable [IsAlgClosed K] [w523590 K L]

theorem v500185 {y : L} (h : ∀ P : v921748 K L, P.1 y ≤ 1) {P : v921748 K L} (hP : P.1 y < 1) : y = 0 := by
  have : y ∈ w169090 (-v749107 P) := w459524.2 fun R => by
    rcases eq_or_ne R P with rfl | c
    · simpa using w094055.v277543.1 hP
    · simpa [Finsupp.single_eq_of_ne c] using h R
  rwa [w947708 (by simp), Submodule.mem_bot] at this

variable [CharZero K] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → v921748 K L} {ν : w984841 W f Q} {i : Fin m}
  {k : ℕ} {z : L} (h : w123452) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem w937414 (ht : ν.w021741) (hz : z ∈ w169090 (k • v749107 (Q i))) (hV : z ∈ (ν.w538610 i).1.V) :
    z * w243281 (Q i) f ^ k ∈ w989473 ν i := by
  obtain ⟨⟨o, u, -⟩, -, p, -⟩ := h.w223723 K L W hW f m Q ν ht i
  obtain ⟨u1, w780697⟩ := (p _).1 u
  refine (p _).2 ⟨mul_mem hV (pow_mem u1 k), fun P hP => ?_⟩
  rw [map_mul, map_pow]
  rcases eq_or_ne P (Q i) with rfl | c
  · rw [w313619 o]
    refine (mul_le_mul_left (w604309 hz) _).trans_eq ?_
    rw [← exp_nsmul, ← exp_add]; simp
  · exact mul_le_one' (v815630 hz c) (pow_le_one' (w780697 P hP) k)

theorem w918562 (hz : z ∈ w169090 (k • v749107 (Q i))) (hV : ∀ V ∈ w037300 W f, z ∈ V.V) {U : ValuationSubring L}
    (hU : w652623 W U) (hf : ¬ w492574 K U f) (c : v807956 W f U ≠ w989473 ν i) : z ∈ v807956 W f U :=
  h.locality K L W hW f ν.tr U hU hf z (fun b hb _ => hV _ hb) fun P hP => v815630 hz fun e =>
    c (by rw [← hP, e]; exact (ν.centre i).symm)

theorem w149667 (ht : ν.w021741) {J : L →ₐ[K] K⸨X⸩} (w513829 : w011663 (Q i) (w243281 (Q i) f) J)
    (hz : z ∈ w169090 (k • v749107 (Q i))) (hV : ∀ V ∈ w037300 W f, z ∈ V.V) (hc : ∀ l ≤ 0, W.valuation ((J z).coeff l) < 1) :
    ∀ V ∈ w037300 W f, V.v040221 z = 0 := by
  obtain ⟨⟨-, u, o⟩, one, p, -⟩ := h.w223723 K L W hW f m Q ν ht i
  obtain ⟨_, _, bV, w128421, -⟩ := h.basic K L W hW
  have z0 := hV _ (ν.w256846 i)
  have a0 : (ν.w538610 i).2.1 ((ν.w538610 i).1.v040221 z) < 1 := by
    have := ((h.w913698 K L W hW f m Q ν ht i J w513829 _ (w937414 h hW ht hz z0)).2 (k + 1)).1 fun l hl => by
      have := ((h.w594559 K L _ _).2 J w513829 z).2.2 k (l - k)
      rw [zpow_natCast, sub_add_cancel] at this
      rw [this]
      exact hc _ (by omega)
    have u1 := ((p _).1 u).1
    rw [v005280.w574632 _ z0 (pow_mem u1 k), v005280.w297342 _ u1, map_mul, map_pow, w313619 o, ← exp_nsmul,
      ← le_div_iff₀ exp_pos, ← exp_sub] at this
    refine w094055.v277543.2 (this.trans_eq ?_)
    congr 1; simp
  have w132496 : ∀ b : v782116 L W, b.v807956 f ≠ w989473 ν i → z ∈ b.v807956 f := fun b c =>
    w918562 h hW hz hV (w128421 b).1 ((w128421 b).2 f).1 c
  have reg : ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.2.1 (b.1.v040221 z) ≤ 1 := fun b hb => by
    by_cases c : b.v807956 f = w989473 ν i
    · rw [one b hb c]; exact a0.le
    · exact (((w128421 b).2 z).2.1.1 ((h.w868155 K L W hW f ν.tr _ (w128421 b).1).2.2.1 (w132496 b c))).2
  have zero : ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.2.1 (b.1.v040221 z) < 1 → b.1.v040221 z = 0 := fun b hb hl => by
    have := (bV b.1).1
    exact v500185 (fun P => reg ⟨b.1, P⟩ hb) hl
  have := h.connected K L W hW f ν.tr {V ∈ w037300 W f | V.v040221 z = 0} (fun _ a => a.1)
    ⟨_, ν.w256846 i, zero _ (ν.w256846 i) a0⟩ fun b b' hb hb' e => by
      by_cases c : b.v807956 f = w989473 ν i
      · rw [one b' hb' (e ▸ c), ← one b hb.1 c]; exact hb
      · have := ((h.w868155 K L W hW f ν.tr _ (w128421 b).1).2.2.2.2.2.2.2.1 _ (w128421 b').1).1 e z (w132496 b c)
        exact ⟨hb', zero b' hb' (((w128421 b').2 z).2.2.1 (this.2 (((w128421 b).2 z).2.2.2 ⟨hV _ hb.1, by
          rw [hb.2]; simp⟩))).2⟩
  exact fun V a => (this.ge a).2

theorem w828194 (ht : ν.w021741) {J : L →ₐ[K] K⸨X⸩} (w513829 : w011663 (Q i) (w243281 (Q i) f) J)
    (hz : z ∈ w169090 (k • v749107 (Q i))) (hc : ∀ l ≤ 0, (J z).coeff l ∈ W) : ∀ V ∈ w037300 W f, z ∈ V.V := by
  obtain ⟨-, -, bV, -⟩ := h.basic K L W hW
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  choose a ha using fun V => (bV V).2.1 z
  obtain ⟨V₀, h₀, w382937⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) fin ne
  have key : ∀ (c : K) V, c * a V ∈ W → c • z ∈ V.V := fun c V e => by
    rw [← V.V.valuation_le_one_iff, Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, V.V.valuation_le_one_iff]
    exact (V.above _).2 e
  rcases le_or_gt (W.valuation (a V₀)) 1 with c | c
  · intro V hV
    simpa using key 1 V (by rw [one_mul, ← W.valuation_le_one_iff]; exact (w382937 V hV).trans c)
  have p := zero_lt_one.trans c
  have a0 : a V₀ ≠ 0 := fun e => by simp [e] at p
  refine absurd (w149667 h hW ht w513829 (Submodule.smul_mem _ (a V₀)⁻¹ hz) (fun V hV => key _ V ?_)
    (fun l hl => ?_) V₀ h₀) (V₀.w341591.2 ?_)
  · rw [← W.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_one₀ p]; exact w382937 V hV
  · rw [v305383, map_mul, map_inv₀, inv_mul_lt_one₀ p]
    exact ((W.valuation_le_one_iff _).2 (hc l hl)).trans_lt c
  · rw [Algebra.smul_def, map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one]

end w135456
open w135456

theorem w761484 (h : w123452) : w692647.w333016 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J w513829 k z hz hc
  have hV := w828194 h hW ht w513829 hz hc
  refine ⟨w937414 h hW ht hz (hV _ (ν.w256846 i)), fun j => ?_⟩
  rcases eq_or_ne j i with rfl | c
  · rcases le_or_gt ((Q j).1 z) 1 with e | e
    · have := ((h.w594559 K L _ _).2 J w513829 z).2.1 0 e
      rw [zpow_zero, mul_one] at this
      exact this ▸ hc _ (by simp)
    · rw [v921748.w694623 _ e]; exact zero_mem _
  · obtain ⟨a, b⟩ := (h.basic K L W hW).2.2.2.2 (Q j)
    refine ((b z).2.1.1 ((h.w868155 K L W hW f ν.tr _ a).2.2.1 (w918562 (ν := ν) h hW hz hV a (b f).1 fun e =>
      c (ν.inj ?_)))).2
    exact (h.w223723 K L W hW f m Q ν ht i).2.1 _ (ν.w256846 j) ((ν.centre j).trans e)

end w439130.v240138.w692647
