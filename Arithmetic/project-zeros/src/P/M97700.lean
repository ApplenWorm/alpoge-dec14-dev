module

public import P.M98452
public import P.M12545
public import P.M09968

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w874615.w945965
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w268748 {m : ℕ} {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) : ∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := by
  obtain ⟨-, -, g, ⟨⟨-, ⟨-, hK, w874779, hlo, -, hfl, w875379, -⟩⟩, -⟩, -, w408410⟩ := ha
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w191897 : sc.lo < ((P : ℕ) : ℝ) := by
    have h := (w875379 P hP).1
    rw [hfl]
    exact_mod_cast h
  have hlt : g.β * sc.T < ((P : ℕ) : ℝ) :=
    lt_of_le_of_lt ((le_self_pow₀ w813904 (by omega)).trans hlo) w191897
  exact fun τ => w883580.w481519.w203555 (w408410 τ).2.1 w195375 hK hlt

theorem w810628 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) (w760178 : w036615) :
    sc.ω.w953472 (1 / 10) fun P => dist (w.v040221 P (R.w293067 a q X)) (w.v040221 P (w760178.v480196 w.W)) ≤
      sc.e + √((w225675 (R.w293067 a q X) + sc.e) ^ 2 + w225675 (w760178.v480196 w.W) ^ 2 + 2 * w850857 m a) := by
  classical
  obtain ⟨-, hIn, hn⟩ := w774467.v075138 ha
  have hst : ∀ τ, w849085 m (a τ) := fun τ => by
    obtain ⟨-, -, g, -, -, w408410⟩ := ha
    exact (w408410 τ).1
  obtain ⟨-, -, hM⟩ := w774467.w777609 R ha hq hX
  refine v052466.w953472.mono sc.ω hM le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.w467740 := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  have w217862 := w268748 hc ha hP
  have w076856 := w774467.w763269 hc ha hq hX P hP
  rw [← hn] at w076856
  obtain ⟨E, w400209, w238992⟩ := w076856
  set x := R.w293067 a q X with hx
  obtain ⟨c0, hc0⟩ : ∃ c0 : (w.A.res P).M.F,
      c0 = w381257 Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P (w816080.depth sc m).n (a i.2) (E i) :=
    ⟨_, rfl⟩
  have h1 : dist (w.v040221 P x) c0 ≤ sc.e := by
    subst hc0
    exact hQ E ⟨w400209, fun α τ' => (w238992 α τ').trans (by linarith [sc.w282656] : sc.τ / 4 ≤ sc.τ)⟩
  have w418967 : w.v040221 P (w760178.v480196 w.W) = w760178.v480196 (w.A.res P) := by
    unfold w036615.v480196
    rw [w.w437036 hSp, w.w772923 hSp]
  have hnB : w225675 (w760178.v480196 (w.A.res P)) = w225675 (w760178.v480196 w.W) := by
    rw [← w418967]; exact (w.w986725 hSp _).2
  rw [w418967]
  have w904687 : ∀ i, w369767 (E i) := fun i => ((w834876 (E := fun i o => E i o)).1 (by convert w400209)).1 i
  have w220495 : ∀ i : Unit × (L ≃ₐ[ℚ] L),
      -w604244 m (a i.2) ≤ w530770 (w760178.v480196 (w.A.res P)) (w.v886128.v439092 P (w816080.depth sc m).n (a i.2) (E i)) := by
    intro i
    have w915529 : w849085 (w816080.depth sc m).n (a i.2) := by rw [hn]; exact hst i.2
    have h := w.v886128.w044005 P h7 w915529 (w904687 i) w760178
    have w749115 : w883580.Cone.v296260 P (w816080.depth sc m).n (a i.2) = w604244 m (a i.2) :=
      (w883580.w551062 w.w012600 P w915529.1 (w217862 i.2) le_rfl).trans (by rw [hn])
    rw [w749115] at h
    exact h.trans_eq (w044525 _ _)
  have hpos : -w850857 m a ≤ w530770 c0 (w760178.v480196 (w.A.res P)) := by
    have hsum : ∑ i : Unit × (L ≃ₐ[ℚ] L), -w604244 m (a i.2) = -w850857 m a := by
      rw [Finset.sum_neg_distrib, Fintype.sum_prod_type]
      simp [w850857]
    rw [← hsum]
    subst hc0
    exact ((Finset.sum_le_sum fun i _ => w220495 i).trans (w667358 _ Finset.univ _)).trans_eq (w044525 _ _)
  have hnc : w225675 c0 ≤ w225675 x + sc.e := by
    have w631905 := dist_triangle c0 (w.v040221 P x) 0
    have w860464 : dist c0 (w.v040221 P x) ≤ sc.e := (dist_comm _ _).trans_le h1
    have w614570 : w225675 c0 = dist c0 0 := rfl
    have hr0 : w225675 (w.v040221 P x) = dist (w.v040221 P x) 0 := rfl
    have hr : w225675 (w.v040221 P x) = w225675 x := (w.w986725 hSp _).2
    linarith
  have hdc : dist c0 (w760178.v480196 (w.A.res P)) ≤
      √((w225675 x + sc.e) ^ 2 + w225675 (w760178.v480196 w.W) ^ 2 + 2 * w850857 m a) := by
    apply Real.le_sqrt_of_sq_le
    rw [v758105, hnB]
    have h0 := w603083 c0
    nlinarith
  calc dist (w.v040221 P x) (w760178.v480196 (w.A.res P))
      ≤ dist (w.v040221 P x) c0 + dist c0 (w760178.v480196 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((w225675 x + sc.e) ^ 2 + w225675 (w760178.v480196 w.W) ^ 2 + 2 * w850857 m a) := add_le_add h1 hdc

end w920300.v476373.w874615.w945965
