module

public import P.M98452
public import P.M72929

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w874615.w383325
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w204845 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (w512847 : Loc Z) :
    sc.ω.w953472 (1 / 10) fun P => dist (w.v040221 P (R.w293067 a q X)) (w.v040221 P (w851296 w.W Z)) ≤
      sc.e + √((w225675 (R.w293067 a q X) + sc.e) ^ 2 + H Z) := by
  obtain ⟨-, hIn, hn⟩ := w774467.v075138 ha
  have hst : ∀ τ, w849085 m (a τ) := by
    obtain ⟨-, -, g, -, -, w408410⟩ := ha
    exact fun τ => (w408410 τ).1
  obtain ⟨-, -, hM⟩ := w774467.w777609 R ha hq hX
  rw [hn] at hM
  refine v052466.w953472.mono _ hM le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.w467740 := hIn hP
  obtain ⟨E, hE⟩ := w774467.w763269 hc ha hq hX P hP
  have w745764 : w.w356504 P m sc.τ E (fun _ => w.w623945 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by linarith [sc.w282656])⟩
  set x := R.w293067 a q X with hx
  set c : (w.A.res P).M.F := w381257 Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P m (a i.2) (E i)
    with w839225
  have h1 : dist (w.v040221 P x) c ≤ sc.e := hQ E w745764
  have hpos : 0 ≤ w530770 c (w851296 (w.A.res P) Z) := by
    classical
    haveI : NeZero ((P : ℕ) ^ m) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [w044525]
    refine le_trans ?_ (w357961.w080701.w667358 _ _ _)
    refine Finset.sum_nonneg fun i _ => ?_
    exact (w.w362110 P (hst i.2) (w883580.w644756 (q := fun _ => (P : ℕ) ^ m) (by convert hE.1) i) w512847).trans_eq (w044525 _ _)
  rw [w.w936106 hSp w512847]
  have w484146 : w225675 (w851296 (w.A.res P) Z) ^ 2 = H Z := w761826 w512847
  have hr : w225675 (w.v040221 P x) = w225675 x := (w.w986725 hSp x).2
  have hnc : w225675 c ≤ w225675 x + sc.e := by
    have w631905 := dist_triangle c (w.v040221 P x) 0
    have w860464 : dist c (w.v040221 P x) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : w225675 c = dist c 0 := rfl
    have hr0 : w225675 (w.v040221 P x) = dist (w.v040221 P x) 0 := rfl
    linarith
  have hdc : dist c (w851296 (w.A.res P) Z) ≤ √((w225675 x + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [v758105]
    have h0 := w603083 c
    nlinarith
  calc dist (w.v040221 P x) (w851296 (w.A.res P) Z)
      ≤ dist (w.v040221 P x) c + dist c (w851296 (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((w225675 x + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end w920300.v476373.w874615.w383325
