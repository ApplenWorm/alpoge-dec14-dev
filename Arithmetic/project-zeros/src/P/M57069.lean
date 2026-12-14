module
public import P.M46995
public import P.M00577
public import P.M57454
public import P.M05742
public import P.M01645
public import P.M06871
public import P.M19925
public import P.M10656
public import P.M95453
public import P.M33825
public import P.M50030
public import P.M12329
public import P.M47207
public import P.M19375
public import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w082010
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → v617641}

private theorem w689059 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    w883580.Cone.w398937 1 (t • γ) = t • w883580.Cone.w398937 1 γ := by
  funext j μ
  simp only [w883580.Cone.w398937, Pi.smul_apply]
  split_ifs <;> simp

private theorem w815556 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) :
    w883580.Cone.v896483 S 1 (fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (w868153 U)) (w931268 ι r) =
      S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
  have hcg : w883580.v036057 p (w868153 U) = w868153 U := by
    simpa using w883580.Cone.w954366.w994027 (p := p) hUI (1 : ℝ≥0)
  rw [w816222.w707779, S.w561859 w112801.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold w883580.Cone.v896483 w357961.w560388.w911996.w595411
  refine congrArg (w381257 Finset.univ) (funext fun l => ?_)
  rw [w151609.w981806]
  exact (w883580.Cone.w147298 S (w883580.w552995.w462104 hUo.measurableSet)
    ⟨p, w883580.Cone.w954366.w159508 hW hUI⟩ le_rfl
    (w816222.w575947 (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (w357546 ι (v663444 (l : ℕ) : w617383 p 0))) hcg)

theorem w031539 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    (δ σ : ℝ≥0) (w : v617641) {w043171 : W.M.F} (hWp : w406324 w043171)
    (hneg : 0 ≤ w530770 (S.w379132 (w868153 U) lam ι 0 (r + 1)) w043171) :
    w530770 (w497057 S 1 (w073573 r U δ σ) (w931268 ι r) w) w043171 ≤ 0 := by
  set t : Fin (r + 1) → ℝ≥0 := fun i => δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) with w709570
  set K : ℝ≥0 := ∑ i, t i with w423438
  have w858620 : ∀ i, t i ≤ K := fun i => Finset.single_le_sum (fun j _ => (zero_le : (0 : ℝ≥0) ≤ t j)) (Finset.mem_univ i)
  have hst : w883580.w849085 1 (w883580.Cone.w398937 1 (w868153 U)) :=
    w883580.Cone.w954366.w145082 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have w512847 : w369767 (w931268 (p := p) ι r) := w204877.w885789
  have hT : w073573 r U δ σ = fun i => t i • w883580.Cone.w398937 1 (w868153 U) := by
    funext i
    show w883580.Cone.w398937 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • w868153 U) = _
    rw [w689059]
  have hC : w192414 1 (fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (w868153 U)) := fun _ => hst
  have hA : w192414 1 (w073573 r U δ σ) := by
    rw [hT]
    exact fun i => w883580.w264836.w703127 (t i) hst
  have hB : w192414 1 (fun i : Fin (r + 1) => (K - t i) • w883580.Cone.w398937 1 (w868153 U)) :=
    fun i => w883580.w264836.w703127 (K - t i) hst
  have hsum : w073573 r U δ σ + (fun i : Fin (r + 1) => (K - t i) • w883580.Cone.w398937 1 (w868153 U)) =
      K • fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (w868153 U) := by
    rw [hT]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← add_smul, add_tsub_cancel_of_le (w858620 i)]
  have w046396 : w497057 S 1 (w073573 r U δ σ) (w931268 ι r) w ⊞₂
      w497057 S 1 (fun i : Fin (r + 1) => (K - t i) • w883580.Cone.w398937 1 (w868153 U)) (w931268 ι r) w =
      K • S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
    rw [← w758648 S hA hB w512847, hsum, w802653 S hC K w512847, w974247 S hC (fun _ => rfl) w512847,
      w815556 S hW hUo hUI w112801]
  have w799734 : S.w975828 (w868153 U) ι (low p 0 (r + 1)) ⊞₂ S.w379132 (w868153 U) lam ι 0 (r + 1) = 0 :=
    (S.w358224 w112801 0 (r + 1)).1
  have h1 := w828581 w043171 (w497057 S 1 (w073573 r U δ σ) (w931268 ι r) w)
    (w497057 S 1 (fun i : Fin (r + 1) => (K - t i) • w883580.Cone.w398937 1 (w868153 U)) (w931268 ι r) w)
  rw [w046396, w659468] at h1
  have h2 := w828581 w043171 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) (S.w379132 (w868153 U) lam ι 0 (r + 1))
  rw [w799734, w087532] at h2
  have h3 := w166807 S hB w512847 w hWp
  rw [w044525] at h3 hneg
  rw [w044525]
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have h4 : (K : ℝ) * w530770 w043171 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith)
  linarith

end w920300.w047857.w082010
