module

public import P.M18644
public import P.M23717
import P.M80052
import P.M05742
import P.M06871
import P.M26364
import P.M73837
import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w026712
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def w351872 (U : Set ℝ) (a : w228079 r) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → v617641) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then w497057 S n (v993865 r n (w868153 U)) Z (ℓ v) else w497057 S n a Z (ℓ v)

private theorem w083610 : w192414 n (0 : w228079 r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem w529117 : w406324 (0 : W.M.F) := ⟨∅, w357961.w080701.v887503.w918122 _⟩

private theorem w823619 (w512847 : w369767 Z) (v : v617641) : w497057 S n (0 : w228079 r) Z v = 0 := by
  have h0 : (0 : w228079 r) = (0 : ℝ≥0) • (0 : w228079 r) := (_root_.zero_smul ℝ≥0 (0 : w228079 r)).symm
  rw [h0, w802653 S w083610 0 w512847 v, w903466.v720974]

private theorem w489590 (b : w228079 r) : w362081 p n (0 : w228079 r) b = 0 := by
  simp [w362081, w183652, w883580.Cone.v376252, w883580.v036057, w025060]

private theorem w879104 {f : ℕ → ℝ → ℝ≥0} (hf : w883580.w849085 n f) (k : ℕ) : w883580.w849085 n (k • f) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0 k f]
  exact w883580.w747117.w491507 hf _

private theorem w948941 {U : Set ℝ} (hUI : U ⊆ v383305 p) {f : ℕ → ℝ → ℝ≥0} (hfU : ∀ j, ∀ μ ∉ U, f j μ = 0)
    (c : ℕ) :
    w883580.Cone.v376252 p n (c • w883580.Cone.w398937 n (w868153 U)) f =
      c * ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (f j)) (w883580.v036057 p fun μ => μ.toNNReal) := by
  unfold w883580.Cone.v376252
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, w883580.Cone.w398937, hjn, ↓reduceIte, w883580.v036057, Set.indicator, w868153]
  by_cases hμU : μ ∈ U
  · have w590971 : μ ∈ v383305 p := hUI hμU
    simp only [hμU, w590971, ↓reduceIte, nsmul_eq_mul]
    push_cast
    ring
  · simp only [hμU, ↓reduceIte, hfU j μ hμU, _root_.smul_zero]
    split_ifs <;> simp

open Classical in
theorem w671449 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ v383305 p) {lam : ℝ≥0} (w209808 : v364617 p (w868153 U) lam) {a : w228079 r} (ha : w192414 n a)
    (haI : w948984 p a) (w535100 : w118923 p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v) (s : OnePoint (ZMod p)) :
    (K.card : ℝ) * w225675 (w497057 S n a Z (ℓ s)) ^ 2 + w530770 (w085783 S n (w978905 r n (w868153 U)) Z 0) (w497057 S n a Z (ℓ s)) ≤
      w530770 (v812354 p (insert v₁ (insert v₂ K)) (w351872 S U a Z v₁ v₂ ℓ) s) (w497057 S n a Z (ℓ s)) := by
  classical
  have w262958 : MeasurableSet U := hUo.measurableSet
  have hB : w883580.w849085 n (w883580.Cone.w398937 n (w868153 U)) :=
    w883580.Cone.w954366.w145082 hW w262958 hUI le_rfl
  have hUT : w192414 n (v993865 r n (w868153 U)) := fun _ => w879104 hB _
  have w778637 : w192414 n (w978905 r n (w868153 U)) := fun _ => w879104 hB _
  have w406980 : w518834 p (v993865 r n (w868153 U)) := by
    intro i j μ _
    simp only [v993865, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
    exact nsmul_le_nsmul_left (by positivity) (by omega)
  let y : OnePoint (ZMod p) → w228079 r := fun v => if v = v₁ ∨ v = v₂ then v993865 r n (w868153 U) else a
  have hy : ∀ v, w192414 n (y v) := fun v => by
    dsimp only [y]; split_ifs
    · exact hUT
    · exact ha
  have w328243 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', a i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ w713276
    dsimp only [y]
    split_ifs
    · have hμU : μ ∈ U := by
        by_contra h
        obtain ⟨i', l', h'⟩ := w713276
        exact h' (haU i' l' μ h)
      simp only [v993865, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
      have hb : w883580.Cone.w398937 n (w868153 U) l μ ≤ μ.toNNReal := by
        unfold w883580.Cone.w398937
        split_ifs
        · simp [w868153, hμU]
        · simp
      have hi := i.isLt
      have hr : r - (i : ℕ) = (r - ((i : ℕ) + 1)) + 1 := by omega
      rw [hr, succ_nsmul]
      exact add_le_add le_rfl hb
    · exact w535100 i l μ hμ
  have w649686 : ∀ v, ℓ v = none → w518834 p (y v) := fun v _ => by
    dsimp only [y]; split_ifs
    · exact w406980
    · exact haI.1
  have key := w843151 S hW hn w512847 ha haI (insert v₁ (insert v₂ K)) y (fun _ => (0 : w228079 r)) hy
    (fun _ => w083610) (fun _ _ _ _ _ => le_rfl) w328243 ℓ ℓ hℓ hℓ w649686 (fun _ => (0 : W.M.F))
    (fun _ => w529117) (ℓ s)
  have w423081 : v812354 p (insert v₁ (insert v₂ K))
      (fun v => w497057 S n (y v) Z (ℓ v) ⊞₂ w497057 S n (0 : w228079 r) Z (ℓ v) ⊞₂ (0 : W.M.F)) ((ℓ s).v500975 p) =
      v812354 p (insert v₁ (insert v₂ K)) (w351872 S U a Z v₁ v₂ ℓ) s := by
    rw [hℓ s]
    congr 1
    funext v
    simp only [w823619 S w512847, w903466.w360789, w351872, y]
    split_ifs <;> rfl
  refine le_trans ?_ (key.trans_eq (congrArg (fun x => w530770 x (w497057 S n a Z (ℓ s))) w423081))
  set A := w497057 S n a Z (ℓ s) with w948971
  have hA : w225675 A ^ 2 = w183652 p n a a := by
    rw [← w903466.w206583]; exact w157749 S ha ha w512847 (ℓ s)
  have hV : w530770 (w085783 S n (w978905 r n (w868153 U)) Z 0) A = w183652 p n (w978905 r n (w868153 U)) a := by
    have e : w085783 S n (w978905 r n (w868153 U)) Z 0 = w497057 S n (w978905 r n (w868153 U)) Z (ℓ s) := by
      rw [w974247 S w778637 (fun _ => rfl) w512847 (ℓ s)]
      exact w974247 S w778637 (fun _ => rfl) w512847 (some 0)
    rw [e]; exact w157749 S w778637 ha w512847 (ℓ s)
  let Dg : Fin (r + 1) → ℝ := fun i =>
    ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (a i j)) (w883580.v036057 p fun μ => μ.toNNReal)
  have hUg : w183652 p n (v993865 r n (w868153 U)) a = ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => w948941 hUI (fun j μ hμ => haU i j μ hμ) _
  have w134342 : w183652 p n (w978905 r n (w868153 U)) a = ∑ i : Fin (r + 1), (r : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => w948941 hUI (fun j μ hμ => haU i j μ hμ) _
  have w375690 : w852782 p n a = 2 * ∑ i, w687699 r i * Dg i := rfl
  have w895817 : 2 * ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i - 2 * ∑ i, w687699 r i * Dg i =
      ∑ i : Fin (r + 1), (r : ℝ) * Dg i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi]
    unfold w687699
    ring
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hy1 : y v₁ = v993865 r n (w868153 U) := ite_eq_left (Or.inl rfl)
  have hy2 : y v₂ = v993865 r n (w868153 U) := ite_eq_left (Or.inr rfl)
  have w275887 : ∀ v ∈ K, w183652 p n (y v) a + w362081 p n (0 : w228079 r) a = w183652 p n a a := fun v w573381 => by
    have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ w573381)
    have w291978 : v ≠ v₂ := fun e => h₂ (e ▸ w573381)
    have hya : y v = a := ite_eq_right (by rintro (h | h) <;> contradiction)
    rw [hya, w489590, add_zero]
  show (K.card : ℝ) * w225675 A ^ 2 + w530770 (w085783 S n (w978905 r n (w868153 U)) Z 0) A ≤
    ∑ v ∈ insert v₁ (insert v₂ K), (w183652 p n (y v) a + w362081 p n (0 : w228079 r) a) - w852782 p n a
  rw [Finset.sum_insert hm₁, Finset.sum_insert h₂, Finset.sum_congr rfl w275887, Finset.sum_const,
    nsmul_eq_mul, hy1, hy2, w489590, add_zero, hA, hV, w134342, hUg, w375690]
  linarith [w895817]

end w920300.w047857.w026712
