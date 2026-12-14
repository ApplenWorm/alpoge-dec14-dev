module
public import P.M28524
public import P.M79874
public import P.M41928
public import P.M50049
public import P.M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w676903
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n r : ℕ}

def w725400 (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), α ≤ γ → ∀ k,
    w357961.w075803.w499190 (fun j => a (α, j)) k ≤ w357961.w075803.w499190 (fun j => a (γ, j)) k

variable {ζ : w357961.w075803.w745122 W n} {ξ : w672285 W n} {κ : ℝ} {Z : Fin (r + 1) → w131897 → ZMod (p ^ n)}

theorem w510630 (hξ : w970193 ζ ξ κ) (w512847 : w369767 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : w725400 a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → v608917 p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, α < γ) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have hαγ : α < γ := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have w713276 : α ≠ γ := ne_of_lt hαγ
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l : 1
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne w713276.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ w713276, hd]
    · have h := hξ.w381272 Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) w713276 w512847
        (w920300.w296662.w565755.v249888.w413537.w008069 hw')
        (fun k => ha α γ hαγ.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem w287647 (hξ : w970193 ζ ξ κ) (w512847 : w369767 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : w725400 a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)} (hT : ∀ i j, j < i → T i j = 0)
    (w000959 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p) := fun s =>
    Matrix.of fun i l => if i ∈ s then
      C i l + ∑ γ ∈ Finset.univ.filter (i < ·), (↑(w000959 i).unit⁻¹ * T i γ) * C γ l else C i l
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_max s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l : 1
        simp [V]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s hmax ih
      have hα : α ∉ s := fun h => lt_irrefl α (hmax α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (α < ·), (↑(w000959 α).unit⁻¹ * T α γ) • (V s) γ) := by
        ext i l : 1
        rcases eq_or_ne i α with rfl | hi
        · simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V,
            Matrix.of_apply, if_neg hα, if_pos (Finset.mem_insert_self i s)]
          congr 1
          apply Finset.sum_congr rfl
          intro γ hγ
          have w809444 : i < γ := (Finset.mem_filter.1 hγ).2
          have : γ ∉ s := fun h => lt_asymm w809444 (hmax γ h)
          rw [if_neg this]
        · simp only [Matrix.updateRow_ne hi, V, Matrix.of_apply, Finset.mem_insert, hi, false_or]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := w510630 hξ w512847 ha (w := V s) (by rw [hd]; exact hC) α
        (fun γ => ↑(w000959 α).unit⁻¹ * T α γ) _ fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have w807069 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l : 1
    simp only [Matrix.mul_apply, Matrix.of_apply, V, Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·), add_comm]
    congr 1
    · rw [Finset.sum_eq_single_of_mem i (by simp)]
      intro j hj hji
      have : j < i := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hji
      rw [hT i j this, zero_mul]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [w807069]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) w512847
          (w920300.w296662.w565755.v249888.w413537.w008069 (by                       rw [hfd]; exact hC)) w000959
    _ = ξ Z C a := hfin

theorem w895512 {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, w895512 hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem w606286 {m : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    w357961.w075803.w499190 (fun j : Fin (m + 1) => v133105 (m + 1) c (i, j)) l = c i l := by
  have h := w895512 (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem w730370 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) :
    ∃ μ ∈ v383305 p, 0 < w868153 U μ := by
  by_contra w713276
  push_neg at w713276
  have h0 : w868153 U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (w713276 μ (hUI hμ)) (by positivity)
    · simp [w868153, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [w025060] at h

theorem w928002 {a : w228079 r} (hra : w768741 p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ v383305 p, a j k μ ≤ a m k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a j k μ ≤ a i.castSucc k μ := ih h2 (by simp [i]; omega) μ hμ
      _ ≤ a i.succ k μ := hra i k μ hμ
      _ = a m k μ := by rw [h1]

theorem w741903 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) (hrc : w768741 p (w908345 c U)) :
    w725400 (v133105 (m + 1) c) := by
  intro α γ hαγ k
  rw [w606286 hc, w606286 hc]
  obtain ⟨μ, hμ, hpos⟩ := w730370 hUI ok
  have h := w928002 hrc hαγ k μ hμ
  simp only [w908345, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

end w920300.w047857.w676903

namespace w920300.w047857.w040211
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857 w920300.w047857.w137077 w920300.w047857.w676903

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : w672285 W (m + 1)} {Z : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w862686 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hξ : w092834 S U lam m ξ) (hc : w228431 (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : w228431 (m + 1) y)
    (w932241 : w768741 p (w908345 y U)) (w512847 : w369767 fun ω α => Z α ω) {x : v608917 p} (hx : IsUnit x) (v : ℤ) :
    w530770 (w085783 S (m + 1) (w908345 y U) (fun ω α => Z α ω) v) (ξ Z (w846005 r x) (v133105 (m + 1) c)) =
      w183652 p (m + 1) (w908345 y U) (w908345 c U) := by
  classical
  have hE : w369767 fun ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := w954222 w512847 _
  have w167635 : ∀ α ω, w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α =
      ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * Z β ω := by
    intro α ω
    simp only [w786356, Matrix.mulVec, dotProduct, w846005]
    push_cast
    rfl
  have hL : (fun α ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) =
      fun α ω => ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) *
        Z β ω := by
    funext α ω
    exact w167635 α ω
  have w161208 : w369767 fun ω α => ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
      ZMod (p ^ (m + 1))) * Z β ω := by
    have e : (fun ω α => ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
        ZMod (p ^ (m + 1))) * Z β ω) = fun ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := by
      funext ω α
      exact (w167635 α ω).symm
    rw [e]
    exact hE
  have hM : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) *
      (w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → v608917 p) = w846005 r (v : v608917 p) := by
    rw [Matrix.one_mul]
    ext i l : 1
    simp only [Matrix.map_apply, w846005]
    push_cast
    rfl
  have w434411 : w085783 S (m + 1) (w908345 y U) (fun ω α => Z α ω) v = ξ Z (w846005 r (v : v608917 p)) (v133105 (m + 1) y) :=
    calc w085783 S (m + 1) (w908345 y U) (fun ω α => Z α ω) v
        = S.v248192 (w868153 U) (m + 1) (fun α ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α)
            (v133105 (m + 1) y) := w382380 S hy hU hUI hE
      _ = ξ (fun α ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) 1 (v133105 (m + 1) y) :=
          (hξ.2.base _ _ hE).symm
      _ = ξ (fun α ω => ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
            ZMod (p ^ (m + 1))) * Z β ω) 1 (v133105 (m + 1) y) := by rw [hL]
      _ = ξ Z (1 * (w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → v608917 p))
            (v133105 (m + 1) y) :=
          hξ.2.pull Z _ 1 _ w512847 w161208
            (w920300.w296662.w565755.v249888.w413537.w008069
              (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (w846005 r (v : v608917 p)) (v133105 (m + 1) y) := by rw [hM]
  have w974735 : ∀ s : v608917 p, ξ Z (w846005 r s) (v133105 (m + 1) y) = ξ Z 1 (v133105 (m + 1) y) := by
    intro s
    have h := w287647 hξ.2 w512847 (w741903 hUI ok hy w932241) (T := w846005 r s) (C := 1)
      (fun i j hij => (w747695 r s).1 hij) (fun i => by rw [(w747695 r s).2 i]; exact isUnit_one)
      (by rw [Matrix.det_one]; exact isUnit_one)
    rwa [Matrix.mul_one] at h
  rw [w434411, w974735, ← w974735 x]
  exact w121437 S hU hUI ok hξ hy hc w512847 x

end w920300.w047857.w040211
