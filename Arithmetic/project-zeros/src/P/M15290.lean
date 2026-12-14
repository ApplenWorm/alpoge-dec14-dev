module

public import P.M05742
public import P.M44948
public import P.M90789
public import P.M50049
public import P.M39815
public import P.M41928
public import P.M28048
public import P.M86147
public import P.M38456

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w786525
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : w672285 W (m + 1)} {Z : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w726430 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) {k : ℕ} {Y : w131897 → Fin k}
    (hY : Indep (fun ω α => Z α ω) Y) {i : Fin (r + 1)} (w908846 : ∀ l, l ≠ i → c l = 0) :
    w530770 (w851296 W (v908891 (fun ω α => Z α ω) Y)) (ξ Z (w846005 r x) (v133105 (m + 1) c)) ≤ w790473 p (m + 1) (w908345 c U) := by
  classical
  obtain ⟨cp, hcp⟩ : ∃ cp : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cp l = c i := ⟨fun _ => c i, fun _ => rfl⟩
  obtain ⟨cm, w672386⟩ : ∃ cm : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cm l = if l = i then 0 else c i :=
    ⟨fun l => if l = i then 0 else c i, fun _ => rfl⟩
  have w113982 : w228431 (m + 1) cp :=
    ⟨fun l => by rw [hcp l]; exact hc.1 i, fun l j hj => by rw [hcp l]; exact hc.2 i j hj⟩
  have w896058 : w228431 (m + 1) cm := by
    refine ⟨fun l => ?_, fun l j hj => ?_⟩
    · rw [w672386 l]
      split_ifs
      exacts [antitone_const, hc.1 i]
    · rw [w672386 l]
      split_ifs
      exacts [rfl, hc.2 i j hj]
  have w059894 : v133105 (m + 1) cp = v133105 (m + 1) c + v133105 (m + 1) cm := by
    funext q
    obtain ⟨l, j⟩ := q
    simp only [v133105, Pi.add_apply, hcp, w672386]
    by_cases h : l = i
    · rw [h]; simp
    · simp [h, w908846 l h]
  have w352566 : w012146 (w846005 r x) :=
    w920300.w296662.w565755.v249888.w413537.w008069 (by rw [w507908]; exact isUnit_one)
  have w313712 : w012146 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) :=
    w920300.w296662.w565755.v249888.w413537.w008069 (by rw [det_one]; exact isUnit_one)
  have w573381 : w846005 r x i i = 1 := by simp [w846005]
  obtain ⟨w800729, hw'⟩ := w546466.w159851 S hξ w512847 i (w846005 r x i) w573381 (v133105 (m + 1) cp)
    (fun l j => by simp only [v133105, hcp])
  have hrows : ∀ w₁ w₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p), w012146 w₁ → w012146 w₂ →
      ∀ s : Finset (Fin (r + 1)), (∀ l ∈ s, w₁ l = w₂ l) → ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0,
        (∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ s → a q = 0) → ξ Z w₁ a = ξ Z w₂ a := by
    intro w₁ w₂ h₁ h₂ s hs a ha
    have hoff : ∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ Set.range (Function.Embedding.subtype (· ∈ s)) → a q = 0 :=
      fun q hq => ha q fun hs' => hq ⟨⟨q.1, hs'⟩, rfl⟩
    have e : w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id = w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id := by
      funext l k
      exact congrFun (hs l.1 l.2) k
    have e₁ : ξ Z w₁ a = ξ Z (w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₁ (Function.Embedding.subtype (· ∈ s)) a w512847 h₁ hoff
    have e₂ : ξ Z w₂ a = ξ Z (w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₂ (Function.Embedding.subtype (· ∈ s)) a w512847 h₂ hoff
    rw [e₁, e₂, e]
  have w400209 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i (w846005 r x i)) (v133105 (m + 1) c) =
      ξ Z (w846005 r x) (v133105 (m + 1) c) :=
    hrows _ _ hw' w352566 {i} (fun l hl => by rw [Finset.mem_singleton.1 hl, updateRow_self]) _ fun q hq => by
      have h := w908846 q.1 fun h' => hq (Finset.mem_singleton.2 h')
      simp [v133105, h]
  have w238992 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i (w846005 r x i)) (v133105 (m + 1) cm) =
      ξ Z 1 (v133105 (m + 1) cm) :=
    hrows _ _ hw' w313712 (Finset.univ.erase i) (fun l hl => updateRow_ne (Finset.ne_of_mem_erase hl)) _ fun q hq => by
      have h : q.1 = i := by
        by_contra h'
        exact hq (Finset.mem_erase.2 ⟨h', Finset.mem_univ _⟩)
      simp [v133105, w672386, h]
  have w081924 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i (w846005 r x i))
      (v133105 (m + 1) c + v133105 (m + 1) cm) =
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i (w846005 r x i)) (v133105 (m + 1) c) ⊞₂
        ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i (w846005 r x i)) (v133105 (m + 1) cm) :=
    hξ.2.add Z _ (v133105 (m + 1) c) (v133105 (m + 1) cm) w512847 hw'
  have hbase : ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0, ξ Z 1 a = S.v248192 (w868153 U) (m + 1) Z a :=
    fun a => hξ.2.base Z a w512847
  have w243587 : ξ Z (w846005 r x) (v133105 (m + 1) c) ⊞₂ ξ Z 1 (v133105 (m + 1) cm) =
      w883580.Cone.v896483 S (m + 1) (w908345 cp U) (fun ω α => Z α ω) := by
    rw [← w400209, ← w238992, ← w081924, ← w059894, w800729, hbase, w382380 S w113982 hU hUI w512847]
  have w298152 : ξ Z 1 (v133105 (m + 1) cm) = w883580.Cone.v896483 S (m + 1) (w908345 cm U) (fun ω α => Z α ω) := by
    rw [hbase, w382380 S w896058 hU hUI w512847]
  have hmp := w906253.w521873 S
    (fun l => w522921.w980293 w113982 hU hUI l) w512847 hY
  have hmm := w906253.w521873 S
    (fun l => w522921.w980293 w896058 hU hUI l) w512847 hY
  have w046396 := w828581 (w851296 W (v908891 (fun ω α => Z α ω) Y)) (ξ Z (w846005 r x) (v133105 (m + 1) c)) (ξ Z 1 (v133105 (m + 1) cm))
  rw [w243587, hmp, w298152, hmm] at w046396
  have w749115 : ∑ l, w883580.Cone.v296260 p (m + 1) (w908345 cp U l) =
      w790473 p (m + 1) (w908345 c U) + ∑ l, w883580.Cone.v296260 p (m + 1) (w908345 cm U l) := by
    unfold w790473
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = i
    · rw [h]
      have h0 : w908345 cm U i = fun _ _ => 0 := by
        funext j μ
        simp [w908345, w672386]
      have h1 : w908345 cp U i = w908345 c U i := by
        funext j μ
        simp [w908345, hcp]
      rw [h0, h1, w522921.w143276, add_zero]
    · have h0 : w908345 c U l = fun _ _ => 0 := by
        funext j μ
        simp [w908345, w908846 l h]
      have h1 : w908345 cp U l = w908345 cm U l := by
        funext j μ
        simp [w908345, hcp, w672386, h]
      rw [h0, h1, w522921.w143276, zero_add]
  linarith

end w920300.w047857.w786525
